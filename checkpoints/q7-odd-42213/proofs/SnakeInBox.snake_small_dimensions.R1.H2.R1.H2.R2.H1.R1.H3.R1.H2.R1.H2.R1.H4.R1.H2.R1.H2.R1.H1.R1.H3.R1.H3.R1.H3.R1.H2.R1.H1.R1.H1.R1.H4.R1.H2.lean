import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2722678 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (lf 417827) (lf 106115624304816) (lf 66527500755045)) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 1053962173398220994) (lf 811059)) (node (node (lf 117110136348821) (lf 117658348077086) (lf 117110136348821) (lf 117110136348821)) (lf 93091568025198314593222676) (lf 135804116066455) (lf 1121531563521933528)) (node (node (lf 17044376608787) (lf 12885778496) (lf 17044376608787) (lf 17044376608787)) (lf 68723570810925) (lf 69825364451415) (lf 3416479))) (node (node (node (lf 9463472261) (lf 3391829) (lf 9463472261) (lf 9463472261)) (lf 125906229436549) (lf 46734412128261) (lf 1908905)) (node (node (lf 82209907429036952849072136) (lf 116557896908816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702695) (lf 6375989319) (lf 1859763)) (node (node (lf 47830836371475) (lf 15435874339) (lf 47830836371475) (lf 47830836371475)) (lf 93696104730989123407855638) (lf 16711885015) (lf 16846119099)) (node (node (lf 981886983952629915) (lf 16643981379) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472861) (lf 140202699612319) (lf 3490073))) (node (node (node (lf 4765048839) (lf 3293535) (lf 4765048839) (lf 4765048839)) (lf 127005875364007) (lf 14430101703) (lf 15906676909)) (node (node (lf 12013756563) (lf 117657945423896) (lf 12013756563) (lf 12013756563)) (lf 12953460911) (lf 14430150867) (lf 16712114357)) (node (node (lf 118208171532435) (lf 16644374648) (lf 118208171532435) (lf 118208171532435)) (lf 35737953558553) (lf 6376087635) (lf 9335178535360133824700)) (node (node (lf 990895282651873428) (lf 14362173526) (lf 990895282651873428) (lf 990895282651873428)) (lf 69823216672799) (lf 1876069) (lf 3244331))) (node (node (node (lf 10268778631) (lf 3178861) (lf 10268778631) (lf 10268778631)) (lf 483373) (lf 1044953874094915720) (lf 15973843176)) (node (node (lf 46732801187861) (lf 116558702215196) (lf 46732801187861) (lf 46732801187861)) (lf 3959873587) (lf 121510330671253) (lf 7986798647)) (node (node (lf 84628054144109948558278664) (lf 12214362166) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 16845873339) (lf 12839492372788972978204) (lf 1148553160883421374)) (node (node (lf 999886538786652302) (lf 16912449643) (lf 999886538786652302) (lf 999886538786652302)) (lf 140200551833775) (lf 1892455) (lf 3473719)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (lf 55528357404677) (lf 12953551024) (lf 128108608659625)) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (lf 15906218149) (lf 5167947789) (lf 2056437)) (node (node (lf 7822230220957885309074) (lf 136350046027806) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 134702322458773) (lf 9076770979996205891734) (lf 136905708339416)) (node (node (lf 10404369013426366930962) (lf 139650862661696) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 95509714830349899919622172) (lf 69825364418591) (lf 3178761))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 15369609413) (lf 876643)) (node (node (lf 792713258540826760) (lf 138548129792016) (lf 792713258540826760) (lf 792713258540826760)) (lf 11745419407) (lf 16040714439) (lf 8121131109)) (node (node (lf 47832446984199) (lf 17046683683) (lf 47832446984199) (lf 47832446984199)) (lf 105015642742935) (lf 16711885013) (lf 8389615709)) (node (node (lf 33537051025429) (lf 17046683715) (lf 33537051025429) (lf 33537051025429)) (lf 139100905906333) (lf 9371950412022486253726) (lf 3326235))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (lf 1035927981531652230) (lf 14430036103) (lf 139104127590573)) (node (node (lf 15944596496403) (lf 15771828248) (lf 15944596496403) (lf 15944596496403)) (lf 11879686313) (lf 14430134419) (lf 16443547861)) (node (node (lf 118209782210711) (lf 105565196386356) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023605) (lf 14832853147) (lf 8523833407)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (lf 106115691405471) (lf 107598678076773038304280644) (lf 3457327))) (node (node (node (lf 92919001325701) (lf 3391859) (lf 92919001325701) (lf 92919001325701)) (lf 1433773) (lf 745549) (lf 15973810352)) (node (node (lf 117108257235091) (lf 10469859356) (lf 117108257235091) (lf 117108257235091)) (lf 12550840499) (lf 9002984002601856041108) (lf 16712130775)) (node (node (lf 84628054252200188107194376) (lf 125356540198966) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12550824091) (lf 139103053766813) (lf 8523817025)) (node (node (lf 18144022470681) (lf 138555109113976) (lf 18144022470681) (lf 18144022470681)) (lf 9371810785588751483038) (lf 108203214782563847118798886) (lf 3178813)))) (node (node (node (node (lf 106662426886276) (lf 3195211) (lf 106662426886276) (lf 106662426886276)) (lf 99517413531813) (lf 680003) (lf 15638257833)) (node (node (lf 87420906365063) (lf 3309953) (lf 87420906365063) (lf 87420906365063)) (lf 1433647) (lf 15906480325) (lf 2056439)) (node (node (lf 17044108140563) (lf 12080021539) (lf 17044108140563) (lf 17044108140563)) (lf 1098977826827436180) (lf 66526426882133) (lf 8389615707)) (node (node (lf 120407194837147) (lf 14362894422) (lf 120407194837147) (lf 120407194837147)) (lf 103916399665309) (lf 14967070879) (lf 3244303))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (lf 10847144907794593103878) (lf 15369543813) (lf 1925347)) (node (node (lf 1204243) (lf 10200834072) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 1071978770998018190) (lf 8389566549)) (node (node (lf 118207768879251) (lf 1376323) (lf 118207768879251) (lf 118207768879251)) (lf 1107989974220161190) (lf 136903762026649) (lf 8389500989)) (node (node (lf 85837127663780156267462668) (lf 126458065109076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1564735) (lf 1818844) (lf 3440927))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (lf 128104984289447) (lf 8486466157489704943750) (lf 16040911055)) (node (node (lf 46731190509587) (lf 86871887822876) (lf 46731190509587) (lf 46731190509587)) (lf 106114751733905) (lf 51132995510293) (lf 2023543)) (node (node (lf 7896026205551489900690) (lf 117659824472116) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1531963) (lf 16846119067) (lf 69826438225983)) (node (node (lf 86441664369572614550798358) (lf 138553766936676) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200686117047) (lf 107598678076773038304034852) (lf 3375413))) (node (node (node (lf 10268844169) (lf 3449251) (lf 10268844169) (lf 10268844169)) (lf 1417261) (lf 12175328519692063703106) (lf 958547)) (node (node (lf 86321931657349) (lf 10603487262) (lf 86321931657349) (lf 86321931657349)) (lf 12550824083) (lf 52232641372183) (lf 17114783927)) (node (node (lf 119307280490633) (lf 138550679928886) (lf 119307280490633) (lf 119307280490633)) (lf 68723839311931) (lf 16980353229) (lf 3187075)) (node (lf 35736342749209) (lf 4362592317) (lf 128108608413863) (lf 3326271)))) (node (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 1728707) (lf 16712016101)) (node (node (lf 113810124955783) (lf 11275468816) (lf 113810124955783) (lf 113810124955783)) (lf 4228243495) (lf 15906480269) (lf 2056419)) (node (node (lf 47830836387863) (lf 1597475) (lf 47830836387863) (lf 47830836387863)) (lf 34638307680295) (lf 14564384981) (lf 16980599003)) (node (node (lf 120409073901723) (lf 15436636262) (lf 120409073901723) (lf 120409073901723)) (lf 106115557138589) (lf 17114587343) (lf 3211543))) (node (node (node (lf 2617319431) (lf 3277149) (lf 2617319431) (lf 2617319431)) (lf 100616656707719) (lf 1630279) (lf 68726792429613)) (node (node (lf 10403094675) (lf 105563317338136) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 6107603027) (lf 7852433461)) (node (node (lf 100615582834823) (lf 15302197348) (lf 100615582834823) (lf 100615582834823)) (lf 9076653868811560468630) (lf 16711884953) (lf 1139548161054703836)) (node (node (lf 121506572230805) (lf 138552693194836) (lf 121506572230805) (lf 121506572230805)) (lf 35738356211743) (lf 6913040483) (lf 3195173))) (node (node (node (lf 84122371432583) (lf 3457383) (lf 84122371432583) (lf 84122371432583)) (lf 8560081976655523119240) (lf 14564237449) (lf 16040714415)) (node (node (lf 46731190542357) (lf 100066027552796) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 102762974708232082422267924) (lf 8121147447)) (node (node (lf 31337759301653) (lf 136351522422836) (lf 31337759301653) (lf 31337759301653)) (lf 8254906427) (lf 51133398294557) (lf 1148555360443678942)) (node (node (lf 122606218076311) (lf 138553901154406) (lf 122606218076311) (lf 122606218076311)) (lf 105015911309471) (lf 8707908163813707907236) (lf 3506485))) (node (node (node (lf 15944059559941) (lf 3187075) (lf 15944059559941) (lf 15944059559941)) (lf 4094009357) (lf 1695939) (lf 974899)) (node (node (lf 117108257235077) (lf 105563719991326) (lf 117108257235077) (lf 117108257235077)) (lf 93091568025198314593337380) (lf 103367511405016791359471638) (lf 2039929)) (node (node (lf 972861642219094152) (lf 116561118134336) (lf 972861642219094152) (lf 972861642219094152)) (lf 68723839311925) (lf 139103053717661) (lf 3260675)) (node (lf 35736342732817) (lf 4362543137) (lf 8781695141208057757862) (lf 3506497))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260741) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 811043) (lf 12953567420) (lf 197919140266084)) (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 1679437) (lf 679987)) (node (node (lf 117110136283269) (lf 125354929586206) (lf 117110136283269) (lf 117110136283269)) (lf 103915996881045) (lf 9076798002144061571270) (lf 136905708437736)) (node (node (lf 32437673631771) (lf 15772155968) (lf 32437673631771) (lf 32437673631771)) (lf 68723570810909) (lf 52232909938719) (lf 3514795))) (node (node (node (lf 10000343173) (lf 3424597) (lf 10000343173) (lf 10000343173)) (lf 810742502202318980) (lf 55531042021381) (lf 16712016041)) (node (node (lf 82209907429036952849055752) (lf 117657408552976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819243183) (lf 5302181903) (lf 1728691)) (node (node (lf 47832446984211) (lf 1925155) (lf 47832446984211) (lf 47832446984211)) (lf 93696104703966975552176150) (lf 14564384921) (lf 9372081034554964132026)) (node (node (lf 981886983818403986) (lf 16644595832) (lf 981886983818403986) (lf 981886983818403986)) (lf 103915996946589) (lf 140202699579599) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 15503843527) (lf 16980484301)) (node (node (lf 14161240211) (lf 125354526933016) (lf 14161240211) (lf 14161240211)) (lf 11879702673) (lf 14698586323) (lf 16980549861)) (node (node (lf 118209782145171) (lf 16912810108) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023607) (lf 8255168603) (lf 1139544861982818492)) (node (node (lf 990895282651873420) (lf 15772336214) (lf 990895282651873420) (lf 990895282651873420)) (lf 96114251527134608856891438) (lf 57731139264549) (lf 3260715))) (node (node (node (lf 11342520455) (lf 3285391) (lf 11342520455) (lf 11342520455)) (lf 876591) (lf 127557845958792) (lf 130857723297968)) (node (node (lf 46732801122309) (lf 117658213859356) (lf 46732801122309) (lf 46732801122309)) (lf 3691405331) (lf 9003002018649834406084) (lf 7986667575)) (node (node (lf 84628054252200188107210772) (lf 13087719478) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12819325107) (lf 14832853205) (lf 9408965512754617893054)) (node (node (lf 999903581552459926) (lf 16913358972) (lf 999903581552459926) (lf 999903581552459926)) (lf 140200551833759) (lf 57731273482311) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (lf 55528894275589) (lf 1597507) (lf 16712016103)) (node (node (lf 25840603766799) (lf 3441023) (lf 25840603766799) (lf 25840603766799)) (lf 12684992653) (lf 7315628109) (lf 2007267)) (node (node (lf 7822230218758660702340) (lf 138549069316126) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 846776247694688404) (lf 9076798002144061472918) (lf 136905574121688)) (node (node (lf 10404369013426501148690) (lf 14227767363) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557187765) (lf 12913288357382577569822) (lf 3211529))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (lf 56628540203047) (lf 13758931077) (lf 1007723)) (node (node (lf 96766755192972) (lf 139647641436176) (lf 96766755192972) (lf 96766755192972)) (lf 16040452263) (lf 16040845519) (lf 8121131093)) (node (node (lf 84022336846697872777953286) (lf 12080971828) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 135802505322663) (lf 14564368537) (lf 8389615677)) (node (node (lf 51131384602653) (lf 17047249022) (lf 51131384602653) (lf 51131384602653)) (lf 7084401006900703232156) (lf 14967087321) (lf 3440925))) (node (node (node (lf 11208417415) (lf 3375461) (lf 11208417415) (lf 11208417415)) (lf 97318121824421) (lf 15503777927) (lf 9298226494919463764140)) (node (node (lf 29138736029715) (lf 136349643374616) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766673) (lf 14698569875) (lf 16443547829)) (node (node (lf 118209782145159) (lf 12080144436) (lf 118209782145159) (lf 118209782145159)) (lf 66524279119897) (lf 14967070931) (lf 8523735135)) (node (node (lf 52231030448159) (lf 15301697636) (lf 52231030448159) (lf 52231030448159)) (lf 140200686117051) (lf 107598678076773038304280612) (lf 3244337))) (node (node (node (lf 10268778629) (lf 3252619) (lf 10268778629) (lf 10268778629)) (lf 1532077) (lf 876621) (lf 15839592624)) (node (node (lf 99516339626131) (lf 136349911810076) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 9003002017000365523092) (lf 16712130743)) (node (node (lf 84122774184073) (lf 126456051843126) (lf 84122774184073) (lf 84122774184073)) (lf 16845856923) (lf 14832804045) (lf 8389599297)) (node (node (lf 18144022470673) (lf 139654620758136) (lf 18144022470673) (lf 18144022470673)) (lf 9371806279240076607646) (lf 108203214755541699262988326) (lf 3277117)))) (node (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (lf 95119098552453) (lf 811075) (lf 16712016101)) (node (node (lf 96217938927759) (lf 83572547584016) (lf 96217938927759) (lf 96217938927759)) (lf 3288719399) (lf 13758931085) (lf 2023651)) (node (node (lf 30238247673875) (lf 12214255651) (lf 30238247673875) (lf 30238247673875)) (lf 9002857884217955877012) (lf 48934106603545) (lf 8389615675)) (node (node (lf 102814874558611) (lf 15301640259) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021045) (lf 14967038159) (lf 3522833))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059377319) (lf 125908377247941) (lf 2056427)) (node (node (lf 1812127763) (lf 11275534360) (lf 1812127763) (lf 1812127763)) (lf 35737416622097) (lf 184723389923344) (lf 8389566517)) (node (node (lf 87421443301511) (lf 1597608) (lf 87421443301511) (lf 87421443301511)) (lf 1107989974220161174) (lf 2040025) (lf 8389369917)) (node (node (lf 85837127663781805736230924) (lf 14227955796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356244535) (lf 1818840) (lf 3490079))) (node (node (node (lf 13745036271621) (lf 3359079) (lf 13745036271621) (lf 13745036271621)) (lf 97318121808009) (lf 13356277897) (lf 16040911023)) (node (node (lf 46732801122323) (lf 10469269532) (lf 46732801122323) (lf 46732801122323)) (lf 12953460905) (lf 102762974726248130400632900) (lf 8523817079)) (node (node (lf 7896026205551489900678) (lf 125356405981236) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4228358203) (lf 9224371956933029675162) (lf 115457101795695841518534718)) (node (node (lf 86441664369572614550765582) (lf 139653278580836) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691307167) (lf 130307766132901) (lf 3391797))) (node (node (node (lf 11342585993) (lf 3473785) (lf 11342585993) (lf 11342585993)) (lf 4094009381) (lf 1695949) (lf 958515)) (node (node (lf 99516339658901) (lf 11275583518) (lf 99516339658901) (lf 99516339658901)) (lf 837769598330101906) (lf 103367511432038939215151174) (lf 16577781975)) (node (node (lf 84122707067016) (lf 139650191573046) (lf 84122707067016) (lf 84122707067016)) (lf 68723570860085) (lf 14832738461) (lf 3195139)) (node (lf 35736342749201) (lf 4362592289) (lf 131407143297191) (lf 3350935)))) (node (node (node (node (lf 4630585349) (lf 3457357) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 1859779) (lf 15638241449)) (node (node (lf 927837190414786694) (lf 98965710602256) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449468967) (lf 1062970472097415308) (lf 2056403)) (node (node (lf 30238247673863) (lf 14227767331) (lf 30238247673863) (lf 30238247673863)) (lf 34638307581975) (lf 14564384981) (lf 16980598971)) (node (node (lf 120409073868947) (lf 876611) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472885) (lf 14966972575) (lf 3375385))) (node (node (node (lf 4764803079) (lf 3342685) (lf 4764803079) (lf 4764803079)) (lf 127005875314855) (lf 56630687948871) (lf 13429788191944845393964)) (node (node (lf 14161191059) (lf 10201096216) (lf 14161191059) (lf 14161191059)) (lf 97318524493969) (lf 5704933395) (lf 16980582645)) (node (node (lf 118207768879239) (lf 15436415078) (lf 118207768879239) (lf 118207768879239)) (lf 35737953558581) (lf 1794139) (lf 1139548161054703804)) (node (node (lf 121508719730843) (lf 139652204838996) (lf 121508719730843) (lf 121508719730843)) (lf 69823350956087) (lf 106993846205060452603936802) (lf 3162407))) (node (node (node (lf 92918464454791) (lf 3506535) (lf 92918464454791) (lf 92918464454791)) (lf 1044928033423917192) (lf 127557845958852) (lf 140203773452495)) (node (node (lf 29138736029701) (lf 105563585773596) (lf 29138736029701) (lf 29138736029701)) (lf 3691421747) (lf 102762974726246480931749908) (lf 8523800663)) (node (node (lf 31338296188949) (lf 138550545711156) (lf 31338296188949) (lf 31338296188949)) (lf 12819341499) (lf 68725718556749) (lf 1148555360443678910)) (node (node (lf 105014032031887) (lf 139653412798566) (lf 105014032031887) (lf 105014032031887)) (lf 140200551866551) (lf 9003056068993060733092) (lf 3522869))) (node (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (lf 7315365933) (lf 1794255) (lf 1007699)) (node (node (lf 117110136316053) (lf 10603749406) (lf 117110136316053) (lf 117110136316053)) (lf 93091568025198314593337364) (lf 103367511432038939215052822) (lf 8121032793)) (node (node (lf 118757524684936) (lf 117660629778496) (lf 118757524684936) (lf 118757524684936)) (lf 68723839311917) (lf 139103053652125) (lf 3293443)) (node (lf 35736342700049) (lf 96716463925156082222497824) (lf 9076843046387410583718) (lf 3522881))))) (node (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 106115624304816) (lf 15638257893)) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992677) (lf 5436448837) (lf 111830139851395718072385586)) (node (node (lf 6641530511650192507012) (lf 126454441230366) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 134702859460773) (lf 8191327264458147414166) (lf 136905708437720)) (node (node (lf 50029859676187) (lf 136352327729216) (lf 50029859676187) (lf 50029859676187)) (lf 68723570745373) (lf 69825364418639) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3473749) (lf 11074084997) (lf 11074084997)) (lf 1026915284316102788) (lf 11953940561512599404548) (lf 893035)) (node (node (lf 792713258540826760) (lf 126453501706256) (lf 792713258540826760) (lf 792713258540826760)) (lf 16040468655) (lf 7449862223) (lf 9224480056518695862450)) (node (node (lf 47830836371463) (lf 16643981347) (lf 47830836371463) (lf 47830836371463)) (lf 93696104730989123407757334) (lf 136903762043033) (lf 2072701)) (node (node (lf 981886983952621714) (lf 16912449603) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905971885) (lf 140202699579551) (lf 3195163))) (node (node (node (lf 11208302727) (lf 3342687) (lf 11208302727) (lf 11208302727)) (lf 819750800968704134) (lf 13893165191) (lf 16980484269)) (node (node (lf 7748434236364146507923) (lf 126454038577176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766697) (lf 14295916691) (lf 16980549845)) (node (node (lf 100615985488007) (lf 17047027838) (lf 100615985488007) (lf 100615985488007)) (lf 66524279136281) (lf 6376087579) (lf 2089087)) (node (node (lf 8117414155484147122316) (lf 136353804124246) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 96114251527134608856825886) (lf 55531981545509) (lf 3309867))) (node (node (node (lf 84122371432581) (lf 3482023) (lf 84122371432581) (lf 84122371432581)) (lf 876603) (lf 127557845942408) (lf 130857723297968)) (node (node (lf 86321931657363) (lf 125354795368476) (lf 86321931657363) (lf 86321931657363)) (lf 92484965266054652776169490) (lf 8117540287063797563540) (lf 17114800375)) (node (node (lf 84628054252196339615170568) (lf 116560447045686) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12819325083) (lf 16980353243) (lf 8523849849)) (node (node (lf 999903581552427150) (lf 17046683755) (lf 999903581552427150) (lf 999903581552427150)) (lf 140200551768223) (lf 57731273252903) (lf 3522871)))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (lf 10773132750418740527108) (lf 565315) (lf 1908967)) (node (node (lf 43432789811215) (lf 3506559) (lf 43432789811215) (lf 43432789811215)) (lf 15906349229) (lf 100344827939109294114897932) (lf 2007251)) (node (node (lf 7822230220957885309060) (lf 139648580960286) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1098981675319574692) (lf 9076798001593970114710) (lf 2056315)) (node (node (lf 87421711769747) (lf 14228676692) (lf 87421711769747) (lf 87421711769747)) (lf 106115557187741) (lf 14967070935) (lf 3227913))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (lf 56628540137479) (lf 15369674949) (lf 1941739)) (node (node (lf 96766755192968) (lf 85772107743256) (lf 96766755192968) (lf 96766755192968)) (lf 16040583343) (lf 14966972559) (lf 8121131061)) (node (node (lf 87421443301523) (lf 12215189558) (lf 87421443301523) (lf 87421443301523)) (lf 135801968320663) (lf 16711885013) (lf 68727731888189)) (node (node (lf 85837127537679366701088780) (lf 117661971955796) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 9298023808194401632412) (lf 14899970264) (lf 3490077))) (node (node (node (lf 13355901063) (lf 3391845) (lf 13355901063) (lf 13355901063)) (lf 92919941079177) (lf 127008023109831) (lf 1957999)) (node (node (lf 46730922074131) (lf 138548666662936) (lf 46730922074131) (lf 46730922074131)) (lf 12953460909) (lf 8043744303020015894674) (lf 16443416757)) (node (node (lf 6715326495144419672198) (lf 13087703092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023577) (lf 14967070875) (lf 8523604031)) (node (node (lf 86440483642843358226989070) (lf 15772450916) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115691372719) (lf 107598382910851810972958756) (lf 3277107))) (node (node (node (lf 11342520453) (lf 3375481) (lf 11342520453) (lf 11342520453)) (lf 1532079) (lf 745551) (lf 974965)) (node (node (lf 117108525670547) (lf 138548935098396) (lf 117108525670547) (lf 117108525670547)) (lf 12550856883) (lf 9003002018649834291348) (lf 17114783975)) (node (node (lf 119307280507029) (lf 12214689846) (lf 119307280507029) (lf 119307280507029)) (lf 9224227824150620029082) (lf 16980353237) (lf 211114689265728)) (node (node (lf 35736342749213) (lf 139654889193596) (lf 35736342749213) (lf 35736342749213)) (lf 1581121) (lf 108203214782563297027211302) (lf 3244351)))) (node (node (node (node (lf 872488965) (lf 3260747) (lf 872488965) (lf 872488965)) (lf 125905692598437) (lf 1614019) (lf 1908965)) (node (node (lf 113810124972175) (lf 85771570872336) (lf 113810124972175) (lf 113810124972175)) (lf 3288719375) (lf 15906611405) (lf 2023635)) (node (node (lf 47830433718291) (lf 12885426211) (lf 47830433718291) (lf 47830433718291)) (lf 1098981675319459988) (lf 66526426882073) (lf 114248139091603012690067514)) (node (node (lf 120407060603027) (lf 15302418532) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021021) (lf 17114587351) (lf 3358995))) (node (node (node (lf 1105927) (lf 3539287) (lf 1105927) (lf 1105927)) (lf 96218610196615) (lf 125908377182341) (lf 1941613)) (node (node (lf 82814444134824463330082835) (lf 98966247473176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605713) (lf 1728595) (lf 7852564565)) (node (node (lf 100615985504407) (lf 14228455508) (lf 100615985504407) (lf 100615985504407)) (lf 1107986125593821334) (lf 1777817) (lf 114852565098911132447113276)) (node (node (lf 86322065875085) (lf 15772319828) (lf 86322065875085) (lf 86322065875085)) (lf 69823350956091) (lf 1802456) (lf 3522847))) (node (node (node (lf 1188959098322862084) (lf 3408231) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 792726454291169416) (lf 14564253833) (lf 17114718415)) (node (node (lf 15944596496389) (lf 11275567132) (lf 15944596496389) (lf 15944596496389)) (lf 11879653521) (lf 102762089264516544363790356) (lf 8121147495)) (node (node (lf 7896026205551422750854) (lf 126455917625396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8254890043) (lf 1810525) (lf 140204310388959)) (node (node (lf 87421577519247) (lf 15435915366) (lf 87421577519247) (lf 87421577519247)) (lf 140200686117039) (lf 9003074085041039229124) (lf 3424565))) (node (node (node (lf 11342651529) (lf 3506553) (lf 11342651529) (lf 11342651529)) (lf 3020201997) (lf 1679555) (lf 1007735)) (node (node (lf 117108525703317) (lf 98966650126366) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 103366625961301253300994070) (lf 16577781943)) (node (node (lf 972861642219094152) (lf 12885450816) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738221977645) (lf 16980353181) (lf 3227907)) (node (lf 18143888220177) (lf 4362575929) (lf 9076870068535266394310) (lf 3375425)))) (node (node (node (node (lf 4630683653) (lf 3260753) (lf 4630683653) (lf 4630683653)) (lf 99517413499013) (lf 1613893) (lf 2040041)) (node (node (lf 927837191354310790) (lf 105562780467216) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449600047) (lf 1695823) (lf 2056371)) (node (node (lf 47830433718279) (lf 14362001443) (lf 47830433718279) (lf 47830433718279)) (lf 93694038668630720082395158) (lf 136903762043093) (lf 17114816731)) (node (node (lf 837756402579759250) (lf 1925187) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557073053) (lf 17114587295) (lf 3408153))) (node (node (node (lf 2617434119) (lf 3211615) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 56630687883271) (lf 16980484325)) (node (node (lf 10403111059) (lf 13087473688) (lf 10403111059) (lf 10403111059)) (lf 11879702697) (lf 6107619411) (lf 16712114405)) (node (node (lf 118209782161559) (lf 1376363) (lf 118209782161559) (lf 118209782161559)) (lf 31339772813337) (lf 6376104027) (lf 1139548161054572732)) (node (node (lf 846763051944411276) (lf 125358687682646) (lf 846763051944411276) (lf 846763051944411276)) (lf 69823350956079) (lf 15504023779) (lf 3260711))) (node (node (node (lf 9731907719) (lf 3178857) (lf 9731907719) (lf 9731907719)) (lf 1044931881915957384) (lf 118760544960648) (lf 140203773452463)) (node (node (lf 46730922074117) (lf 10469531676) (lf 46730922074117) (lf 46730922074117)) (lf 3959857203) (lf 102762974726248130400518164) (lf 8523800631)) (node (node (lf 31337759285257) (lf 139650057355316) (lf 31337759285257) (lf 31337759285257)) (lf 12685107379) (lf 51132995575837) (lf 1148555360443547838)) (node (node (lf 105014031999119) (lf 16643981419) (lf 105014031999119) (lf 105014031999119)) (lf 140200551866527) (lf 9003074083391570215076) (lf 3359031))) (node (node (node (lf 42333143965709) (lf 3342715) (lf 42333143965709) (lf 42333143965709)) (lf 11879686309) (lf 1925327) (lf 1007667)) (node (node (lf 99516339626117) (lf 13087522846) (lf 99516339626117) (lf 99516339626117)) (lf 93091568007182266614972436) (lf 103367511432038389123694614) (lf 8121032761)) (node (node (lf 118757524668552) (lf 125357211287616) (lf 118757524668552) (lf 118757524668552)) (lf 68723839311901) (lf 9298154428528259072156) (lf 3326211)) (node (lf 303139) (lf 106115691421873) (lf 9076870068535266164902) (lf 3547567))))) (node (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (lf 55528894341157) (lf 12953567408) (lf 15638257893)) (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (lf 11611185293) (lf 6241755205) (lf 2023669)) (node (node (lf 7822122132367603810436) (lf 10604077086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 134702859460757) (lf 9076798002144061571222) (lf 1121531563521933528)) (node (node (lf 10404369013426501156891) (lf 138551351017536) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 95507501207548606221221916) (lf 52232641437727) (lf 3383707))) (node (node (node (lf 13221568645) (lf 3490133) (lf 13221568645) (lf 13221568645)) (lf 1026919682631049348) (lf 14295867589) (lf 909419)) (node (node (lf 79724123619464) (lf 136349106503696) (lf 79724123619464) (lf 79724123619464)) (lf 12819226791) (lf 14966972615) (lf 8389599349)) (node (node (lf 47832447049751) (lf 16912449571) (lf 47832447049751) (lf 47832447049751)) (lf 93696104730988573316399126) (lf 1777877) (lf 8389615725)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 139100905971869) (lf 140202699514015) (lf 3244315))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (lf 1035923583082487942) (lf 15503909063) (lf 15906480301)) (node (node (lf 1220629) (lf 10201423896) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 14698602707) (lf 16980549813)) (node (node (lf 118208171532423) (lf 100067638165556) (lf 118208171532423) (lf 118208171532423)) (lf 35737953542169) (lf 14967087323) (lf 8523833439)) (node (node (lf 990895282651824268) (lf 138552827412566) (lf 990895282651824268) (lf 990895282651824268)) (lf 106115691405495) (lf 57731139018789) (lf 3326251))) (node (node (node (lf 9731907717) (lf 3359091) (lf 9731907717) (lf 9731907717)) (lf 10994736881380318609442) (lf 647245) (lf 15973843120)) (node (node (lf 99516071190675) (lf 126454307012636) (lf 99516071190675) (lf 99516071190675)) (lf 12282405043) (lf 9003002018649834406036) (lf 16712130791)) (node (node (lf 84628054252200188107210760) (lf 117659958689846) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16845889723) (lf 14832853149) (lf 8523849793)) (node (node (lf 8191210140077751713934) (lf 17047576702) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 7084410014100092207262) (lf 108203214782563847118798918) (lf 3309881)))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (lf 10773348923200854310916) (lf 581699) (lf 15638257833)) (node (node (lf 9961593105864873598982) (lf 3244417) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906218125) (lf 14832738501) (lf 2007219)) (node (node (lf 1237015) (lf 1376291) (lf 1237015) (lf 1237015)) (lf 1098981675319574676) (lf 1777753) (lf 8523849851)) (node (node (lf 102815008792731) (lf 14362001475) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472891) (lf 17114587355) (lf 3326217))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (lf 10846928735012479320070) (lf 14295801989) (lf 1958123)) (node (node (lf 96766755176584) (lf 86871619387416) (lf 96766755176584) (lf 96766755176584)) (lf 16040452239) (lf 16040714383) (lf 8389566565)) (node (node (lf 100615582834835) (lf 12886278208) (lf 100615582834835) (lf 100615582834835)) (lf 855784546461073558) (lf 14564368537) (lf 8389501021)) (node (node (lf 85837127663781805736280084) (lf 125358553464916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298010295745849426076) (lf 14899970264) (lf 3522845))) (node (node (node (lf 13356032135) (lf 3457381) (lf 13356032135) (lf 13356032135)) (lf 97318121824393) (lf 118211393151111) (lf 17114718439)) (node (node (lf 29139004465171) (lf 139648178307096) (lf 29139004465171) (lf 29139004465171)) (lf 11879686289) (lf 1744981) (lf 9298276040562678857908)) (node (node (lf 7895918115861830975622) (lf 116560312827956) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11511056563710617616408) (lf 14698569883) (lf 69827243532351)) (node (node (lf 86441664234464075638292494) (lf 136354743648356) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115691372703) (lf 107598678058756990325784612) (lf 3326259))) (node (node (node (lf 92919001391241) (lf 3408249) (lf 92919001391241) (lf 92919001391241)) (lf 128655344124076) (lf 745539) (lf 958563)) (node (node (lf 117110136283283) (lf 139648446742556) (lf 117110136283283) (lf 117110136283283)) (lf 12282388627) (lf 1761367) (lf 17114783959)) (node (node (lf 119307280507017) (lf 136351656640566) (lf 119307280507017) (lf 119307280507017)) (lf 1548349) (lf 14832803997) (lf 3162371)) (node (lf 18144022437905) (lf 35738356260897) (lf 131407277777063) (lf 3277119)))) (node (node (node (node (lf 1409359877) (lf 3293515) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 1630403) (lf 15638241449)) (node (node (lf 96217938911367) (lf 86871082516496) (lf 96217938911367) (lf 96217938911367)) (lf 7449485359) (lf 14832738445) (lf 2023603)) (node (node (lf 30238650343447) (lf 548899) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 66526426865689) (lf 17114833147)) (node (node (lf 102815008776339) (lf 15435874371) (lf 102815008776339) (lf 102815008776339)) (lf 106115557138605) (lf 14967038111) (lf 3490067))) (node (node (node (lf 1543577607) (lf 3178845) (lf 1543577607) (lf 1543577607)) (lf 127005338443943) (lf 8412670172895966150788) (lf 68726792429645)) (node (node (lf 10134659219) (lf 100065759117336) (lf 10134659219) (lf 10134659219)) (lf 1369129474381430828) (lf 5839167571) (lf 7852564533)) (node (node (lf 118208171548823) (lf 14362673238) (lf 118208171548823) (lf 118208171548823)) (lf 1107989974220062870) (lf 16711884953) (lf 139104127525053)) (node (node (lf 103914386186389) (lf 136353669906516) (lf 103914386186389) (lf 103914386186389)) (lf 35738356211759) (lf 1859683) (lf 3178789))) (node (node (node (lf 1188963496369373188) (lf 3424615) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1044931881915957412) (lf 15637995657) (lf 17114718383)) (node (node (lf 29139004497941) (lf 98966515908636) (lf 29139004497941) (lf 29139004497941)) (lf 12953460881) (lf 102762974726248130400632852) (lf 8121147479)) (node (node (lf 1253401) (lf 12080472116) (lf 1253401) (lf 1253401)) (lf 4228341787) (lf 68725718605909) (lf 140203773386943)) (node (node (lf 105014032031895) (lf 136354877866086) (lf 105014032031895) (lf 105014032031895)) (lf 140200686117023) (lf 9003074085041039229092) (lf 3473717))) (node (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (lf 7315234853) (lf 1794253) (lf 974931)) (node (node (lf 99516071190661) (lf 100066161770526) (lf 99516071190661) (lf 99516071190661)) (lf 93089501971846011145191444) (lf 103367511432038939215151126) (lf 16577650871)) (node (node (lf 118757524684948) (lf 13087801408) (lf 118757524684948) (lf 118757524684948)) (lf 35738221977629) (lf 139103053717709) (lf 3252619)) (node (lf 35736342732825) (lf 4362575905) (lf 9076870068535266394278) (lf 3408193)))) (node (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (lf 125906229502117) (lf 55531042086981) (lf 16712016041)) (node (node (lf 82209907356971112272592904) (lf 13087408144) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 91277957943850287122137102) (lf 5436465223) (lf 1859795)) (node (node (lf 47832447000599) (lf 15301640227) (lf 47832447000599) (lf 47832447000599)) (lf 93696104730989123407855654) (lf 1777879) (lf 17114816699)) (node (node (lf 981871590655615122) (lf 1597547) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472877) (lf 140202699612375) (lf 3424537))) (node (node (node (lf 4764917767) (lf 3277151) (lf 4764917767) (lf 4764917767)) (lf 100617059360903) (lf 12027736546106338197510) (lf 15906676941)) (node (node (lf 14161207443) (lf 116558433779736) (lf 14161207443) (lf 14161207443)) (lf 106114751783057) (lf 5839151123) (lf 16712114389)) (node (node (lf 100615985488019) (lf 1925288) (lf 100615985488019) (lf 100615985488019)) (lf 66524279136309) (lf 8255152219) (lf 1139548160517701820)) (node (node (lf 990878240020267148) (lf 126458199326806) (lf 990878240020267148) (lf 990878240020267148)) (lf 34638576148511) (lf 1053968771944571074) (lf 3309863))) (node (node (node (lf 92919001325703) (lf 3211625) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915941000) (lf 127556637982856) (lf 9372022478413690945710)) (node (node (lf 46732801155093) (lf 13087506460) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 134705007206597) (lf 7986798679)) (node (node (lf 84626873552489231146975240) (lf 105565330604086) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12685107355) (lf 68725718556701) (lf 1148555359906676926)) (node (node (lf 855771350710796430) (lf 16644923512) (lf 855771350710796430) (lf 855771350710796430)) (lf 105015642808479) (lf 9003074085041038983332) (lf 3408183))) (node (node (node (lf 86321394720901) (lf 3391869) (lf 86321394720901) (lf 86321394720901)) (lf 12685025453) (lf 1794243) (lf 811091)) (node (node (lf 117108525670533) (lf 116558836432926) (lf 117108525670533) (lf 117108525670533)) (lf 93091568025196665124454420) (lf 122609976533143) (lf 113643491687329514818043960)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (lf 33538661785629) (lf 1826911) (lf 3350935)) (node (lf 319523) (lf 106115624304816) (lf 1908841) (lf 3178821))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b238ac62b0e29 0x1a5c19b49ef8686 0x1a3c18a432f865e 0x8741d1830b8616) (w 0xb9c199421d81fa 0x3f410b830a866f 0x27ce25b84f693e3 0x27d614282870379)) (q (w 0xf2e1e583d504dd 0x21324fbc61108bd 0x19dc27a49f99102 0x1a2439f44f589f6) (w 0x37c17d44fb8e86 0x1d0e16d86b90e7f 0x27ee37785a30a05 0x1f724fec8871055))) (q (q (w 0x27fe3cd87dd910e 0x37c16d81630642 0x280e440887e9403 0xf843ad82ab0671) (w 0x13ec1ca83a904de 0x176434585de940b 0x1dc43db820e8bb3 0x17da2efc0030ede)) (q (w 0x58a503c6970d42 0x1d62504c11f0a26 0x1e6a505c6950d36 0x283e27b8a0d93fa) (w 0x284633c868309ed 0x1396276868d09c9 0x1b1439c869b09cd 0x1a6e16d832089db)))) (q (q (q (w 0x1c5c39c4a13824e 0x1bbc2834a158d8a 0x22164438884942f 0x142a50cc12709f1) (w 0x1104282c5050d2a 0x10bc274450b8b26 0xbea50ec1031437 0x218c3de4a1f81ae)) (q (w 0x256c31e89528f7b 0x26e431e89ae9443 0x1b0436389e89447 0xf241e9826e944b) (w 0x289e2dc85e68793 0x28a629a85331195 0x139a515c7170e79 0x221c40f4a2d81f6))) (q (q (w 0x21c43d5482b9056 0x22043fb4a2f8faa 0x1c2c34387089463 0x28ce3638a2a8e17) (w 0x20ac26c4a358736 0x144451cc4f3146f 0x1a1251dc4b70d56 0x1c2a3c3c78710ce)) (q (w 0xe9439e48678c46 0xf941374a3d8e2e 0x1f5643887d4947f 0x290642c88651061) (w 0xcba521c7dd0fa1 0x219c4b74a4587c6 0xf8c1994a47925a 0x22044104a498de2))))) (q (q (q (q (w 0x24bc30d897c9497 0x293e19f82fc949b 0x257a528c6f70665 0x1422529c9891492) (w 0x21c44114a55888e 0x6cc26d87ab1047 0x29662cb850694af 0x1cea52dc42709c5)) (q (w 0x1b345164a5d8e2e 0x297e2248504945b 0x297a51dc6d71475 0x21ec3d24a618b2a) (w 0x4ae3cc812a8f4b 0x1c2a3ccc7dd0fe9 0x3ec470461d8c3a 0xb141374a6391ae))) (q (q (w 0x26d41e589ba94cb 0x29a621384e494cf 0x293a535c2d30811 0x19cc17b4a4f85b6) (w 0x3ec49542f78602 0x3ec4db4301926a 0x18f427d4a6d92b2 0x1e0e3c187ac94df)) (q (w 0x253a3d6c28904dd 0x205a538c6c70d8a 0x99c23887c51086 0x29d632b826e94e7) (w 0xcd253bc6e90e09 0x1bac3824a798472 0x29f6175830e94f7 0xb4c2004a7f81de)))) (q (q (q (w 0x2a0e108830a9503 0x2a1631e86570cc5 0x1b1c543c39b0e79 0x135433884dc9513) (w 0x13761eb840689ab 0x1f1e133877f0f8d 0x2a2e3e9888110dd 0x96a546c6f10665)) (q (w 0xf5c0f24a8f809e 0x8441e584009523 0x1b1c39e4a938736 0x1b6c4f54a95874e) (w 0x2a6638d826e952f 0x298c07980f5129d 0x2a6e36284e694c7 0x1f4a54ec27d04dd))) (q (q (w 0x268c0084a9f9102 0x15ec32184fa9347 0x2a8e42387d89543 0x21944124aa5904e) (w 0x173c26c8aa7909e 0x2aae17780109553 0xcba556c3a7061d 0xf6c1374aaf8466)) (q (w 0x209e42388269563 0x13ea559c6e50e05 0x292c4374ab58c6a 0x2ae6141826e956f) (w 0x212c429c88710a5 0x1a5435183349577 0x2afe3788334957b 0x99a560c68309b1)))))) (q (q (q (q (q (w 0x1b9438247c58f8a 0x2b162ce85b29587 0x972563c5490b5d 0x2a52564c611047a) (w 0x12a432f4acb8aea 0x2b3e2488660959b 0x1bd42258aab0669 0x123c2404aab8476)) (q (w 0x16cc2da84a70a8e 0x2b4e347873895a3 0x6542a94a05940a 0xb4c33441958996) (w 0x2b56164825e8997 0x2b5e162821104bd 0x19aa56cc2d3080d 0x2b763228adb8592))) (q (q (w 0x1f7a548c59d1521 0xb6c3e983210f02 0x1b643568a4f067e 0x23f647e801095bf) (w 0x2ab2570c6f70669 0x42556c2e70d8e 0x972571c139025e 0x25ca572c62105a6)) (q (w 0x1022571c9ab15c6 0x1f544414ae78742 0x2ba603881748fab 0x21fa575c3bb063d) (w 0x3c40be487f9462 0x13f43c288349463 0x10b42ed4aed8fca 0x2bc639086a495df)))) (q (q (q (w 0x20be4458871105d 0x1dd2445c7170eb1 0xc3e08af390d6 0xe4c1d2826e95eb) (w 0xc579881295ef 0xb6c17c4af388e2 0x2bee435881295f3 0xc7a57ec2e70621)) (q (w 0xea41374aff85b6 0x1dfc3be4b01872a 0x1dfe17580c48efb 0x2134269867f0b91) (w 0x9ba426c7811042 0xc4418783d9050a 0x1752581c2e7066e 0x20ca582c4d3083a))) (q (q (w 0x2c263f18b07908e 0x9ba53ec0eb14f9 0x1c643524b0b85da 0x2c3e1e38402961b) (w 0x13ca588c6bd0e01 0xdbc2024b138dc6 0x2c4e25b8b12962b 0x2c5e33482830cc1)) (q (w 0x192a509c6e31425 0x9ba58cc661162e 0x2c241914b1b8e3e 0x47c16d84f5163b) (w 0x1e8e3c287a2963f 0x1024203839d0791 0xf241c684029643 0x2c8e59082c504de))))) (q (q (q (q (w 0x1c0a592c0d911ad 0x208c4414b278d82 0x1ddc3ba80029047 0xa9c15084008eeb) (w 0x220e0c781e28eef 0xcca578c4c715e1 0xc32594c2411616 0xd9c3524b2b85ce)) (q (w 0x1f963c287e4965b 0xbf2597c23704dd 0x2cc606f833d05b6 0xffa3c2c7850fb5) (w 0x2bd413347db85a2 0x2cce10f8b2a95eb 0x11c23e0c7c104cd 0xe2c13748139026))) (q (q (w 0xe8c1c8826e966b 0x2ce64c188db166f 0x1f4e3e988810f39 0xc3a59dc02d061d) (w 0x37c17e4b3d850a 0x37c5924b3f8d72 0xbce06082f2964b 0x1e725a0c6490bad)) (q (w 0x1dbc0014b439496 0x208426b476f8ee2 0x283427c47818f02 0x12dc371811f1412) (w 0xb6c58e84f89043 0x1d6a58ec6e3023e 0x18cc58d4b4587a2 0x2d1e5a181629637)))) (q (q (q (w 0x2d0c26b4b4989ae 0x7f41008b3e9697 0x24b41a0892e969b 0x2d4611d892e969f) (w 0x1e7a5a9c78900a9 0xee4192479f90e2 0x1dc45a94b558dc6 0x1d6a3b8c471101e)) (q (w 0x19e418e4b538e2e 0x46447b431d864a 0x2c7e3718b1e864b 0x13e25abc4350bb5) (w 0x36c0b44b598d06 0x1e8455182fa96b7 0xb3c0554aa38cda 0x2d7621a84e4859f))) (q (q (w 0x2d7e26282ef0d49 0x3b45b0c18d0189 0x2d961ee876296c7 0x135a5a8cb5112bd) (w 0xaa40524b67818e 0x2d9638f8b64814b 0x5f25b4c2a90135 0x43c27c4b6b80ea)) (q (w 0x2dbe58484f896db 0x2cd2193c6e3064e 0x14dc3854b35872e 0x2dce52182fa96e3) (w 0x1c2258fc33d163d 0x17c437387098a66 0x2dd6299870a8be3 0x144c06c81f71041))))))) (q (q (q (q (q (q (w 0x4fc0cb81e696ef 0xaa404e4b7987b2 0x2086289882096f7 0x19fe27c867f0bcd) (w 0xc325bec0d911b1 0x1a4434b873b0ba6 0x174e360870b0e0a 0x1cec20186490795)) (q (w 0x29da5bfc7170736 0x9f41864a778a42 0x2e06141873b0d3a 0x29ca5c1c55f09ad) (w 0x1d4a0c1c183030a 0xfa2417c9f3105e 0x29da5c2c26904d6 0x2cec5954b878d82))) (q (q (w 0x16342814b3b85ce 0x13242844b89898e 0x268a5c5c6f70286 0x9f41854b8d8286) (w 0x16543ae4b8f8812 0x27aa5c8c6f707a2 0x20ac26b4b938b12 0x278c59a4b9593e6)) (q (w 0xe7413749e38736 0x16743ae438d871a 0x71c2b381a4972f 0x2d2c0b04b99837a) (w 0x294e52988f89697 0x1c1e29986190e0d 0x294e087811914a5 0x9ac17482250619)))) (q (q (q (w 0x13402783349737 0x2e7e102830a973b 0x2cac05b802d1345 0x17a25d0c2e7061e) (w 0x1140bd4ba38452 0xccc1538247174b 0x20ac27c4ba7866a 0x5f401283109753)) (q (w 0xb042034bab81ee 0x211c42d85ea975b 0xe32419c8330d02 0x2ebe2038409079a) (w 0xb04137838d161d 0xc9a587cbaf059a 0xc9e36f84f91066 0x1cd2419c5710b69))) (q (q (w 0x6140d748239046 0x2ec631a873a830b 0x100c20482cd0791 0x216643288589767) (w 0x16d25dac5930b65 0x4e41234bb78ae6 0x2ee619883330542 0x1d4a518c06b1461)) (q (w 0x16244854bbb8cfa 0x136a5dec9c713da 0x43c19a4bbf954a 0x134c39785d09783) (w 0x213a5e1c81f1096 0x8c0bb484f90ca 0x182c3854bc582f6 0x2f261508406978f))))) (q (q (q (q (w 0x1cf45e5c69d061d 0x134c26c8555018e 0x1a745d885d0979b 0x2ec618a830f040a) (w 0xf1c1e682cd04dd 0xcc25e7c4030812 0xf343788bc99792 0x2f4e4fe886c97a3)) (q (w 0xdb25eac3c704dd 0xf441984bd7831e 0x941854bd98de2 0x2adc26b4bdb8046) (w 0xca4025824497bb 0x18f439d4bdf854e 0x2f8e291817a97c3 0x17ea54ec2a31539))) (q (q (w 0xba454e4be5808e 0xc56204830f062a 0xc325f3c3eb07fd 0xc425f4c68b0d42) (w 0x1d6a5f5c68b0d42 0x2fb61e58407054a 0x21a5f7c6150cd1 0x1df40014bf18932)) (q (w 0x6cc03d81828efb 0x60c1c281eb035e 0x74c0e8808d0116 0x1ee0f587ab0f62) (w 0x2f22045c2c11669 0x1a1c5a24183879a 0x90c19a41d38d12 0x101c1e68b3483d7)))) (q (q (q (w 0x24c0f243858812 0x1ec61ad83e88f57 0xeb2558c3e11561 0x8841884b4584da) (w 0x19343ad4bc98d96 0x2fd6155833097e7 0x1bc438b83e10eb6 0xcdc153833497ef)) (q (w 0x1c6c1378bf985ce 0x16e42f44bfb8d22 0x2ffe37a833697fb 0x1ec619b8bf90f61) (w 0x285a59ecb3d0621 0x140aa4a178b2a 0x1ff43fd4007800e 0xcbc15481e482ab))) (q (q (w 0xa8419747fb87be 0x300e55883369803 0x17aa602c029038d 0x2c0c3d84c078b72) (w 0x2c0e173830f17f2 0xcda601c6f11805 0x2bda604c3d10de2 0x1d6a605c2e717ee)) (q (w 0x2aec2e74c0d9636 0x29ee3608a7a9577 0x542607c60d08c5 0x101a0a8c1530016) (w 0x1408341538792 0x21c442b4c118016 0x144425b8b8290af 0x15b427348718d4e)))))) (q (q (q (q (q (w 0x30561528b1a9827 0x305e1cf838f04dd 0x306635c80e11705 0xebe134826d075d) (w 0x306e60b82a516a5 0x101a60ec5bd0be9 0x2e52600c3cd1802 0x9c2744b95896e)) (q (w 0x30861e7832e983f 0x18723dac7fd0f69 0x1b5c54b4c238a66 0x303e2258c0e952f) (w 0x1d843ae86571635 0xc841d8875c984b 0x2002613c67d0e1a 0x2bee212847115f6))) (q (q (w 0x30a617381351491 0x193c5b28a3f1849 0x22c5e74a3f8dda 0xb342044b65870a) (w 0xf743ae4c2b872e 0x1cea616cb1b04de 0xc3c18a869d0c5a 0x1d8218ac39b0806)) (q (w 0x8923afc75f0d22 0x2dea3b0c029050e 0x18cc3914b7b8092 0x197e317865e8c67) (w 0x16fa228c41708a1 0x106426645bf8836 0x10de20a8436899b 0x192a285c51f0a15)))) (q (q (q (w 0x18bc566464b8c5a 0x2b363608b2a8e47 0x2bf2617c6eb066d 0xda41794afd8d82) (w 0x18ee312863a85e7 0x8c2117c1ff045d 0x804172423183fe 0x1096206842485cb)) (q (w 0x83221fc40f087d 0x18a42dd420d83fa 0x83e0fe820e8b77 0x293a3a1c33d0e85) (w 0x1b1c51e4a4f8d5a 0x298628f8a60947b 0x2cc2564c0631591 0x1b245774b318d72))) (q (q (w 0x2d063618b4095df 0x2baa5abc6c916ad 0x49c5aa4aeb8dba 0x2e0e3588b8296ab) (w 0x2b425c0c3a51701 0xcf458e4ad1882a 0x2ca637a8b28963b 0x2802529c11f14a5)) (q (w 0x105c5554a01867a 0x19d633a8c269557 0x2f0a5bfc6c316fd 0x1c5c5024bc38d6a) (w 0x2f363638bcc940b 0x177a5d8c6c71761 0x1dec00145df83fa 0x1dce3b980028ef7))))) (q (q (q (q (w 0x2d2001c7790005 0x1e5c05a47798f2a 0x99e3e18266816b 0xb9214fc7c9053d) (w 0x1f3c17247958f9a 0x1e5e407847085cb 0x11c23e1c81108e1 0x205c23847c9902a)) (q (w 0x11c640c84708f9b 0x16ea246c81b0919 0x21a434245bb9092 0x1c5643e87148d0b) (w 0x1a123bcc8870ef1 0x219414f46859102 0x1236432848c853f 0x1eca3d0c8470f41))) (q (q (w 0x211c05a47b3908e 0x1ebe3fe87ae816b 0x1eea3c9c7fd0f25 0x21e43cb47bb90f2) (w 0x16ee43c85ba8f2f 0x1dca3dcc87b0f71 0x21ec3e1477390f6 0x1e36435878c8f87)) (q (w 0x20223e7c86b1001 0x218c40147fd90d6 0x200e431881c9003 0x99a001c8630005) (w 0x218c3e4426790c6 0x2026421880a8f93 0x1dea405c8431081 0x210c3e6477b9086)))) (q (q (q (w 0x1fc63f987f08f9b 0x1e3a3d4c7f30f51 0x1fcc172478f8fe6 0x11e623c801085cb) (w 0x4220cc4190021 0x24640084415882a 0x203e4cf80108fe7 0x42205c40b0021)) (q (w 0x106c0084417882e 0x11d623a80108837 0x4223fc47f0021 0x265400848119266) (w 0x205e4c68010902b 0x4240cc9770021 0x26ac008481b934e 0x21064c88010903b))) (q (q (w 0x42421c9630021 0x22f400848479332 0x218e4a680109093 0x42432c89f0021) (w 0x3c240401191be 0x260048480801f 0x2cea006c00d0901 0x80c2dd44818d82)) (q (w 0x21a63638b808b77 0x306a435cb29065d 0x1bc4502487987fa 0x4e4097881890f7) (w 0x284c3cc83fa90fb 0x18460747998772 0x131421784189103 0x1b142b684e709ca)))))))) (q (q (q (q (q (q (q (w 0xb7c16e8af4910f 0x18542168464913f 0x2cf40128224917b 0x3c4d148df8622) (w 0x24664ef8009001a 0x1192499c9f90b95 0x10524a6c6150862 0x268a4b1c139025e)) (q (w 0xc824bbc139025e 0x17ea4c6c3b9024e 0xc824c8c23b0dea 0xb241d549958fca) (w 0x13ec39c866b0e36 0x266630b86c30c7a 0x324cfc63f0cc1 0x284a4d3c58f0b32))) (q (q (w 0xc3a4d5c3c1067e 0x1a7438f8b3d075a 0x281654582fa93bf 0x2a2e10c82eb0621) (w 0x118a594cab11519 0x1aa44d74b3b8c42 0xd244a34b818d56 0x193c3314c0f8686)) (q (w 0xab41f34c1b8c1e 0xf9e38b888b0eba 0x1bfc3b5834912b5 0x30c610b8310984f) (w 0x30d63638c3385ce 0x30de3b5876913d9 0x30e636b851113e5 0x10624efc68913bd)))) (q (q (q (w 0x274255ecabd0472 0x16b261dc6a70d52 0x6043bc4c3d8b32 0xf6c54e477985be) (w 0x281c12e825b0662 0x8ec378864f0c1e 0xddc19d8798987f 0xb6c5b98a128f33)) (q (w 0x2042620c3b90676 0x218a621c139025e 0x2c6a622c139025e 0x1d6c2fb8641046e) (w 0x16f4376864f1836 0x8ec2fb4c478c2e 0x185c2de8c498c9e 0x9fc60a4c4b8de2))) (q (q (w 0x3056201875d0ebe 0x305c43c83d5080d 0xafc1658bd490f3 0x101a626c4090806) (w 0x305c15f8c4f879a 0x21e42014c4d989a 0x3146016830c90f3 0x9bc5cdcb9b05d2)) (q (w 0x102420188690546 0x1d840e34c53862a 0x2bca62bc30b18ab 0x135262cc4bb0972) (w 0x2b0417d4c5b9686 0x2a62560ca9f1496 0x2a6627d873d0506 0x1ba435f851d0e09))))) (q (q (q (q (w 0x317e38b875c98bb 0x314e1cd86c718a5 0xc3c01682890449 0x13ec39e869d061a) (w 0xba45cd830e98c3 0xb2c15f826e9737 0xb2e0898774857f 0x2bd2631c2e917ad)) (q (w 0x5040624af585c2 0x3ac0c682eb0992 0x319e171832098cb 0x1bbc62f41138226) (w 0x25cc1eb88f698d3 0xf3c1e8890c98d7 0x4440b14c6b98d6 0x19dc1904111819a))) (q (q (w 0x292c3ee84d70d06 0x45c0b1879d0f36 0x31b634183208cef 0x1cf25b3c55516cd) (w 0x124c0434c6f8e36 0x3bc081840a8927 0x27ee22089fa98e3 0x24006800f1031)) (q (w 0x24006881c98e7 0xf5c2024c7593ce 0x31e61e783fe98ef 0x7f410185cb123d) (w 0x46e08d82ca98f7 0x1e6a165c14714bd 0x99c3f74885910a 0x28723f7c353078a)))) (q (q (q (w 0x52c5c64a1d8d9a 0x104420684d294bf 0x31f63228a5c971b 0x18943cb88610c75) (w 0x1bcc22385028c77 0x31fe173830e90c3 0x2bda640c3e318bd 0x3092641c62f0556)) (q (w 0x32161e88401072e 0x213631b841f1099 0x2ff2643c03f0bd5 0x21ca149c2970526) (w 0x1bfc2e58297909e 0x21ce35486d50b72 0x135c26a841f18b1 0x12942f34c89971a))) (q (q (w 0xe6c1cc88ec9917 0x1b1c1cd8c7e991b 0xf601e8c86991f 0x59c643c7a310ed) (w 0x193c3344c918dfe 0x1b1c1cd8b2a9927 0x325e1e88400992b 0x3266243848b0ba1)) (q (w 0x279264dc6450791 0x32764f08981146a 0x1d7a245c48b0b91 0x6240e84c9f8c9e) (w 0xf20c4c2610786 0x301a01ec6d50b72 0xc420a42618daa 0x301e32282248787)))))) (q (q (q (q (q (w 0x24007800d1029 0x328636a8bfc902b 0x206a651c6f7066d 0x193c2fe4ca58206) (w 0x260c6394ca78dde 0x189431485c89307 0x32a632a888a98e7 0x31f636383a518f9)) (q (w 0x105a655c2290671 0xb342024cad801e 0x2f5a657c3d7184a 0x326c3354cb18e36) (w 0xe9c1854c9b880a 0x194c12085f69967 0xf4460a8c84996b 0x344204c158de2))) (q (q (w 0x270e4e1800f0012 0x17d2642c3cd0801 0x111c327850d0d3e 0x1a643b14cb78c1a) (w 0x329c65b85f517be 0x2f7e22386f30c9e 0x1bdc224814b0a11 0x31f4558875c994f)) (q (w 0x12e42694cb78e2e 0x32e638d87408973 0x303265dc3cb1849 0x32f616682c10796) (w 0xffa5efc60d17bd 0xb5c64d4cbf85ae 0x33063068c929937 0x218628d84c110c1)))) (q (q (q (w 0x17ec2fa82ab04dd 0x1cf432286990e36 0x111c2314cc389f6 0x19343a94cc58c1a) (w 0x2a8448c4cc78cfa 0x332e38d873a9993 0x31a444582ad1859 0x12041124ccd98fa)) (q (w 0x17f2240c6c11656 0x191439d4ccf8ca6 0x1202668c26f15ee 0x120661787b1170a) (w 0x30923d8c00d0785 0xe8c59b8b8587ca 0x59c4ff831c985f 0x334e52584d893ff))) (q (q (w 0x279e4f3800f18e9 0x139a63ac11713fd 0x31d228ec4c10a3a 0x1e840af4c758772) (w 0x57e3cf815e99ab 0x1e7e16682c104dd 0x1d7a66bcc7d0795 0x11246564cd98cba)) (q (w 0x1d840de4cad8882 0xb0c0554cdb8626 0x337e077841699bb 0x1192670c4c11439) (w 0xaac1224ce38856 0x16fa672c5fb0bea 0x9c22d45bf8c62 0x10dc22d463188c6))))) (q (q (q (q (w 0x33a607784e899cf 0x2ff2628cc51061d 0x52c2824ceb8c9a 0x195458c4ced8892) (w 0xb0c04980aa99df 0x195c1f2875a99e3 0x40459b830e99e7 0x3144603830c99eb)) (q (w 0x301e34886970e76 0x262a67bc0d91705 0xee41904cf9971a 0x209c2694cfb822e) (w 0x8b4191485190a2 0x1f143e0877b0236 0x8cc1f083308237 0x33fe119833099fb))) (q (q (w 0x3122106c2770419 0x37426a42778c1e 0x1b8408d44d58846 0x31263558b948237) (w 0x17da680c64d0bd1 0x17c637285f50be2 0x1c12681c3670c65 0x1872682c6e90a4a)) (q (w 0x84043452d8a5a 0x16ca055c0ab015a 0x129c2284d078b36 0x342e35f84e89a13) (w 0x24b41e68c17179d 0x24fc629892b067e 0x2042686cc231282 0x5ec0738d0f80c2)))) (q (q (q (w 0x2eac6218d1182ee 0x27bc49582e70d8e 0xd9c39d4d138692 0xa8c434826f0c7a) (w 0x1b0c49f839b0812 0x10c46218ba69a2b 0x1a742eb85dd0c0e 0x9f439d86910d32)) (q (w 0x305c13784090c92 0xcfc49683cd078e 0x34343618d151256 0x14d449f8d13125e) (w 0x343a2eecc231282 0x310c0bb817b01ca 0x1d944a240e59462 0x24b449783d11463))) (q (q (w 0x5f25d3c33f0692 0x3444686c06b01ee 0x251461583ca9a1f 0x24dc2888b950b12) (w 0x2354408855f0276 0x31c18080f301ce 0x1b6408786a7127e 0x34346878c43125a)) (q (w 0x2e3a68ac5351256 0x345451883cb072e 0x343c62189ef125e 0x250c5d3892b1a1a) (w 0x250429a893f0bba 0xc522eec8f31846 0x22c20343158d8e 0xcfc497892b0806))))))) (q (q (q (q (q (q (w 0x1ac621892d13de 0x14d449f817702fa 0x22e2ee8c231282 0x100c20382a51669) (w 0x31244a2857f0ebe 0x24bc49b85110eca 0x27bc2af813b0db2 0x43c46a8811125a)) (q (w 0x343c07980e71886 0x24fc49583011a1a 0x177461189410a6a 0x1182180c08b018e) (w 0x2ee401785f30bde 0x2f640b58c430eb6 0x5ae49f8b290de2 0x16242af85111729))) (q (q (w 0x4f407c8937126a 0x1a9c063810f1886 0x18412344618da6 0x11840bd832f10d6) (w 0xd841ae816b128a 0x101c1d7827f04de 0x2354392893f0806 0xd24496892f01ca)) (q (w 0x14d418082f5067e 0x17744798c231282 0x1bc45a9408b8116 0x101c1c7879e81cb) (w 0x250c689892f0806 0x14d449f85dd0116 0x2da2045cc231282 0x77c19781e3095a)))) (q (q (q (w 0xd2405c892f079e 0x184038892b1022 0x2f140bb817b1a1e 0x4cc408416b826a) (w 0x24ac6868d0f025a 0x22c0b5892d067e 0x22e29a8c231282 0x25120b5c76b1285)) (q (w 0x15b427243018ed2 0x118631e873886bb 0x12b61e886f110f1 0xe3c60b879f189d) (w 0x1bd40f545dd979e 0x17be2aa85ae83d7 0x21ae376864f1979 0x235243cc7651285))) (q (q (w 0x18dc39a49ef8732 0x2e3e0228be496d3 0x20425d3c63f0cd5 0x1e1417f4be58012) (w 0x1a543824c43840a 0xcd402281789a1f 0x8fe11f832e9a27 0xe3268ac06502f9)) (q (w 0x10625f6c39d17da 0x4cc0bd4d1780c2 0x3c0068be49a33 0x30ac1e5840297cb) (w 0x5dc021817c9a37 0x347e5f585da9a3b 0x34863b787ff0849 0x175a691c57f0eb9))))) (q (q (q (q (w 0x21e2692c641043e 0x16f42eb4d278736 0x2fd61568bf49a53 0x34ae09f81451021) (w 0x27ca696c0eb1021 0x12c1234d2f8dbe 0xe842bc8a2a9a63 0x34ce36d8b948af3)) (q (w 0x100c3af82a50719 0x2c6a590cb2107ae 0x2ac43af875d17ea 0x34de0bf81ae9a6b) (w 0xd14496893f179d 0x22c45986c11282 0x1d940e989449a73 0x24b469c8b3517ea))) (q (q (w 0x1b1c4a08943068a 0x24fc343868f0d82 0x2f420e9c08b1166 0x22cc1a2892d05ce) (w 0x2f4649f8b350116 0x34e6293842d09c5 0x2f465e88d271289 0x19fe4fe88530cfd)) (q (w 0x2f44693cc231281 0x34ee2998ac297a3 0x34f61e38a9d0811 0x46469fc5891729) (w 0x350e1e38a9c9a83 0x2cac49f8403070a 0x14cc4a08345125a 0x74c5e8808b1166)))) (q (q (q (w 0x2cac49f8d3c870b 0x2f442018bd103a6 0x9f430c82249a7b 0x1a5c628830d0812) (w 0xd144a087050e16 0x22cc1c28d3d125a 0x74e5e881d30116 0x13ea112cd431655)) (q (w 0x1240f243858ada 0xd2c6934bd1865e 0x22c45981d31256 0x34f635e870683a7) (w 0x2cca6a1c0c71679 0x14cc3824b338746 0x2d3c36086eb1a8b 0xd344a083471256))) (q (q (w 0x22c45981d3125e 0x74e07e8d2c8117 0xc84089822b15e9 0x164c2d64af5863a) (w 0x34b628f85b2969f 0x150629e854109ad 0xc7e0ff8201063d 0x2f526a3c11f09f1)) (q (w 0x2a725eac401190a 0x2a76204840306ca 0x26926a4c42f09c5 0x316c0b14d4b8e7a) (w 0x15242a685ae98b7 0xc3c17583c29a9b 0x35c0b14d4f8616 0x354e43389309aa3)))))) (q (q (q (q (q (w 0x2e42054d558a66 0x356630f89309aaf 0x351a6adc6bb0e06 0x1b8c208840f0a26) (w 0x357e55282fa9abb 0x7926b0c6570ebd 0x355a6b1c75f055e 0x143c2d74d5781f2)) (q (w 0x359e29a85ae9acb 0x35a62a4854d0b61 0x19da516c52b1459 0x14642d74d6b83d2) (w 0x35be28f85ac9adb 0x207c4fe8d5d131e 0x104428b80df09b2 0x263a6b8c6ad081a))) (q (q (w 0x35d628c8d739a8e 0x35de07f842f09c9 0x1ab417d837711b9 0x102c4a580ff05b6) (w 0xd0c06380b918e2 0x1bfc14b85c89af3 0x1d6437689970c02 0x10343b489a90cae)) (q (w 0x1aa41a186d90826 0x9bc4c98d65052f 0xd7c14686350c7a 0x15444ce873d0e72) (w 0xc4a6b2c5490a9a 0x1dac4d04d7b8432 0x10442078a189afb 0x35fe11083129433)))) (q (q (q (w 0x1c5c4ce8d6119a1 0x360e22185f49b03 0xc2a6c2c6ed0cb6 0x193c3ac4d878432) (w 0x1dac4d24d898dda 0x36363b489a89b17 0x165c2d74d8f942e 0x364e03a89309b23)) (q (w 0x24c26becd7d1349 0x15fc2d84d9580d2 0x366629a85b49b2f 0x366e32a85990ebd) (w 0x67c0d0800f06ca 0x15d42b88ac51b3b 0x1da43b589a9134a 0x15c46ce4d9f933a))) (q (q (w 0x20ac5c64d9d8aea 0x1aac36c85111432 0x368e2ca85b29b43 0x2b1447d8da1131e) (w 0x3c004840a9b4b 0x367e29a8d9e9b4f 0x36a66b489751b32 0xd7c6d5c3650805)) (q (w 0x2e40dc8dad8346 0x2a7654e830a9b5f 0x43c0b94db18376 0x207c4fe84f91b2a) (w 0x143c2918b8d131e 0x36ce3558411081e 0x36cc2888bb5131d 0x36944d44db58aaa))))) (q (q (q (q (w 0x2e3440f87870e1e 0x252c16d8db31b6a 0x15cc4d280091b62 0x26742058dad0aea) (w 0x155436c84130822 0x5da6d8cdaf0d56 0x36d605e8db38a6a 0x2a2a6dbc0e105f5)) (q (w 0x36d46d84a8b8d96 0x68a6d7c98b1b5e 0x5da6d8c35f0732 0x36ba6dac0bd0a56) (w 0x25846b48da90a56 0x102c6ca817c9b73 0x36bc6ab8db51b72 0x355e6b48da912c2))) (q (q (w 0x13ea6d4c2890445 0xb4c26e4daf8742 0x36d603a817889bb 0x5f405e8d950815) (w 0x1bcc52a4d9582ee 0x2f1409b819e94ab 0x365405c840b01e2 0x24c26dccd690a46)) (q (w 0x36ee1b2835f1502 0x28ea6dec52b0b69 0x16bc6ca857f018e 0x262c206840f0a6a) (w 0x355c6dc898f1b7a 0x68415c81529aaf 0xd7c1cc8397166a 0x24c26cac99d153a)))) (q (q (q (w 0x1aac4c58c711b0e 0x264c35389a50736 0x10b42744c718d52 0x36fe3038ce49b73) (w 0x24c26e0c86b1925 0x33844c74dc39b2a 0x143c28b85151316 0x370e6b48dc299c3)) (q (w 0x8a4169862104ad 0x21b442982611262 0x1b6420786010dfe 0x18346e04dc59326) (w 0x37144cb87651352 0x37064d28345133a 0x37026e2c59d0ebd 0xda462886c70d96))) (q (q (w 0xb467080fd0346 0x370c05c840b1b62 0x355c45d8d6918e2 0x2e5c4d44c7192c2) (w 0xd9436289a50eca 0x2e40d1819f0212 0x117a084c6890d0e 0x17fc3008997088e)) (q (w 0x213c6a385c9131e 0x207c412863513fa 0x1b3c28b84d909f6 0x4240dc80ff1316) (w 0x104c2068411081e 0x1ab445d86d90df2 0xbc06389931296 0x42608481b70046))))))))) (q (q (q (q (q (q (q (q (w 0xbec386872b1a95 0x20a440f87850f0e 0x3fc4c5851709b2 0x103420881b70372) (w 0x6de06386ad0826 0x6e632a85a70ebd 0xd1436c81b71b59 0x2e44a582db1176)) (q (w 0x2e420589610212 0x4266388d571ad2 0x295405e81d90299 0x18044cb851b10c2) (w 0x16d20dbc4c11aae 0x1b3e2b781d98a4e 0x35ca430c527110d 0x1c9c2e486fb036e))) (q (q (w 0x1f5c4fe8787109e 0x26941c182fb0fa2 0x1b3c46e80d710c2 0x104c2068411081e) (w 0x355c45d83450db2 0x252c356896105b6 0x426084899318e2 0x190c0dbc63119cd)) (q (w 0x111c37dc66b0a3e 0x18044d2899705a6 0x1cac4c789310bfe 0x21bc3a18d5d0dfe) (w 0x292c3c289fd0f0e 0x37c26c8829103e 0x264c084898b0a2e 0x1b64209840d0822)))) (q (q (q (w 0xb6c6ab88bb068a 0x31c44a586ad12c2 0x1c5c1cf873a8213 0x165469647278d86) (w 0x145c40f8b8c8faf 0x1554386898b0f0e 0x1044537873b070a 0xe1631e86c30826)) (q (w 0xe7c3cf81530341 0x26941c2835f0742 0x26743eb89a90eca 0xb6c6ab88bb0db2) (w 0x31c44a586ad12c2 0x1c9a1c2cd690212 0x1b3c46e47278c92 0x1cac67c82fb01ae))) (q (q (w 0x2372670c6ad0e52 0xbec4c580d70af2 0x23722bcc2db0e86 0xdbc1bf873d0aea) (w 0x1c5436187c70af2 0x1d244d48ce1134a 0xc8438683590532 0x1f943c28a4b0d0a)) (q (w 0x351c08f8835105a 0xe144c78515163a 0x266c48b8411081e 0xd1436c846f0826) (w 0x258416d8d571176 0x424638894b0d5a 0x4246c589748213 0xe1638b8aca86b3))))) (q (q (q (q (w 0x11be4ba87691352 0x6846ce835f1455 0x33441f28d808af3 0x1c5c2bc81970b3a) (w 0x1b1c4ce87691352 0x245e4ca88348af3 0x25d46b4846f0af1 0x139a237c3590212)) (q (w 0x262c58386c51aea 0x45c67d8a010fc6 0x15d447d83b903e2 0x2e4208840f031a) (w 0x2a6a2bcc2db0186 0x263c2aa898b0a32 0x209c6a381af09b2 0x1f443ec89fd0f06))) (q (q (w 0x7dc1bb80d705f6 0x1044207857911ba 0x30c05c817f081a 0x1b14609457985b6) (w 0x15e428785171316 0x30c237894b0d5a 0x22ec1a286d90172 0x4244ba89611aae)) (q (w 0x15b46a4446f86b2 0x262c4c784c10d8a 0x15e628785170a2a 0x21823c1c5271a91) (w 0x351c41a87851af2 0x15b43c184c1131e 0x1b64208840f0d8a 0x23723c1c40b0af2)))) (q (q (q (w 0x37c06c894b1596 0x351c4168a4b09b2 0x26a438b851f131e 0x1034208840f0ed2) (w 0x15e635585790db2 0x16744108c69131d 0x67c0fb80d906ca 0x218620788dd0346)) (q (w 0x21844cac5750b69 0x262c2bc87691352 0x22ec1a28d690f06 0x4244ba89611aae) (w 0x426237840b06b2 0x16d21acc78505f5 0x15e6294846f8ada 0x1c5c3c386dd1351))) (q (q (w 0x1e0e20984110e1a 0x3c40e3802102e9 0x218638b8cf28043 0x364254dc5370b69) (w 0x357426c898f0a1e 0x1f443ec89fd104e 0x103420880df0e86 0x2a6c45d4b1d8d72)) (q (w 0x15d41d3894b163a 0xdbc1af81a50346 0x31c6028312963b 0x19cc16d84d91296) (w 0x20b43f28a4b0642 0x263c08f8d5d106a 0xd042da850f0a42 0x1b741dd8a9b1176)))))) (q (q (q (q (q (w 0x10442ba8a2b1352 0x2a6e58e86bb081a 0xd040fb80d918b5 0x14dc4c788bb023e) (w 0x3016206850f0a42 0x15c400485551a0e 0x68c0cf836b0e7a 0x262c58e8a9b11ba)) (q (w 0x35a44b0899d0af2 0x102c08489a10d76 0x27c4498457992ea 0xbcc1b481a3074e) (w 0xbce2058d690af2 0xa8c0d28b231261 0x2674204840306ca 0xda61798d690742))) (q (q (w 0xbcc1b48dbb0345 0xc3c4a542f39ad2 0x15e629b817686d3 0x100c20482a31571) (w 0x1b8c27c4a9b933a 0x2a6a55cc411081e 0x1aec39d8a9b9b56 0x2c8e35d873c963b)) (q (w 0x1aec59184950e75 0xda619d83689647 0x316e0f68d0711f5 0x6ba638c0d91041) (w 0x1ae407082fb145e 0xc3c4a582db06ee 0x15b446e898b18b6 0xda40bf85550aea)))) (q (q (q (w 0x1cf435d80b90182 0x301446e40c18d76 0x1cf44c585550aea 0x2c8c00780c10a52) (w 0x1aec4ce8b1d12ea 0x22ec5bb898a8183 0xda620785370a52 0x2962517c6911ab5)) (q (w 0x15dc28e4a598a42 0x45c19e83208a3b 0x28bc060457785b6 0x2f405c85788183) (w 0x3845df82fa945f 0x2c7620684110d72 0x2c8e3748a590341 0x1f6228ec6bb0a39))) (q (q (w 0x7c43a181d10f66 0x23ec4a583b9022e 0x262c591818d074e 0x15fc253800f0a3a) (w 0x5fc4ce85070a12 0xdbc05e80c30172 0x74629086e906be 0x252c1d38b7711b9)) (q (w 0x357441a87850e86 0x14761a0836f081e 0x237435d83691825 0xda628e898b0682) (w 0xda40dd852909cd 0x7444c7851d1316 0x6ee06180b90d76 0x74635d85291825))))) (q (q (q (q (w 0x144c35c8ac11059 0x10340e8898b1aba 0x29620e8c0d7067a 0x252c0e8898f0dd2) (w 0xe841cd88dd0342 0x28bc45d81bb12ea 0x2f4060836f06be 0x258417980b90186)) (q (w 0x30608489a11ad2 0x1d7a061c2d5015d 0x75c3ae41bb8caa 0xd943ae41d1829a) (w 0x1b0418741d786d6 0x284c3718aec85e7 0x23ec4c783b9024e 0x1044207859d0b2a))) (q (q (w 0xec420343698afe 0x14766ac8b7086d7 0x25d23d9c1091342 0x252c06389311b2a) (w 0x292c16d84d90ece 0x13cc358882d0d0a 0x1484294898f1316 0x103c6ac870b0a1e)) (q (w 0x1b74209840d0822 0x16c2517c57f0e1e 0x292c67c8a598aaa 0x262c6a386b1105a) (w 0x143c2908529131e 0x28bc6a98411081e 0x35a43d988bb0dba 0x4244d080c1134a)))) (q (q (q (w 0x15ac2724a2f92c2 0x165405e81d095db 0x144c51b41d1942e 0x37c0e8898f1aba) (w 0x1a2434686bf1316 0x258420684110e02 0x26a437287b31176 0x1acc08489a1145e)) (q (w 0x28da0e8c0c1134a 0x263c4c58d5d01be 0x104428785210a52 0x35640e84701881a) (w 0x25844a586b30e02 0x1ecc45d80c1134a 0x2c9a060c1091342 0x26a406086e51ab2))) (q (q (w 0x30608489a1145e 0x426281804d0a0d 0x51c0e8c44f0a09 0x15d42b8819f001a) (w 0x1ba4381444f8016 0x1c06290870a8dd3 0x13623d9c63d0bad 0x103420886b901be)) (q (w 0x1a2c32785f0945f 0x184c38545f18e06 0x2dde09981e49647 0xbea5dfc2d50cd1) (w 0x301616d86b30676 0x68a62dc6c91b71 0x5ca670c71b0aa2 0xa5c4c94ce780be))))))) (q (q (q (q (q (q (w 0x68a14bc6350c7a 0x338439e835f1aca 0x30400586c50ada 0x35264b08d551342) (w 0x22ec41a80d706b1 0x43c099850f1572 0x25c2a681e50b5e 0x1ab40d1819d07a6)) (q (w 0xd7c60b82db067e 0x2a1c39e894b06de 0x15b43628d4912ea 0x35544d08961133a) (w 0x3040058ce111ba 0x36451b8d5c86b3 0x11821e9c40d0822 0x2645bb4a378d86))) (q (q (w 0x15c40d1800d06ca 0x286447d85b10a92 0x28ec40f857f13fa 0x10444ce840f09b2) (w 0x22ec00586d9081a 0x2374355851107a6 0x252c1cd8a9c9433 0x267450c80c701c2)) (q (w 0x15246cf4a1991ba 0x7941f28d8c950f 0x67404b854d0266 0x26741af8af70346) (w 0x262c070894b0016 0x252c363873d11ba 0x2a1c0058ce101c2 0xf4c45d8a1912ea)))) (q (q (q (w 0x262c28888dd0d56 0x25c6cb8a3a812f 0x22ec50c8975150e 0x262c355851107a6) (w 0x103420788dd06b2 0x25846aa89a10182 0x26a41b485b0812f 0x252c1a185750ed2)) (q (w 0x35544d080970d8e 0xda414b435992c2 0x2b2c39c8b011296 0x1da44d487171456) (w 0x25c2ba899d06b2 0x35544d083430a22 0x2a6c27d429792c2 0x15d414b89750742))) (q (q (w 0x36f44c54297812e 0xa5e04b8575052e 0x262c1acc5270b59 0x2b2c4a58a2f06d2) (w 0x15d43b489a90e2e 0x351c4168a4b068a 0x145436c840f0822 0x12ac26589309433)) (q (w 0x1aa42e4800d0bfe 0x2a842d889930a9a 0x104c206899d14de 0x15d41d084fb0c6a) (w 0x20b44fc8a1912ea 0xa5c45d85151a8e 0x304208840f012e 0x25846aa89a10db2))))) (q (q (q (q (w 0x6942cb85b0812f 0xa5e005871b0aa2 0x15342c984990019 0x262c0858d71038e) (w 0x2b2c39e894b0d8a 0x15d41d084fb052e 0x22ec002800b133a 0x15342cb819e8217)) (q (w 0x132e6b8894a852f 0x154600582970b61 0x51c1b2809903c9 0x15c40cf81a3001a) (w 0xa5c2a88a878a92 0x42e005899d0216 0x15460058297150d 0xd943b48c691351))) (q (q (w 0x2c14b81a3150f 0x2c14b8a868347 0x363a543c10b12ea 0x42c4ba81a30a9e) (w 0x2c543819d028e 0x68e3778ccc828f 0x1da46b889a91296 0x6740a385191316)) (q (w 0x267414b8551150e 0x42c4ba88bb0016 0x1c5c56584ca828f 0x262c2ba87691352) (w 0x42c4ba88bb0a32 0x268404b898f028e 0x132e4b080c11aaa 0x51c26585750b5d)))) (q (q (q (w 0x35544d08097131e 0x36320a3c9610182 0x42c4ba81470b2a 0x25846aa89a10182) (w 0xa5a085c097131e 0x51e291800b132a 0x148c4ce844f0b5d 0x42c2918147158e)) (q (w 0x25e0608097131e 0xb2a085c2db0d09 0x25c6be41478b2e 0xb6c17d42979aaa) (w 0x113e09d817a8597 0x6741d8835f0805 0x5ec08781330642 0xbec3e887dd0016))) (q (q (w 0x237416d833f0706 0x31c07d80f51296 0x14d403086a70db2 0x67c2b785b4833b) (w 0x6740ba81331a9a 0x5d629a80610016 0x14d42da85551b49 0x67e3b289a8833b)) (q (w 0x5d60ba898b033a 0x26a20cecdbb0349 0x26a2265c7650fae 0x33e22a7c765158a) (w 0x6722a8c5550ade 0x25d4005854f1a9a 0x30404b89a5052e 0x6722a7cd551342)))))) (q (q (q (q (q (w 0x29646d0419d8a9a 0x147c293898f1316 0x6764d0819d11f6 0x149c4c783d31315) (w 0x1a9c46e850f0a3e 0x16c24cac9a11176 0x26a4525859d0aa2 0x263c6a38765105a)) (q (w 0x143c0ce89950a3e 0x25d40ba88bb0a9e 0x25c4d286a7052e 0x2c6aa89a10db2) (w 0x2584208840f0182 0x3061cc81c0812f 0x25d43b58a191349 0x28bc063894b0182))) (q (q (w 0x2374525855109b2 0x351c35583d3105a 0x147c293898f1316 0x25c2068411081e) (w 0x5d628789610db2 0xc420cec39b14d5 0x14d445d42978432 0x10b4272417582ea)) (q (w 0x153e0ba85b487a7 0x24c24cac0c70621 0x13142734a198c2e 0x2a6e0068da6950f) (w 0x95c55cc2a7080d 0x18f46654ac7857a 0x31a62b28d8a96ef 0x369a665c64f0cc1)))) (q (q (q (w 0x26a44198599134e 0x16cc3b58769134a 0x2692634c99d18d2 0x101c1cd83cb033e) (w 0x26741698a6b1856 0x5d463489751262 0x49c27e419f8a9e 0x2ed42cd898f11f6)) (q (w 0x23ee2bf8411081e 0x16ca54dc99d1535 0x199a47dca9b11f6 0x4ec0e84c698546) (w 0x2536035894c83a3 0x338635585110dfd 0x176a67cc4c518b5 0x1b0c5f04d498b7a))) (q (q (w 0x2cec568846497c3 0x17fc4ce893100ea 0x43455084369a97 0x3314223802308b6) (w 0x18046a38997131e 0x2f846a589931176 0xdbc2ff872b134a 0x21bc17d870d0dfe)) (q (w 0x292c3c289fd0f0e 0x31c26c8829103e 0x104c2068411081e 0x1ab419f82db0db2) (w 0x10da086c98b1296 0x111c036845b1066 0x22ec6a3898f198a 0x1b64208840f1a96))))) (q (q (q (q (w 0x24c430089970bfe 0x7024cbcbe11326 0x352e07088dd0aea 0x21bc37f8783132d) (w 0x136440f8a4b13fa 0x25c20684111a96 0x1ab419f82db0db2 0x67c086898b1296)) (q (w 0x136204bc96102ea 0x1034208810d9abe 0x25d41b48d8c8f07 0x23742ba83a10b5e) (w 0x25c1b7878301c2 0x258419f82db02ea 0x262c0cf894b0d5a 0x207c4fe88fa812f))) (q (q (w 0x2edc2da85510ace 0x1ab436c80e111ba 0x207c395878686d3 0x26941b484d90f06) (w 0x104c2068411012e 0xcfc16d81750db2 0x67c4a586ad12c2 0x2a7c17d40979316)) (q (w 0x15462cc85b286d3 0x269454d87651352 0x1e0e2b685630ad6 0x25e04b81750a9e) (w 0x2c722a7c6850fbd 0x15cc4d288dd0706 0x269246ec5550ae2 0x262c288898f0996)))) (q (q (q (w 0x2ed454d44cb8f06 0x263c46e84cb0aca 0xb6c3c1898b0a22 0x67c4a585b5067e) (w 0x25e04b896102ea 0x1e1a0bac6bb14ed 0x354c4d0419f8e1e 0x25c4d08533012e)) (q (w 0x132e1bc82f8812f 0x5923c1c07511bd 0x187c59348dd9686 0x31c24c81c491bf) (w 0x1854216845a91f7 0x265e32c866292c3 0x96a53bc6550cc1 0x131c2834b1d847a))) (q (q (w 0x176c6d485d4964f 0x2ee25dbc68d0d3e 0x21ac3cf82d305da 0x26a437883d1080e) (w 0x26742ee89a50eca 0x29dc54d4bb9812e 0x18f42da85710aca 0x1da43b589a9134a)) (q (w 0x33e253bcbb912ea 0x1840bd4d4b81d2 0x2c426a9c1391a9b 0x25c53b89a10dd6) (w 0x2c4609c8d1294ef 0x13e250cca1914ed 0x104420786ff17a6 0x1bdc19c4a778dae)))))))) (q (q (q (q (q (q (q (w 0x35562ee89749a27 0x26743b28769134a 0x195454d4d57812e 0x16ac2b885650eb2) (w 0x1b0c38b863d0e72 0x2ee44ba876b134a 0x118254dc0970de2 0x26a2230c6c30e2e)) (q (w 0x286650c8d571536 0x1af404b86eb0e0d 0x219a383ca191342 0x1d42324a198a72) (w 0x2ee44ba4a9b9262 0x355e28e89a10ed6 0x5ea54dc5ff1535 0x25c09e8d599b26))) (q (q (w 0x15b436284e29ab7 0x28562b68a148d8b 0x26844ce83491aa9 0x25c6ab89a50a3a) (w 0x262c07c88869aab 0x102c6aa8a770a22 0x35640878139025e 0x25c54d8d5b131e)) (q (w 0x264c28e89a10d52 0x14d46ab89a50e0e 0x163c6ce836c8817 0x32dc6688ab11466) (w 0x30a45fb8c7d1816 0x1b1c4d486f10e2e 0x355c4ba89a50ed2 0x14744d0899d1772)))) (q (q (q (w 0x25c205894b05ce 0x147611d83348817 0x1c1e07d86cd0621 0x221e013802f02f1) (w 0x267617386cb0621 0x1b2c10c80e70621 0x29de03a817a9467 0x9fc12f4a9b8a6a)) (q (w 0x2b6e3208ada9773 0x258c013802f02f9 0x9e29a840b012e 0x3562205c78302f1) (w 0x32a2013c535004e 0xa1c11147838b32 0x1bc41f183389953 0x267610c899c9aab))) (q (q (w 0x11726abc2d31591 0x124421b406780ce 0x28226acc45b0c62 0x11cc6774d5b81be) (w 0x3596508832299df 0x34004800f102d 0xf7463149b5936a 0xb245588c0c98c7)) (q (w 0x3dc40b4c0d8de2 0xd6c1984d6981ce 0x2cdc59a83ad0d0e 0xb9c185831104fe) (w 0x15cc04181be875b 0x864174830c837f 0x299615c8a649ae3 0x2c0432982bd0cc5))))) (q (q (q (q (w 0xaf412e4d7389f6 0x1bd41984d75846e 0x12a402384509af3 0x10da6bec45b08ca) (w 0x17d26c0c02f09c2 0x1bb42fe4d8b8dda 0xe9c46d4d8d8c9e 0x97c150825a9b1f)) (q (w 0x8ba6c8caf70606 0x8be2f385eb0536 0xc8214dc5bd1321 0x32e2336c6730cda) (w 0x1df265cc26f1602 0x2122069c0d301c6 0x2324004800d001e 0x39655880e481c7))) (q (q (w 0x364e1a586ad0dfd 0x1b8c6caca110641 0x36764fe87dd023e 0xa346cfc35b04dd) (w 0x35426d2c73d0e72 0x8c12a4d5183d2 0x227c17d4da7805a 0x36a6297817c913f)) (q (w 0x3dc59e4dab80ea 0xa6e304829a9b5b 0x1a2c52dc56b14b5 0x1a740c14db18d3e) (w 0xf44201838d17da 0x10427c4bed8de2 0x21b43f289fd0646 0x132a094c12910ee)))) (q (q (q (w 0x247a265c1fd0402 0x1acc2654db98432 0x243c4ce891e8997 0x321c37f4dbb8c02) (w 0x9fc12a4c8782c6 0x370e30f87029b83 0x243c46fc6eb11bd 0x37261e68cfe9b8f)) (q (w 0x14226a1cd4309ad 0x18844874509827a 0x1b340818c309b97 0x29e60a58a789b9b) (w 0x24926e7c7651249 0x8e43f94dd18ed6 0x340668089209ba7 0x24a26eac0f71869))) (q (q (w 0x4bc3f94dd78ed2 0x1da448a4dd98272 0x96c18182251bb7 0x8e402f832f04ba) (w 0x248c07380f70fe6 0x1a1c6e58dc7124a 0x249a6eec6f11252 0x1da43b28915191e)) (q (w 0x24a46e389251bba 0x3dc6184ddd8de2 0xb9c3438ddd1bb2 0x37763b589149863) (w 0x96c4938233166a 0x85c0348dd50616 0x372c4918dd901ee 0x367a6eccdc7124a)))))) (q (q (q (q (q (w 0x1a4185825f04fe 0x249a6cfc923042e 0x1b1c6eecb351bba 0x2fe449183110616) (w 0x249461882e71bb2 0x1a340624ddf9b8e 0xf1c1b28b031bc3 0x377c1088c0304de)) (q (w 0x372c4918d9f0fe6 0xcd411c833717f2 0x367e61882e71bb2 0x377e07380f70fe5) (w 0x376419a82391b3e 0x2cb2618c2e71862 0x84410c826f0b7e 0x249a596c9230612))) (q (q (w 0x245418686c70ece 0xf6c1e3835b1252 0x1d944944d9f85ce 0x1dac48a8c091bb3) (w 0x371c49286c7124e 0xc341d28ddc9bc7 0x2cb46cf826f1bc6 0xcdc5fc89230176)) (q (w 0x249417383350476 0x378c6284b2d9b8e 0x97c6cf826f04fe 0x2cb43f982170046) (w 0xcd45fc83370472 0x2cb66e582e71246 0x367e10b802304b5 0x8945588dd71229)))) (q (q (q (w 0x97418483030422 0x367c3f9804304b6 0x371c49289230652 0x249a112c0b71b96) (w 0x176431e8dd78ed6 0x7dc6438601123e 0x24526eec6d5069a 0x145c6ee8de385a6)) (q (w 0x246c469825f0d56 0x85c01780fd0046 0x8ec3f989211b9a 0x2dc11283310096) (w 0x24941738b2d021e 0x30c44588dcb1b8e 0x1da46f14225818e 0x367c3f9804304ba))) (q (q (w 0x24a46e580b7065a 0x371c49282250de2 0x8441698bd4965b 0x2aba5eac9230606) (w 0xc3459a8ddd879a 0x1a1c173892317aa 0x24a46ed8b2d044a 0x371c49282250de2)) (q (w 0x371c3b48924844b 0x2f5661a8dd6965b 0x292409f81450fe6 0x24941738b2d1252) (w 0x375a596c2251b8e 0x371c492892315ee 0x8e405e814e9bb7 0x2ac4137833106da))))) (q (q (q (q (w 0xc2c34482111806 0xb9c4918ddb061e 0x24a437884ef044a 0x371c4928b2d0ed2) (w 0x24a43788cfd1862 0x371c49282e70ed2 0x1fcc10b8256965b 0x2fe419881430546)) (q (w 0x1bdc53c8dcb0466 0xeb412b4cfd85ce 0x50c3f98217186a 0x8946e58923066a) (w 0x33f417386f714f2 0x321c06c88d2875b 0x246c1858517166e 0x1fcc0f88dcd042e))) (q (q (w 0x43c0a4814311e2 0x267448f86a91246 0x29e461888b1069a 0x1b5467e82e70dee) (w 0xeb411d89211b76 0x371c4928b2d123a 0x2f5449243ad844a 0x375a5eac2251b8e)) (q (w 0xd941378b3d0d8e 0x2f543f984c9018a 0x29e467e83ad066e 0x248c596891d0dee) (w 0x8946e3892505ce 0xcc405e8dd2875b 0x9bc1e3836d066e 0x1a1c34482170422)))) (q (q (q (w 0x248c59a830f0616 0xeb448a822505ce 0x8cc5ec8dd8965b 0x24546478927165a) (w 0x24941738225075a 0x2482112c90f1b8e 0x7fc21c844704c2 0x1194231841d1576)) (q (w 0xeb6354820303fa 0x248c3b58bcf1229 0x3c00487f29577 0x2f82596c599134e) (w 0x9bc02f8b9b06ce 0x21a4151813b02f6 0xc5420484031bbe 0x21a636389230736))) (q (q (w 0x24925eac05f121d 0x190c52e4c318e16 0x3416682892499fb 0xf9a227cbd5089d) (w 0x4dc6a789290726 0x140427f84650ed2 0x243c03a8b3b02f2 0x113c6ef86c70bfe)) (q (w 0x4de1128869122a 0x4c448f894d0fe5 0x188403a8179075a 0x1bbc2ca8c5e875b) (w 0xc7c49483b10a03 0x1b6410081ff15d6 0x2f7c680431f8686 0x1bbc2ca888b075a))))))) (q (q (q (q (q (q (w 0x1f8442c87691252 0x80c0ff8137063e 0x245436c844f1bbe 0x4de112891310d2) (w 0xeb63f088590bd1 0x4de36381371a09 0x5ea227c6a30621 0x377c0bb47e1821e)) (q (w 0x1f8608787e100be 0x18d438385cd1b71 0xd7427686a3083a 0x246c07d856d1826) (w 0x1f744fc886d19c2 0x8040ff83230fbe 0x1b8c363820303fa 0x187449282251226))) (q (q (w 0x4dc48e890f0fc2 0xd0c0ce8914826f 0x894489890f026e 0x353a09bc61d124a) (w 0x22042328af71bbe 0x180449080751aea 0x187449286c71246 0x364209bc1371b96)) (q (w 0x175c5f58be900ea 0x86436389230c7a 0x243c6e58137123e 0x3400787f2826f) (w 0x14d409b435d8012 0xc8c08f891c826f 0x1b6410081ff063e 0x1654666431f868a)))) (q (q (q (w 0x45c48e88f10dde 0x7dc06c81631412 0x24a438b8acb11a6 0xd1449185170ed2) (w 0x22c418f87e30f42 0x4de1128913026e 0x246c112c52708dd 0x243a09bc137063f)) (q (w 0x24541cd84ed94d6 0x2dd44924137826e 0x17fc5ba45cd826e 0x1fce08f83228fc3) (w 0x1734311c623121d 0x2d0209bc137124a 0x1bb45a945cd843e 0x2e41b648698c9e))) (q (q (w 0x2bae10882569103 0x1a12381c6230e05 0x80c10086b1096e 0x249c6118dd097ab) (w 0x8dc6674bdf826e 0x1b2c1c58d709827 0x2cd41e58bac999b 0x24a45d6cd1b1856)) (q (w 0x4dc49389230eca 0x2f7c48a8c23124a 0xbfc1c188d2826f 0x7f410080c701ea) (w 0x2f7e09b89110d66 0x30c62ff86fd1861 0x1c2c2e78613123d 0x14c4685841d1862))))) (q (q (q (q (w 0x2444359820303fa 0x2a7c5ef89f9026e 0x1c2e1e88ad88a63 0x24545efc7651252) (w 0xd244898c31921e 0x14c44928ccf867e 0x1acc34284b51236 0x80410181371222)) (q (w 0x339e09c8ce68a63 0x2452680c2d3121d 0x132c17c836f09da 0x1acc54f81fd0a62) (w 0x13b610081371222 0x14c637586bf0e05 0x4dc48883470995 0x12d42938c5a9a0b))) (q (q (w 0x346c3988c7a9a37 0x31c101868513f2 0x1acc1a582fd05f2 0x24440fe8201153e) (w 0x246c2988925026e 0x2b9268dc4ed1162 0x243c11d899108aa 0x1b2448f86011242)) (q (w 0x353e27584e50d16 0x11644c8868b09cd 0x243c11d8ae508a6 0x10b448f86011242) (w 0x12d468d856f1a9e 0x341448a82030d0a 0xbf406b88d3018e 0x80454f86b30696)))) (q (q (q (w 0x372c09b891103fa 0x22c448d8531124a 0x1b3c469445989da 0x244c19e82fd01ae) (w 0x80427688b108b2 0x4dc48886b303fa 0x132a22cca9f1236 0x12d609b89110692)) (q (w 0x1c0a265c6550cd1 0x1c3c49486bf0dca 0x13b639582f889cf 0x244435981fd0402) (w 0x14c654f8459026e 0x244a109c21304bd 0x14c419f890f17be 0x12d448a81371222))) (q (q (w 0x246c22c84e7124a 0x10b448f4459953e 0x193c4908d7d0c02 0x340433444b58bfe) (w 0x24543b28929096a 0x17fc48d84ef0ed6 0x244225ac91b0a4e 0x2cb2273c137199e)) (q (w 0x16d42d9856b0ac6 0x1bfc3b2850f1252 0x1acc49184b509ce 0x21bc48d81371222) (w 0x14b4492445988b2 0x1fca22cc91b08b2 0x244410081ff067a 0x188c5b844b5826e)))))) (q (q (q (q (q (w 0x14b629a8ac489cf 0x49c47887651252 0x139c492833f0646 0x8040ff81371222) (w 0x14c619f86fe83ff 0x139c49246238a22 0x2444359862309cf 0x7fc3ee886d026e)) (q (w 0x17fc5b8470388b2 0xcfc27647038e06 0x2a7c5ea8703124a 0x7f410081ff0fbe) (w 0x116409b89110d66 0x13b6176833083ff 0x80417c836f1575 0x4dc48886b303fa))) (q (q (w 0x2452381c1ff1226 0x24a4469876b17da 0x1e1c413870f1832 0x80438187d10fb2) (w 0x244435982031246 0x7fc48984b7026e 0x30c2381c4590a22 0x4dc48887030692)) (q (w 0x7fe27381ff1226 0x7f45988a430969 0x2dd2273c1371222 0x1fce48787038c3e) (w 0x1e1c413872909ad 0xd2c5a687d10fb2 0x37c28987f3124a 0x116425b81ff1162)))) (q (q (q (w 0x244410182010d66 0x303433441ff826e 0x248c434864f07c2 0x1da42ee891488b3) (w 0x180449084591252 0x244c0ff89271246 0x1bfc2ff87dd096a 0xd2c5a68a9f10de)) (q (w 0x144409b89110d72 0x249c51b891e88b3 0x116448744b58e1a 0x37c26b8555096a) (w 0x8043c3851103fe 0x4dc48886b90406 0x2ad463d4459896e 0x3844698be10aea))) (q (q (w 0x27e417c82fd06de 0x338443b886f0f0a 0x7fc49381fd0402 0x12d609b89110d72) (w 0xcfc48989230bb9 0x4dc4888349122a 0x245629a846491e3 0x1ae426c841d00ea)) (q (w 0x246e2ff81371222 0x234c48fc5751b31 0x23c425a891b01c2 0x14440ff8927121e) (w 0x80c10087870e1a 0x12dc09b89110d72 0x234a101c4591162 0x15542ba84d701c2))))) (q (q (w 0x116609b89110d72 0x10fa25ac53516d5 0x80c49248d3900e 0x22c422c8d988407) (w 0x80c3e888f1169a 0x244425b81ff124e 0x80e4928511026e 0x22c406384b5121d)) (w 0x7f41008b4d05fa 0x23c409b89110d72 0x249410188290f0a 0x9bc1ff124e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(3,963870386419851397),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(16,66498889919007499012456581),(19,1253443),(30,108203325436006141721239559),(51,972886384317702277),(61,314292731255246468189317730161955249549109068986220561),(69,1376313),(75,1491011),(82,6494042135699504857224),(85,7527064310176384426126),(90,129660319644891343849947155),(96,8117436686676624883860),(97,92918464479368),(105,123615801299355078483943430),(113,981897982155882520),(114,9408979019155184738476),(132,9076798002144061571207),(133,1032478869355459468289500438581),(134,19275591001400993670946697155134767124),(136,693273021504043187489376247827),(137,93696104730989123407650835),(141,231979223474086450316355096171151171724534633090662404),(148,7646760601025529233889616695017479),(149,118476722705714804257079302),(155,1116957584613089315),(163,118761685508231),(168,963870386419859607),(169,1053948427489345695),(170,3547457),(175,127241508693904909555367944),(181,138549740380225),(186,16980582615),(193,1107991623487602863),(194,703177750965524787600768081940),(196,1949548364349539699473732258543848147249860582330306052114),(202,9224371956933029240979),(206,139101174407337),(207,1022576860456714378504642904114),(209,77078356106898279945904287),(219,8560316189677756973254),(220,140201625632927),(221,140202632405182),(223,923324245609709713),(232,8191327264457945718919),(233,815243902068105350),(235,1148553159809392795),(236,1802453),(245,1040432131183132807),(255,68727396294691),(262,1315111018065862660),(263,1315106069726666756),(265,8560081978854747472005),(270,99517413433477),(274,2072789),(279,7261830582517546880698291272990726),(280,1324114368627269638),(287,855784546259615879),(304,108203325436006141721624614),(307,14794766160564486242338),(315,9408947490108965576873),(329,108203214755541699464142895),(331,9003042531802678108308),(333,1040457421293019305),(335,128452426897000134244352014),(351,1053948428160475281),(357,93091568025198314727579668),(359,95117487751308),(370,15089697890763104739346),(377,1121499673456427156),(379,11363464596172608667668),(384,139649252008001),(389,103366241058964),(394,139101174407316),(398,11437260579666835849238),(399,16979230755),(402,6715326459403781218327),(403,17282053251296826546188019068156821526),(407,104465886920854),(411,1107989974220185750),(428,14899970261),(430,1053962173398220835),(436,126034796609696959604080660),(437,12953452607),(450,140204712566941),(454,1053948428361777309),(470,93998336402091954316001318),(471,1135011022027219100),(481,108312969494662),(484,1053948428495978655),(485,1148546560793501868),(489,1031445275444158612),(499,631425893670432554441829171358),(517,604183655912792297255614988436),(522,108311694327940),(523,109411205955716),(524,116008275722372),(525,124804368744580),(530,1459221259950268420),(539,1026937276964839556),(543,1468229558850871302),(551,1098994319703179412),(552,1035945575865442438),(560,140204712960220),(567,16980312277),(568,15053020595190753755202),(570,112709740839044),(572,113809252466820),(575,120406322233476),(576,42208039795297803415130548696153047190),(581,881448370657337264750505599044),(582,128452353245149422426816524),(585,887303695062114436),(598,1148557008905445559),(602,11342651540),(604,102762974726249779869425732),(613,140203303493808),(614,981902380739747986),(618,102762421323925919113617413),(622,140200685936799),(626,990910679573102740),(627,4353823461295970869273),(630,1107989974488637606),(634,12617996333166656798742),(637,139104060407996),(640,140204712845502),(642,999917878962077846),(644,74356907868128918665355417),(645,14430101654),(654,9076838516396282683542),(662,17114063001),(664,930967483902603385389416112181),(672,102762974739760578751537172),(679,93998484012079937745469490),(680,17114529999),(699,93696104730988573517668377),(700,136899466543252),(733,1751956336851836994),(735,15436906723),(742,9335097462319832539309),(745,9335174023512826806453),(748,1062977070777794724),(750,139103925969079),(751,30225580658762184805892100),(759,14899937373),(760,1148554810687815911),(782,2040024),(785,7626485628130126933109549048455221),(792,127557845958789),(793,1144052860663316666),(797,37480722203628425615786028),(805,1135037413527748780),(815,1144045712428351662),(822,11437508280944943357974),(826,767599902454734154053443837974),(827,157906306158329487247986210662206088093716),(831,8376927353406708660923870835425302),(834,126035018231867610875183154),(845,93696104730989123407880214),(866,1139529467276443844),(871,1745053),(884,136905574121687),(893,76473118406814423301275824),(896,16712007895),(897,2039977),(899,959366238378950809),(900,16712122600),(901,140200686051497),(906,15053110685878018850874),(913,1144045712428294318),(915,1148557008569901229),(927,762606126184779812882075762713),(929,11363577188362450542617),(943,140203706269886),(944,125355601207437),(951,14351864145614343290884),(952,2150158270771006118218735340797956),(953,14499438098204019703812),(954,14647012050793696116740),(955,106115489980583),(956,1022563257384520706310814203923),(957,14942159955973048942596),(958,15089733908562725355524),(959,7748447747163028619411),(960,126034796753829742013726740),(961,140204713099471),(962,3547445),(963,124826092412252981700476978),(966,3252489),(967,3350793),(969,3547409),(970,14757656497436332810258),(971,14352044320389790793794),(972,215421213909605470835264708637),(975,128655813984433),(976,3514649),(977,3547417),(978,3219739),(980,3350811),(981,8191210148874180280465),(982,1067481767030931621),(983,3547421),(984,70730204155725630730969234),(985,9335151507164830122148),(986,3547423),(988,3219749),(989,3186983),(990,3285287),(992,14610298719827390726178),(993,14499618272979467206722),(994,14905446625006743552034),(995,15089914065743839068194),(996,14794766178158820032578),(998,14942340130748496445506),(999,3252549),(1001,2531609),(1002,3121461),(1003,2089175),(1005,869299194304995473),(1006,3383607),(1008,2039913),(1010,3547447),(1015,2555846072693576652367855465283614),(1016,3350847),(1017,2039843),(1021,999899734335545494),(1022,3252551),(1024,3285317),(1025,3285329),(1028,3318087),(1029,3318111),(1031,80273342496875),(1032,92368775725188),(1033,14610298737421724516418),(1034,8634103167071704154212),(1035,954843394345042004),(1036,864771401797632064),(1037,1134987379439861884),(1038,1143994578694602878),(1040,215427259092119380839597547540),(1041,103065538357668497993728060),(1043,3514709),(1045,2810197),(1047,21103969179244283185913056284169977878),(1049,16980312269),(1056,963850593599782998),(1057,819735405523927094),(1059,1035908187637710950),(1060,684627416702812184),(1062,8458074324795254058360452026114125),(1063,3481957),(1064,107900909459610304393134148),(1065,3383655),(1067,3449191),(1068,3481959),(1072,1148557009710604447),(1073,810728206269186100),(1074,657604719426961424),(1075,16711876777),(1076,140204712976574),(1077,1148546563343655089),(1080,102763306898245296610058260),(1081,299614134341578315137754267684),(1084,138549740429433),(1085,631425893301551731556127842454),(1086,7084373967159050666048),(1087,3121473),(1088,75564874335441879278198931),(1089,8191210155471250104470),(1090,3137817),(1091,972885831676248197),(1093,1148557009711120606),(1103,28135200106132086874089517689335148245979349696516),(1118,125908578640008),(1129,1765467134257324038),(1134,103064173001319434529439752),(1135,136901480063145),(1149,71636972302900499045367829),(1150,711649014467035166),(1162,127556503412872),(1163,103669742742809814099181590),(1164,1117012568181407864),(1167,16979828889),(1177,126034796825896133218549796),(1190,125908578148485),(1200,125908578640070),(1201,887309742174822532),(1211,9150409303414520447096),(1217,981897982156210240),(1222,767558490878640635589368889375),(1224,8560329705973257527465),(1226,1098977826827436053),(1227,1062977069301235887),(1228,76473007690308537493561500),(1230,1031424932129874068),(1231,130857454837965),(1233,1116972980930379896),(1235,1148546562806874247),(1237,93696437038111870624899103),(1242,981901280825409620),(1249,981902380337037398),(1263,77078319289954831235776660),(1265,869298644079460476),(1267,1144034165945630846),(1271,869298644079411228),(1272,846776247090651269),(1273,103367511432038939215175702),(1274,779213455781740692),(1275,1040440378728456328),(1276,3416421),(1277,1148536666665402575),(1278,3383639),(1279,1785005566613209172068741805162504),(1280,2393542236369772647757286555721750),(1281,3416445),(1282,113945538413550667857018900),(1283,1071984270166614182),(1284,693272719272588296476533399572),(1285,140203706269907),(1286,2810137),(1287,84931392682915844300881942),(1288,12617996333166656643094),(1289,93694961032856553415680031),(1290,140204713017557),(1291,1148536666665402518),(1292,16711491737),(1293,9002984002601855647877),(1294,972894631594729605),(1295,762606125262424593148619759641),(1296,1067452076055625780),(1297,1067469668241670228),(1298,134702322122872),(1299,108203214782563847118823494),(1300,14563606552),(1301,1148557009576755388),(1302,990909030104211609),(1303,12544182333623444611097),(1304,139649252040825),(1305,8449424035159406223507),(1306,1148557007965921461),(1307,139105000005852),(1308,19608465930100859682899665421626540052),(1309,36573474423088291454156820),(1310,1148557007965823149),(1311,9408893446913168605343),(1312,2941271),(1314,1148518521434792086),(1315,118759470596150),(1316,1148518522240098454),(1317,3416405),(1318,128105990357056),(1319,11363739315200122454036),(1320,968378385771675798),(1321,58035006949893827085934615),(1322,1040450275608510614),(1323,19275672131039408277628379748389519372),(1324,1818717),(1325,1098997070630109389),(1326,1148557009576886460),(1327,9150553435095270719608),(1328,140202162176135),(1329,689132662241525788),(1330,1053948428160475305),(1331,7822288786995836600404),(1332,990910679573176468),(1333,12953551017),(1334,9150274193224595308596),(1335,139103590645948),(1336,139104663273524),(1337,2150158270771006118241827568320546),(1338,1148549312323993772),(1339,118758598451350),(1340,9076766458802244755591),(1341,136903694672053),(1342,1098981675319402643),(1343,1098995419684708499),(1344,106115624304809),(1345,846776247359185044),(1346,9408979015856314253487),(1347,9003002018649833898131),(1348,1139548159443738805),(1349,1031423831812767891),(1350,1148522370866495638),(1351,8560185559446818193543),(1352,1148524018523095182),(1353,631425893227580086235621040293),(1354,1139548159443640477),(1355,139654620700759),(1356,76473561155696537263022254),(1357,11342651542),(1358,8633945524590393647252),(1359,3416373),(1360,139101979771037),(1361,84931429423264009921380372),(1362,2793781),(1363,2924885),(1364,19275915559573569796066474858350149652),(1365,8523292078996316143748),(1366,1139511323186667668),(1367,855784546259771542),(1368,1148546560659218604),(1369,140204444647656),(1371,3088725),(1372,106114684674215),(1374,7785350250756039655556),(1375,1148518522240155798),(1376,8458052033411365059301916618956820),(1377,140204444647640),(1379,1044941228167471268),(1380,127005405552775),(1381,139104999612573),(1382,1121499673590669476),(1383,130857454641349),(1384,128657357594821),(1385,1139548160517701811),(1386,1044930232648499336),(1387,8560158544446727987336),(1388,12953567401),(1389,127558718169257),(1390,139103791587497),(1391,36572293687334791498874900),(1392,968374537145335958),(1393,9371635123209427206198),(1394,106114214838408),(1395,139101174366365),(1396,972861642219094161),(1397,8560104498502420471974),(1398,972894631259308180),(1399,1044961022799683748),(1400,74357940935341591244529842),(1401,2150158270771006118228631549427716),(1402,231980319633815929410993675259600810727284159933366276),(1403,1139539361270243502),(1404,93091568025198314727579684),(1405,262473514794756239832709087236),(1406,1121496924677243028),(1407,93696104730989123407880230),(1408,1139539361270186141),(1409,5152341179579961632288473840009364),(1410,462824565253570890103677292448625000620114),(1411,3514711),(1412,2810167),(1413,1053942930132549804),(1414,76473634987712128990462130),(1415,128655813959837),(1416,74356907723996135383269511),(1417,103366625961301253502320695),(1418,106115624206397),(1419,15973810349),(1420,9298230998519359766732),(1421,140204578291884),(1422,8560329674634894049415),(1423,232759326963731764562383650841),(1424,9408893441963420016797),(1425,16711983320),(1426,810733700538114069),(1427,9076798003793396162710),(1428,9408893420521936748694),(1429,1098981675453816996),(1431,8634116660276118233255),(1432,11363577185613537116185),(1433,9003042532902391095453),(1434,1053948428361834670),(1435,1053946228801650845),(1436,7084401004151520624668),(1437,118760544739464),(1438,1098977826827509908),(1439,93090424309049696622772249),(1440,9335097462319832473764),(1441,2793753),(1442,9298023808193663434908),(1443,103064173001323283021479956),(1444,19275672138467955724196192034754838548),(1445,19275672138467955724088101795205906440),(1447,120960776331471),(1448,1040437078246555702),(1449,1148557009711120574),(1450,93694961046367352297668639),(1451,8560320698775009263749),(1452,103367511405016790554009622),(1453,693273020434118520414937350149),(1454,8449599696438547349637),(1455,75566940623001156706558099),(1456,63475173286816934754680979),(1457,64383048328718116948459667),(1458,128655813959861),(1459,102766848799224181530730578),(1460,940872213290279993158461399100),(1461,118758598451348),(1462,103368729025234195102449734),(1463,93998336303003415255498774),(1464,16712007833),(1465,93998262389909286474366996),(1466,2040040),(1467,1139544861512794299),(1468,8191196642473344655502),(1469,113260906135695),(1470,6715317451105014849557),(1471,9408979016955826020533),(1472,125358553636981),(1473,102763306749625409193877524),(1474,9408947485157740609695),(1475,16711868597),(1476,1108005919353659590),(1477,972895730301067411),(1478,12544308438262711230531),(1479,9076843046387410083975),(1480,1148555358362935479),(1481,9372062948129113825311),(1482,2393611563733162676467502080507924),(1483,1148555360443285663),(1484,56826376422338053885018252),(1485,9003038032051945513128),(1486,1107994922022486151),(1487,103366240927781),(1488,614092010897345138692159750264),(1489,108205022599515166275854434),(1490,972869339001831559),(1491,127558718431408),(1492,103065279950113134065795094),(1493,9002983985007522160773),(1494,140203437596853),(1495,1053948427959140509),(1496,7221164273386064983183097988948036),(1497,128655814000799),(1498,14497276111),(1499,70126147096801536703266948),(1500,8560140525649903517832),(1501,115457101777677043888537651),(1502,9372081014208897974367),(1503,130857454346385),(1504,1107986125593821207),(1505,8356662273150107508381742138949668),(1506,118757524684933),(1507,16711999704),(1508,1031423832416747653),(1509,1130537659506532500),(1510,6896645719727638112269359454502980),(1511,128655814000823),(1512,8191210153272226791559),(1513,3088727),(1515,75564874335441879278280861),(1516,1148524020133937318),(1517,103366240837765),(1518,113945538557683450266664980),(1520,139105000005820),(1521,118207768871048),(1522,1053962173398220968),(1523,628931877564583126819287711902),(1524,124807187701924),(1525,124806717800596),(1526,1148546560793436317),(1527,15973785776),(1528,1067447680156934276),(1529,1148555360443285615),(1530,1108016912255041711),(1531,1148557005482770607),(1532,1107986125795221654),(1533,76473819410093227761827990),(1534,108203214782563847118823462),(1535,1040435979809628310),(1536,106115154436246),(1537,9408893420522138075286),(1538,93091900089111838659616788),(1539,76473671881201373840580776),(1540,1148524020133961878),(1541,9408979016953141584053),(1543,819754096348635193),(1544,954848893111279751),(1545,9076843046385531347113),(1546,1148539963723669685),(1547,1139539361538744494),(1548,102763306749625409194074141),(1549,1148547662855143593),(1550,9076870068535266418886),(1551,73752444949314401467441285),(1552,869295344537821334),(1553,249),(1554,1148553159809417388),(1555,7626809987158954437275400899592257),(1556,1148518522441425049),(1557,12953493677),(1558,77078097852481245260644511),(1559,631423777607526369422141022365),(1561,9002835366219214913669),(1562,9334876759545986842757),(1563,139654889152577),(1564,12618117933655130808342),(1565,138553766912117),(1566,140202498261199),(1567,9408893446910551335048),(1568,287228385649131817761157406740),(1569,130872307921278477994967060),(1570,6752319063033396625460),(1571,9408879935012627415209),(1572,2454463744304274829260443430862868),(1573,1148544913941913769),(1574,1139539361538695313),(1575,106115154444463),(1576,1098981675319574661),(1577,9335106468967116873896),(1578,68916889132195395157598356),(1579,68916889132202542184505492),(1580,2150145892881844370974053398265860),(1581,1031443076219551892),(1582,16711868629),(1583,1148557009710989502),(1584,76473561128674939498832040),(1585,77078245219249011094184093),(1586,968373436358566035),(1587,93696104730989123407626259),(1588,130857722962095),(1589,869299739899117598),(1590,93696104825568014184669206),(1591,1139544860908814523),(1592,215427259092119380839597580313),(1593,13134604256868827963460),(1594,1785012994253444884350391602585608),(1595,1148524020469465247),(1596,869298094457880735),(1598,140204712566957),(1599,1098981675453816980),(1600,9408979023552425943199),(1601,1139542110049312935),(1602,869298094457880751),(1603,20106967047813607907177487843408920596),(1604,3791284592382776944835789979695616435442204676),(1605,886400735277397600364078424134),(1606,869298644079050780),(1607,1139516820879220884),(1608,20106967047813607907177487843408920584),(1609,140203303690416),(1610,1139516820879220900),(1611,1148524020469522608),(1612,107598678058756989990314020),(1613,76473192211793020410126481),(1614,8117382613242311696448),(1615,140203236507838),(1616,108203325463028289376133158),(1617,968378385771700374),(1618,76170185763930494244798588),(1619,972895731106373767),(1620,810740302977540228),(1621,9076653868811560337447),(1622,8634058129426028748932),(1623,9408947485158948700319),(1624,76471568700152851159310493),(1625,1139510222534189204),(1626,9076843046387410460847),(1627,77078356160948073013895349),(1628,626471413061316077540284399773),(1629,9408947491757964665004),(1630,9408947493957793226929),(1631,106115624304785),(1632,17114652848),(1633,5132058769976310142034902580248764),(1634,127008090284168),(1635,115461233888886349520945203),(1636,76473708657583836319948920),(1637,140203572134119),(1638,1031430430090764457),(1640,76473782561669114498556078),(1641,126034796735813694035361812),(1642,129659360333134167904780296),(1643,9408979016953410085045),(1644,1148544913472209071),(1645,4949472500775113761823840569344148),(1646,96216999379084),(1647,7859209291241918349444),(1648,113643491687322916607402040),(1649,1044953874564186245),(1650,609136625549358428175966994566),(1651,824251650810216583),(1652,73752444949314404689027219),(1653,108207678930658481849278502),(1654,999917878961954951),(1655,9408974513356400263375),(1656,96217938927756),(1657,1148555360443162783),(1658,73753109032085114106265757),(1659,102763306749625409193877529),(1660,1031443076219043987),(1661,767558490066943363399410769945),(1662,1148557009576632508),(1663,9076653868811560542377),(1665,1144052860663316671),(1667,14497210527),(1668,1035950524204638342),(1669,9187451443338951557268),(1670,118759403757701),(1671,136905573990611),(1672,7969808683744325976196),(1673,7932955736241568268438),(1674,972861642084851845),(1675,950343643813716100),(1676,972864940955205767),(1678,118757524668551),(1679,73753035317174659844440212),(1680,247610979993596671374374518788),(1681,1148555360443285599),(1682,9003056068993060610221),(1683,1376376),(1684,9003074085041173471396),(1685,824251101457080452),(1686,1818839),(1687,103366958029716727928627222),(1688,1035923583082487959),(1689,2576153250166027710283027342082068),(1690,77078097852481245864673452),(1691,85839452097665674579779604),(1692,1099004217925476562),(1693,17114800372),(1694,16712122597),(1695,21103888044648668034536139977004335124),(1696,21103888044648668034536139977004359700),(1697,56497139176990313409371671346706817106),(1698,16712122612),(1699,846786653429897554816791928857),(1700,9003056070092773687460),(1701,1031443076219084947),(1702,118757524684935),(1704,693273020434118519865450110998),(1705,118759537975431),(1706,9408663734191356371094),(1707,127006546403463),(1708,8744801651410700239046),(1709,693272719272588296477942743065),(1710,12617964806318655463449),(1711,103065206037019005284663316),(1712,140202632265903),(1713,9408839381174497566870),(1714,56830784658964547859598665067161501718),(1715,14899970201),(1716,7822234722908043788372),(1717,157906306158329487247986210661656198062100),(1718,122060556394709),(1719,14899970263),(1720,9003042535651572883625),(1721,626468995135880870838242975901),(1722,1044962118888398984),(1723,990910679572783237),(1724,1040435979809603750),(1725,73752924452054386326446228),(1726,8818588628805050089668),(1727,73752924452054386326274181),(1728,1026942224767164565),(1729,9076870068535266394319),(1730,1148545463832297679),(1731,1031427680908943508),(1732,140204511650014),(1733,9408911461862038323398),(1734,1148545463832068262),(1735,9334917296341484306460),(1737,113643491687322916674248729),(1738,56830784658964547859598668365763633174),(1739,1802335),(1740,1802393),(1741,17114456254),(1742,1022566885453503855081363529753),(1743,8560104494653659848837),(1744,36573400636111996414517279),(1745,17114530007),(1746,76473782561669116780339374),(1747,792726454291046533),(1748,117108257226888),(1749,117109331009684),(1750,9002826357370961207429),(1751,1139540462862344349),(1752,124809067012301),(1753,10268885140),(1754,972870438513459348),(1755,762606126184779812882075762717),(1758,14765695129),(1759,609136323244116548223835111558),(1760,6973648475517619568776),(1761,136905708437673),(1762,140203706007711),(1764,9076667379610442653865),(1766,959366238378991749),(1767,136347965693987),(1770,9334876759545986883717),(1774,869295345141883030),(1776,9039706321523815121043)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722678,get4 s2722678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243c0fec6eb1b85 0x15d439e42019226 0x116629b861c8407 0x80427388b1026e) (w 0x7fc49381370d76 0x806295846e826f 0xc7a237c3df03c9 0x4de0ff8927026e)) (q (w 0x1b5c492860b0be1 0x1b7c49086db1252 0x135a09bc1370da2 0x16542d741ff954a) (w 0x139e034817c863f 0x13ea1aec92306b9 0x190c33545f18c8a 0x22c628f85b48c17))) (q (q (w 0x2472478c137123a 0xd7428f8137176a 0x247447885710aca 0x1914335435d826e) (w 0x243e2b68d6c91e3 0x373a1aec35d124d 0x24a21aec35d0fe6 0x4dc48e835d0fae)) (q (w 0x9e01388ba826f 0x36021aec4130b75 0x35740134413891e 0x51e28f81468b77) (w 0x35a23f9ca2f004d 0x14bc6a548bb81f6 0x244e2938db09223 0x98248dc5271179)))) (q (q (q (w 0x180465042618c02 0xf6300803c923b 0x338213bc6ed04ed 0x1b2c59949218dae) (w 0x24963648d389247 0x2532493c6c316ed 0x1bdc53c49298a6a 0x28be3078d74929b)) (q (w 0x304a521c6cb1ae1 0x33c3bc4a798c1e 0x1de6371898c819f 0x277a3ccc1ed0f31) (w 0x1804439498d8e2e 0x277e1a08cfa90e7 0x2d3a55ac6e31a8d 0xcf46ad4abb8a3e))) (q (q (w 0x11f623e8cee958b 0x32da560c6b91581 0x1ac44264b2d8de2 0x2cce3668cf4909b) (w 0x31225a6c687180d 0x1b1c6304b4f8dae 0x19fe36f867e96ef 0x3342094c6e30251)) (q (w 0x1bc469a4bd58d8e 0x301e3718d6497bf 0x17f2606c60f1ae5 0x28ca2fcc5f90d26) (w 0x156c42645fd85d6 0x28ce2888b4e909b 0x229a240c6eb0901 0x22625a7c94100e6))))) (q (q (q (q (w 0x268a02ec1d300ba 0x3252609c94100c6 0x3c3d84c318422 0x364c1a58a048f63) (w 0x82c17e4a058d5a 0x318609b8d209893 0x135c552caa505ed 0x1ce439d855506de)) (q (w 0x32862ba88da98f7 0x32de38c85691529 0x301a667c5bf0d49 0x3202603c7dd13fa) (w 0x28344f94c818de2 0x3dc43e4a0d82c6 0x1b5c36f89d699a3 0xd1408f816499c3))) (q (q (w 0x20564e6881499df 0x33d638b86f10d49 0x33ee32283a509f5 0x34062b285711029) (w 0x195c1468da51849 0x190c40a858f1116 0x1e0c6808a2b0e72 0x96a4e6c717139a)) (q (w 0x2bca680c05f0472 0x34bc27981150876 0x20f42c54af3826e 0x40c66f4d058f86) (w 0x11c42ab84d299bf 0x346e09b877d18c2 0x348609182e30645 0x5da68ac0f71a29)))) (q (q (q (w 0x248269ac13101ce 0x279a5e9cc3917a6 0x1d944864d398eca 0x1b5c36c89669a8f) (w 0x25bc37189c49a97 0x15cc2d84d4b9a96 0x1b1628c86c49a9f 0x2e5a6adc5990b61)) (q (w 0x8ec5ec4d5d87ae 0x10c02385049acb 0x1bcc2238b888a0b 0xf04093831c9713) (w 0x19e21780669ad3 0x35b608c858309ed 0x1df46b8c80d087d 0x59c0b1803b01ba))) (q (q (w 0x1362088c1370222 0x1f0c3b980dd0842 0x44c020843f100e 0x2ad408881cb063a) (w 0x1f943d18a4b13fa 0x21dc437886d0b06 0x1aac25b892117a6 0x44609b83450232)) (q (w 0x108629a8a770115 0x4dc2c0858514e5 0x1cfe16e873e94ef 0x35ce08c81f102cd) (w 0x1dba03dc13700f5 0x4dc001476f826e 0x1dce09b87728007 0x1df262cc13718b1)))))) (q (q (q (q (q (w 0x4dc3ba477d826e 0x1dee09b877a8eeb 0x1f1a3e2c1370f89 0x4dc3e047c7826e) (w 0x99e09b82668f83 0x29ca644c1371911 0x4dc3f74a73826e 0x46e09b811a8fdf)) (q (w 0x227a57ac13715e9 0x4dc069489f826e 0x4de0fe88b681a7 0x35d63bd87bf0461) (w 0x36064b4860112d5 0x1992069c0d308e1 0x8cc19a4d918cbe 0x1d0465c86910d3a))) (q (q (w 0xcd4119826e8e83 0x32e6348869d0e36 0x1e2602a876f0f11 0x36c6371811f1419) (w 0x190c3304db981b2 0x370e3be84709b77 0x22ca6e3c38d0811 0xe6c4648cd71502)) (q (w 0xc8c34085e89193 0x21dc43687e510a6 0x372e2cc80e299af 0xf5c45b8a13115d) (w 0x141a6e7c3b107a2 0x374626486f70286 0x23346e9c63d0cd5 0x1b642984dd78eca)))) (q (q (q (w 0x97401282568a63 0x2b4e34e8ad29bb3 0x376e0f781f511a1 0x71a6efc0d711c1) (w 0x27ca6f1c28f051a 0xa0c2024de58a26 0x1dcc0954de7851a 0x7c408c8a0c8257)) (q (w 0x9a413683aa9bd3 0x2ca41198b0a8757 0x3dc5e44b0b865e 0x1ae41bb8db69bd7) (w 0x147637a851c9b6f 0x10bc272802308b9 0xcf408f83209bdb 0x19826f7c2db0dc6))) (q (q (w 0x17da316c62d0c5e 0x1ff421f462f8c0a 0x2dc0be4df19026 0x37c0b24df382f6) (w 0x37de3d181649beb 0xcca30cc61916e9 0xc725bac3311a62 0x3e46d44d318ea2)) (q (w 0x37e63d08d509b53 0x1bb43ad4dfb8fb2 0x37fe08f8c069bfb 0x2ad26b8c77d1ae1) (w 0x5ca700c3230d06 0x12c5d240f181e2 0x47c6368ab48097 0x21b44fe88770fca))))) (q (q (q (q (w 0x1b1626086c4974b 0x14d4636c13502f5 0xb9c1984e0380ea 0x9cc13d85ca9c0b) (w 0x381e347833084f7 0x18b63168621127d 0x24fe34386970619 0x38262e5820504ad)) (q (w 0x972705c0cb0235 0x8342e44e0d80a2 0x47c117420d8b9e 0x16e436a803d09e2) (w 0xbbc09f8b6289e3 0x3340b24b63898a 0x16142384e0f822a 0x45408e877c9c23))) (q (q (w 0xec01c8e009c27 0x1043be4e01823e 0x61e1ab81869c2b 0xd5e1de83b50f89) (w 0x71a1dac3cf080d 0x15d46d743bd810a 0x3fe07f8b5c9b5f 0x3c25aec0751675)) (q (w 0xa742f440f180d2 0xbbc5b04e178532 0x1c841ec836c96c3 0x2cdc137800f031a) (w 0x24404980951022 0x3202390c62d05ce 0x4646434e198b3a 0x13e270dc6d703e2)))) (q (q (q (w 0x3876709877d087a 0x11c4212853d0971 0xaa41234e1f900a 0x35541f181e50092) (w 0x38861d382028553 0x239c4ec838513b5 0x107c24584d29c47 0x9943ca87868917)) (q (w 0x1bc44e642658c56 0x25a44e889d30d8e 0x2bcc21d8c8a8f2b 0xaa62ce82a8939b) (w 0x16c4550859b17c9 0x2f9631683a7196e 0x204a645c1fb00a9 0xc3ba8265139a))) (q (q (w 0xe42989fd096e 0x9963e488390ac1 0x384c2a0883b0ac1 0x21b44fe84f909e6) (w 0x135c26c8487081a 0x1f264378a4b096e 0x193c4e6c6ed1115 0x1584236843e9c4b)) (q (w 0x384c0fb880d1076 0x1440b28169023a 0xa406c43908be 0x15646438115023a) (w 0x103443686d703ee 0x1aac26b84d9090e 0x21bc52584b70a22 0x2f940b54e279242))))))) (q (q (q (q (q (q (w 0x386c47984d70aaa 0x108c2dc8e2711aa 0x21bc52584b709b2 0x22c35585111242) (w 0x16144a24e2785ea 0x15fc2a08471165a 0x203427c84f31c26 0x121c206841d1286)) (q (w 0x24f425b84d709b2 0x1dac316893b0c1a 0x27f443b87a30dae 0x24844378a4b10da) (w 0x389c355808b0a22 0x292c25b84d90846 0x1444045892110de 0xc02713c92d0d56))) (q (q (w 0xe9c2ba8e299456 0x36446a816b0d8e 0x1dc2713ce271c57 0x121c21181fb1c02) (w 0x13645048cef0a82 0x12842dd86ab09ae 0x379428884b7156a 0x2bd22ddc6d7023e)) (q (w 0x38ac2dd4771876e 0x292c43689fd127a 0x21dc3f287a310de 0x16ee0458e271242) (w 0x16c4550859b1305 0x363e1cd8d8e9c4f 0x23bc46c8c0911b5 0xcdc37a89da9c57)))) (q (q (q (w 0x16742d84e2d9812 0x325401681069c5f 0x12843cb4e31991e 0x15042b087c9106e) (w 0x12dc26b84d9090e 0x25ca3e4c86f1496 0x43c71688f71c5e 0x16142c384f918d6)) (q (w 0x21b44fe86d70942 0x144435584d70aaa 0x38b64378a4b096e 0x155c719ca891285) (w 0x13642aa84230006 0x24c417a84b709ae 0x16e4348811d022a 0xf3c19b86f51276))) (q (q (w 0x24b4087811911e6 0x3644f78c7e9c6b 0x16e42458e35018e 0xcdc34386f51276) (w 0x43c08c88f3079e 0x12dc36b86ab17a6 0x292c2dd892f0a22 0x2484436886f13f2)) (q (w 0x2f424f7c92d0116 0x7bc47983cf1a56 0x1284238878f00aa 0x45470784f9190e) (w 0x3f40e980350006 0xbd436b839918ae 0x27f443b87a30b82 0x16ec497892d10da))))) (q (q (q (q (w 0x121c2aa85410afe 0x12dc26c842309ae 0x1444490886f1496 0x24c44f7893d0d56) (w 0x2dda001c5b90116 0x234c27c4b778736 0x74c71a87c3006a 0xe640018c571c5a)) (q (w 0x2ddc4a1887111aa 0x13642a08555090e 0x12dc36b86ab09ae 0x24f449885c10a22) (w 0x21b44fe886f1496 0x16ec497808b1242 0x2a740de400393de 0x17041cc830b0ec2))) (q (q (w 0x31c06c88d50c5a 0xe2dd892f0006 0x7d40f781870169 0x1df402a811305c6) (w 0x380423887a90f1e 0x33bc2a084870846 0x1aac26b84d91412 0x144425b8ab50942)) (q (w 0x2d636b811f1bca 0x9c458d8bd704dd 0x19345fe822b0f8a 0xf5c202875f054a) (w 0x1e1c4a282d905c2 0x35b42a1858111e6 0x10f424584710ef6 0x24f449885b91c3a)))) (q (q (q (w 0x12dc55a84a110a6 0x27f408f8de50afe 0x15d42d841878c5a 0x32ba3d4c57f0917) (w 0x23cc3b289450dda 0x12dc55a84a10222 0x24ec3d489430afe 0x27e406e80cd030e)) (q (w 0x36446a86ab0a22 0x1e8c4378a4b016a 0x24f443a88770fca 0x27f408f8de51262) (w 0x1b5c045892110da 0x2d406c88d50732 0x1e8c52589fd0006 0x21bc43688750fca))) (q (q (w 0x22c497892110ee 0xe2dd8931127a 0x27420c3c61508bd 0x25ca2ddc8e50916) (w 0x100a3d4c971146a 0x234e1cc87c387a2 0x27be472896913a6 0x28d646c8c1511dd)) (q (w 0x2440f081b5014d 0x17644c81d300ba 0x20c137872108dd 0x7040e3821f031e) (w 0x35fc40841b58626 0x9040c681d3166e 0x167415481e30486 0x1da44a283e31aaa)))))) (q (q (q (q (q (w 0xc49c86cb11aa 0x1aac2888e1b11e6 0x47c49682e7021e 0xaa6316808b17a6) (w 0xaa2237c01b18c1 0x474237816903ee 0x24c40018bd3022a 0x136424388770f46)) (q (w 0x12dc28886ab09ae 0x22c490886f1496 0x24c40018c608553 0x12dc26b84d9090e) (w 0x1444490886f1496 0x47408a86ab0116 0xb9c36581b4953b 0xf7c3d541b58c5a))) (q (q (w 0x226402e81b5166e 0x4c00d816903f6 0x43c08f892d153a 0x21dc3d180031272) (w 0x12dc26b855509b2 0x15fc490886f1496 0x144470d88f30552 0x17631686ab0116)) (q (w 0x594250801b15f5 0x38444a24a9d89f2 0x250c00d8e191c26 0x23540fb8b8302d2) (w 0x2a7408f892d00ba 0x386c47982a90a82 0x24f449880030dae 0x21b44fe88770f46)))) (q (q (q (w 0x1aac26b84d9090e 0x21bc52584b70a22 0x77a02ec08b1242 0xa84024826f031e) (w 0x31e4197892303a6 0x24b44798c7f079e 0x1b2c087811f0232 0x2a72024c62d0732)) (q (w 0x13642438de50a82 0x38ca0e9c4b709ae 0x235419b8b830d22 0x24b44798049079e) (w 0x74c087811f0232 0x135c2aa805d125e 0x144425b86d70d56 0xc49c893d1262))) (q (q (w 0x21bc52588770f46 0x22c490886d13fa 0x251470c816a80bb 0x2120efc92d0ed2) (w 0x71c110821f036a 0x250c2ba83a70626 0x11a4241858b0eca 0x23cc17386cb08ce)) (q (w 0x1dac2b041b58afe 0x24bc0ef88f28553 0x24e408f81190092 0x17406c88d50006) (w 0xd4412087ac8093 0xb942fd85d50bb6 0x1e1c37a85bd0c0e 0x10f42a1835d1276))))) (q (q (q (q (w 0x318470f8afb0ffe 0x24f449884b7084a 0x107425084391272 0x1b5c355862d125a) (w 0x1bb46df41df8a22 0x160449d89450b7a 0x318457d8035087a 0x10e449c893d1262)) (q (w 0x77c18b82e58942 0x292c49c86cb05ea 0x884659894283bf 0x6d42c58d2b0eca) (w 0x20420dac46911e6 0x884137872116f2 0x176c44c82410512 0x181c0fd85fb0baa))) (q (q (w 0x24ec0b386f50b7a 0x1dcc70e80350076 0x24c40da883d108a 0x10e42bf86cb0116) (w 0x24bc36b84f90942 0x18b424188f3083a 0x20f43b4858a836b 0x2512390c4a10ee6)) (q (w 0x181c67283bb0dda 0x10449d831d0b7a 0x24b43908035087a 0x24c40ef8469036a) (w 0x10e46f289390116 0x1b5c4fe851109f2 0x61a0dac92f096e 0x6d46b981df80a2)))) (q (q (q (w 0x21bc0018939083a 0x31c43b87a30fca 0x36446a80cd01ba 0x12427c843900ba) (w 0x248443689fd0a22 0x24bc25b86d70116 0x1e5c41b82a8836b 0x13e4250893d1262)) (q (w 0x14f449786d713fa 0x250c1d38e288553 0x134c2aa82a90ab6 0x24e436586ab036a) (w 0x23544378a4b0006 0x1246f2805d01b2 0x248443689fd0a22 0x24bc25b86d70116))) (q (q (w 0x33406e82e4836b 0x379425b851109f2 0x248443689fd0092 0xe6463f86d70116) (w 0xc49c86cb018e 0x17406c88d5036a 0x63411088108553 0x44416c88f30626)) (q (w 0x1df470e80350252 0x155429e80c108e2 0x24c435582a909a6 0x3744378a4b127a) (w 0x144427c84a1019a 0x27f40248de5096e 0x1b5c045892110da 0x23541cc8c7f125a)))))))) (q (q (q (q (q (q (q (w 0x1b2c02e80c701b2 0xaa60da80031272 0x1d944a1857517c9 0x24c43b9883d0b16) (w 0x2512172c8f30942 0x1bb4565853d90f2 0x16f43038ce50d22 0x10e401a843d1276)) (q (w 0x9c41e58cbe8f2f 0x7bc0e5889915ea 0x22c49e89310dae 0x9c63168589128a) (w 0xb9413881df02cd 0x24c420e87971ae2 0x37443b87a30fca 0x13e42508439019a))) (q (q (w 0x1246f284b70a22 0x22c490886d13fa 0xe6463f892d0dae 0xc49c86cb018e) (w 0x17406c88d5036a 0x134a001c2a908d2 0x12dc355800314b2 0x15fc4378a4b0a22)) (q (w 0x21b44fe80491bca 0xe36b808b1242 0x12647a8a4912b9 0x23d44ad8e1912b9) (w 0x99c3f5405d928e 0x6ac17b41b58712 0x47408a8c6083bf 0x81c17b4267881e)))) (q (q (q (w 0xde4502427186ea 0x3864524894305b2 0x24ac06f892f0602 0x24b408786d70a22) (w 0x2f4c08c88f3023e 0x1e7a154c0030116 0x1e1c20282d91962 0x23544a185b90742)) (q (w 0x14fc2ac85571ae2 0x13cc26b893108da 0x45443689fd0dae 0x24b415483cf023a) (w 0x2f4c08c88f3023e 0x24ac06f84d90846 0x24844378a4b096e 0x1aac28880030116))) (q (q (w 0x183464d42e58c5a 0x81c3e28291182e 0x6ac44c82f70e7e 0x37c49e86ab03ea) (w 0x183422f43898c5a 0xe240b480510f2f 0x24ec3b289430ac2 0x1e143d182e515e6)) (q (w 0x121c20e893d10ee 0x1b5c279843909ae 0x464479886d13fa 0x47408a877b0552) (w 0x13642118e131076 0x292c25b892b01be 0x1aac288892110de 0x24c4001808b17a6))))) (q (q (q (q (w 0xb94717894485cb 0x24ac06f84d70aaa 0x292c25b85110d56 0x464479892110de) (w 0xb96001808b17a6 0xce2133c48704cd 0x10143488a990eee 0xe2631686c30e7a)) (q (w 0xdbc1c487331285 0x7c59f82f705b2 0xf3c172893904ce 0x46449688f30552) (w 0x2f4c279810f023e 0x27f443b87850dae 0x135c26c855510da 0x1444355892b01be))) (q (q (w 0x24844378a4b096e 0x322a133c0030116 0x67c3e442a98076 0x10fc0fa82df0b72) (w 0x321c01d80550efa 0x384c3fe84f902ca 0x161423888130f1e 0x27f443b87a30dae)) (q (w 0x150426b848710da 0x12dc06f84d90846 0x1444490886f1496 0x365c133419f8d56) (w 0x24ac06f84d70aaa 0x292c25b85110d56 0xc045892110de 0x22b41c288cc8007)))) (q (q (q (w 0x22ba133c8b5119e 0x48416fc8b71c32 0x28f460142e58246 0x18b44c3895f1312) (w 0x1506306845a8713 0x19aa14ec29d17f9 0x38a3d6c63d0c2a 0x3cc55647c98b1e)) (q (w 0x1ff629a8ae88fd7 0x20de47787eb12e5 0x239241dc3550f0d 0x248e38b8461152a) (w 0x22d446688c9119d 0x2a563168bfa9193 0xccc1e383cd04dd 0x2b2c46c4a9d8c5a))) (q (q (w 0xb9c55f4ae98e2e 0x1dac61b897116ef 0x25c45bb89ec97a3 0x18ac314878697af) (w 0x1da43b2898697cb 0x193c2de8d8a97f7 0x20042124c578c0a 0x158624385611072)) (q (w 0x2bec3ff843b06b9 0x15843968787084a 0x18b4072435d890e 0x1ffe3168ab081cb) (w 0x20062ad85571025 0x27944748bed1301 0x239241cc62d12da 0x18542ec4ab18aea)))))) (q (q (q (q (q (w 0x14d42a04afb8c7a 0x3182645c8b912fe 0x32be26b84d9090e 0xd5629f83550e29) (w 0x255a29fc6c31455 0x11844be4715993a 0x38ac46b4c9d930e 0x257464789729963)) (q (w 0x23bc5878972991f 0x323c4f64ce58c5a 0x222c1ad8a74991f 0x17541428693184a) (w 0x18f4361861515f6 0x29d6316871717c2 0x262257dc5350b65 0x122c4564ce599ca))) (q (q (w 0xa60148ca89a57 0x32a637883d118bd 0x26044f084ad12d9 0x23e26aac62d13ca) (w 0x20e26bfc95f1902 0x2bec45c48398eca 0x16f4327862e9b7f 0xf443ae462f8dda)) (q (w 0x2cb44f24e0f8de2 0x38a609c881a9c3f 0x2f2459e8c03025e 0x25c44f686cb05ce) (w 0x18b44ad88cd13a2 0x18b470f896c9c57 0x38b625486609c3f 0x25744a38ca91291)))) (q (q (q (w 0x38d634c85d49c67 0x222a3a7c74f0f0d 0x175271bc6ed0cba 0x48c6334e398c0a) (w 0x1d3e171874f18cf 0xf2a71cc5bd1c71 0x18b413743cb8c5a 0x21ee316887a84df)) (q (w 0xf22568c62d15a1 0x18b454943c98c5a 0x2c063168b009527 0x2cd259bc62d166d) (w 0x18b41c64b358c5a 0x2dfe3168b7e871b 0x2eba58cc62d1631 0x18b45d94baf8c5a))) (q (q (w 0x28fe3168a3e9767 0x2f3a5b2c62d16c9 0x18b40a94bcf8c5a 0x305e3168c1682a7) (w 0x30b257bc62d15ed 0x18b45814c2d8c5a 0x302e3168c0a9607 0x2ca2601c62d1805)) (q (w 0x18b461f4b298c5a 0x263168008987f 0x2a62629c62d18a5 0x18b415f4a998c5a) (w 0x36316800c857f 0x269a007c62d001d 0x18b464d49a78c5a 0x2cb63168b2c9937))))) (q (q (q (q (w 0x330a0d1c62d0345 0x18b465e4cc38c5a 0x2f563168bd4997b 0x30ba65dc62d1975) (w 0x18b45994c2f8c5a 0x1e7e316879e9667 0x21aa5d6c62d1759 0x18b42ee486b8c5a)) (q (w 0x12b631684ac8bbb 0x32b2587c62d161d 0x18b45ef4cad8c5a 0x2c863168b2097bf) (w 0x2fb2626c62d1899 0x18b46d24bed8c5a 0x29963168a649b4b 0x1ec2606c62d1819))) (q (q (w 0x18b46e347b18c5a 0x1d0631687409b8f 0x2c2a597c62d165d 0x18b465c4b0b8c5a) (w 0x32e617087868c5b 0x32e241dc2e11075 0x60c5ba4cb98e26 0x38ee17386f107a2)) (q (w 0xcba71ec00910c5 0x30a44774e3f828a 0xe1a720c8d911a2 0xe64201427b84f6) (w 0x22bc51f88c4870f 0x38cc4ad4a3f919e 0xb7e16f88ce9c67 0x390e004800f1085)))) (q (q (q (w 0x206a722c64f12a9 0x344234e47801e 0x3894423c009001e 0x22ca712c5650ae2) (w 0x387423840038006 0x134c5c680cd083e 0x1aac25b84d509ae 0x25fa724c5110dae)) (q (w 0x2cd260ac96b182a 0x2cd42014e4b8cae 0xb9c37881831c9b 0x233c45788b707ae) (w 0x56449041839172 0x214c583886d09f2 0x12842528a2710b6 0x134c5c6841f1a0a))) (q (q (w 0x1b5c35584b709ae 0x18dc3b641598a22 0x103c682841f0b92 0x1ef444884f109f2) (w 0x12dc2c5883f1016 0x16e428886d70d56 0x12842528a2689e3 0x27f4429884f09e2)) (q (w 0x1b5c0ac881f104a 0xe1e1eb838682b3 0x35e2278cc6b193d 0x257c5a882e707c6) (w 0x13c660a84f111f2 0xed20acc57f02b2 0xe1c46c863785a6 0x202e1cc8a6a8f7b))))))) (q (q (q (q (q (q (w 0x2f7a3dec7bd11a2 0xb9c3788c2f1506 0x1ef447c895f11b6 0x2b623dec0c701b2) (w 0x8a4675489198d6 0x1bc41f183310ebe 0xb6444888f912be 0x135c40f88530f0e)) (q (w 0x1b5c35584b70f7a 0x150c27885b90a22 0x26220acc57f02b2 0x60c0ac897316ca) (w 0xe2c53241598006 0xf5c0c1c4070806 0x13c645c88cf115e 0xe1e485838711d9))) (q (q (w 0x2bd43e283190539 0x1fa413d87350c72 0x1a143b7877b05c2 0xc5c04b85b9087a) (w 0x9ee50189f9023e 0x10418e83b10305 0x1b5c1c3827b1ae2 0x47c18b809705ea)) (q (w 0x135442988770fca 0x36443689fd156a 0x21bc52584d7019a 0x1aac25b83451242) (w 0x353c4c141838a22 0x60c46d862108fa 0x292c26b80d90b82 0x1aac1a2892110de)))) (q (q (q (w 0x2eca0c1c4b70a22 0x24344c488ef0732 0x341429d85430306 0x2ad406c841f0942) (w 0x292c4fe84d709a6 0xd14490886f10da 0x56418b809709e2 0x15fc28886ab096e)) (q (w 0x1a2459541598006 0x2f7c7078211072e 0x2eb445c418385ce 0x2b5c248864a853b) (w 0xb4c310866b08be 0x1444fe84f90872 0x7a426b8b4b103e 0x12dc4058a3501b2))) (q (q (w 0x46428886d70d56 0xc66001829d0b82 0x292c4fe8e490221 0xd14490886f10da) (w 0x44628886d71b42 0x31c06c8b390615 0x95c3268ba2870f 0x1b5c2dc86210cd2)) (q (w 0x1aac26b881f10a6 0x3632278c4b70a22 0x1fa611d87bd8c1e 0x13e421c84f1182a) (w 0xe1c26b881f13fa 0x2f7c13482110592 0x144436b86ab096e 0xc64278c95f05ce))))) (q (q (q (q (w 0x15fc14e81190222 0x5642c185870006 0x4445b28972853b 0x160c14e88cf1312) (w 0x23d20acc1590b0e 0xa14ecb251642 0x159c07143199122 0x22462d88d4f0caa)) (q (w 0x21bc5258c19115a 0x22d41eb85310ebe 0x1aac25b88cd115e 0x391251ac57f0a22) (w 0xf5c2a1875f04f6 0x12844ad88f51a0a 0x37c06c80cd083e 0x135426b84d3156a))) (q (q (w 0x1f9452589fd10a6 0x248443b886f10da 0xc5c04b8a35068a 0x1b5c35584b70632) (w 0x9ee0ac857f0a22 0xc6606f8bdd1b25 0x150e35589491172 0x1aac4ae8319119d)) (q (w 0x21545258c18946b 0x8a46e38bfd115a 0x2f645fa8a65118a 0x1a7438f864d1aca) (w 0x1bc41e88e0f0ebe 0x34c26b4ad7916e 0x4a44378a4b109a 0x2b5c16d833f0a62)))) (q (q (q (w 0x1aac01388cd116a 0x1b5c28885430006 0xae41c640d3896e 0xf442038403109b) (w 0x2b5e06f8b25128e 0x2f644aa822917f9 0x1d7c34e864f0c9a 0x364c4a383d11c1e)) (q (w 0x207c525885310de 0x34c0888ad709ae 0x28d413d85870b06 0x12dc00181590a86) (w 0x15fc28886d70d56 0xb6c19f812881a7 0x56606384b48253 0x36fa13dc4dd11e9))) (q (q (w 0x2bea26ec1570afe 0x34e0698b218afe 0x2e8e1698c2b02a5 0xf2a5eece4b0801) (w 0x30562038409072e 0xb1459a83cb0805 0xf2a60acc150572 0xb4c2038409073a)) (q (w 0x30be1e88406873b 0x95264fc4b51289 0x101c59a8303054e 0x207402f82d314d6) (w 0x251464f80e701ee 0x1d43108464993f 0x359629a841d19d7 0x10e45b64d8d89a6)))))) (q (q (q (q (q (w 0x14d403a8b3b02f2 0x119420985ac96db 0x1a5c65d4da18c42 0x1b2c6c38311072e) (w 0x39264618e458432 0x392406c8e4511c9 0xc063857f1016 0x361c1cc88ee9c8b)) (q (w 0x31c46789d301b2 0xc0698e451c93 0x392e32b8bee9c8b 0x2cac727c2331669) (w 0x185c532897304ae 0xd1466682190d96 0x248460a88cf13a6 0x391426b8a4b10de))) (q (q (w 0x34c28886ab096e 0x19041e54e458006 0x185c3af86631ca3 0x384456889105a6) (w 0xc2bf88c3116a 0x12dc36b8511146a 0x38f2448c0d31c8a 0x132c729c00f001a)) (q (w 0x185c2d88d4f0ace 0xf2a72ac57f05a6 0x395e2018409058a 0x2c9406f8e5512a5) (w 0x28d400180d31122 0x12dc36b85111c8a 0x395632085d69123 0x32ec3448699050a)))) (q (q (q (w 0x1bc41e88e0f0802 0x22dc72cc2d30c2e 0x1aac46188b50c46 0x395272dc0030dae) (w 0x251a72ac617042a 0x364c1a289531cb2 0x292c43789211cb6 0x391451a889109ae)) (q (w 0x1b5c35584b70006 0x2c84069857f0a22 0x85432085d89123 0xdbc39a4e458c2e) (w 0x1a8431a86750626 0x185c2ed85d90d26 0x134c20e86cb0432 0x21bc3f28a4b1406))) (q (q (w 0x47c1a2892110ee 0x1aac063899d12be 0x22e44c489870afe 0x1b5c2888543125e) (w 0x34c448897d096e 0xb9c56d8bde8ceb 0x248430b834512be 0x19d426b8a4b10de)) (q (w 0x1aac25b88b90a86 0x24bc2bf85110dae 0x22444c480d312fa 0x1b5c25b8b6c81a7) (w 0x1ffc61246758a22 0x34a72dc6f11cb3 0x22da069c89109ba 0x188e6c984dd8c46))))) (q (q (q (q (w 0x1c5c7078ae915ad 0xc5414e489181b2 0x160c088429d818e 0x2b5e2458b248223) (w 0x224414e85870221 0xc392857f1192 0x37c0708d2a8223 0x395a088c57f0222)) (q (w 0xd14719829d8736 0x248400187251192 0x1aac26b8a4b10de 0x21bc31184b70a22) (w 0x383c08884d71496 0x1b5c35584b70e2e 0x446069857f0a22 0xf24311ca6507fd))) (q (q (w 0x36424588ee9123 0x31ac2014e5d919e 0x1dd4447876c9cbf 0x14c2458e310162) (w 0x7bc5a584f90076 0x31344558e5f0232 0x21bc490834512e6 0x135c40f8a4b13fa)) (q (w 0x26a451a839b1cba 0x12dc2678111119e 0x15fc28886d70d56 0x2322058c0d30e4a) (w 0x4463928d2b01c2 0x2b5c1cd8d870b75 0x1c94063811101b2 0x1aac26e88c88223)))) (q (q (q (w 0x24fc62f44dd8dae 0xe6c39382190796 0x364c1a28e3312d2 0x292c437892109ba) (w 0x1c5c707811109ae 0x144436b86ab096e 0xc06987250afe 0x21bc49041118162)) (q (w 0x135c4b98a4b068a 0x28d410c8e49192a 0x2c408888cf13a6 0x1b5c35584b70006) (w 0x2992058c0d30a22 0xc2c1878a9305d2 0x2992088c6c70736 0x3c40844dd871e))) (q (q (w 0x299420345bb8012 0x395c1cf838f0796 0x15fc57d80b08e4f 0x100c1e38a648163) (w 0x299462748c98812 0x2324549c38f182e 0x32561088bde989f 0x257c1738c0b1656)) (q (w 0x292c4378921068a 0x2b2c46d80d909ae 0x12dc45c85430d8e 0x15fc28886d70d56) (w 0x2c44c48717125e 0x33cc61640b181a6 0x33ce1f28d6081a7 0x34c34b830f15ee))))))))) (q (q (q (q (q (q (q (q (w 0x34ae363871718fa 0x35863638c0b18fd 0x38ce34b82e907cd 0x38cc10888611859) (w 0x1b1c187830b0d2e 0x2c8405848619ac2 0x251c06f88b68163 0x395e01d84f89c93)) (q (w 0x84456a4e5d8efa 0x35ca730c62117be 0xd3406681191cba 0x397628886d7096e) (w 0x13e23b8c7710f81 0x49c5aa8c671c2a 0x319e68284710772 0x117a68fc61b1a3d))) (q (q (w 0x18246a44e1580e6 0x240068e469a93 0x206c036845e9c8f 0x7740ed877f0c42) (w 0x12c43af8a0b0132 0x242c6a78e470caa 0x1284633853b0b06 0x36455a88ed0872)) (q (w 0x144436b84b7119a 0x26606383430afe 0x1a646b980d31215 0x61c2ed80510d26) (w 0x86436586171c8a 0x2ad420f843913a2 0x7433a88cd0132 0x135c26980c7083a)))) (q (q (q (w 0x1f943d18a4b13fa 0x248443b886f10da 0x30dc4a189710686 0x144435584b70ed6) (w 0x26604b80b10afe 0x23320c3c5351b69 0x1dac4ad80df15f6 0x309c4378a4b09ae)) (q (w 0x1b5c35584b70132 0x266058857f0a22 0x76e6828e5d08e1 0x27c20eec76b0161) (w 0x4fc119881b166e 0xf8c5248331028a 0x76a33ac2e70de2 0x19d448585870b06))) (q (q (w 0x135406c841f11da 0x292c4fe84d709a6 0x21dc437886d0f46 0x1aac25b834d1242) (w 0x26944a180b10a22 0x76e04c81dd13da 0xcc185828b17bd 0x5e4097881b042e)) (q (w 0x14d417386f11622 0x14d403a8da100ea 0x2762019c943083a 0x2f4428e822904c2) (w 0xc5c36b84f9021e 0x14d45ae426185ce 0x98433ac4390517 0x134c40f89fd10a6))))) (q (q (q (q (w 0x17040ed88cd0066 0x15fc28886ab096e 0x7744f689430162 0x340440d40338132) (w 0xd3446685fd1bd6 0x292c43786171242 0x8644ce80c709ae 0x12dc173803313a2)) (q (w 0x26405885110d56 0x2332019c1dd1286 0x135c06380df096a 0x309c4ad886f1496) (w 0x12dc0ee89430066 0x2c428886d70d56 0x26632b8af68067 0x12942c38a27147d))) (q (q (w 0x22ba0edc57f0942 0x76c63385831a56 0x31c00e841f18fa 0x27f442984d709a6) (w 0x21bc43687e51496 0x233c1a1892110ee 0x1b5c35584b7116e 0xcc058857f0a22)) (q (w 0x7ec44a41db812e 0x117c028807302ce 0x47c21c8acb0c42 0xc38b8ae9156a) (w 0x21b44fe88770f46 0x134c20e84d701b2 0xd34490886f1496 0x77628886ab096e)))) (q (q (q (w 0xe9c130cbcb1595 0x3640ee88ef094b 0x21bc52584d7018e 0x12dc0ed834d1242) (w 0x1b1c05885110d56 0x18f42ec41db8066 0x292c269841d0c2e 0xd0c10c892110de)) (q (w 0x1aac25b88b71186 0xc01980b10a22 0xb6434241dd83b6 0x248c53a8ab08eff) (w 0x135c06c80330afe 0x21bc52584d3083a 0x12dc058834d1242 0x176a491c5110d56))) (q (q (w 0xe9c18986a10c36 0x1b1c4e988ef0432 0x31c06c841d1246 0x21bc52584d709a6) (w 0x76c0ee834d1242 0x2c428886ab096e 0x233a0edc0030066 0x2f7c47741dd965a)) (q (w 0x31c06c8aad167a 0x24844378a4b09ae 0x76c17381dd069a 0x15fc28886ab096e) (w 0x76e01986c70162 0x23cc2c3858318cd 0x21b43f289fd0a5a 0x2514496892110ee)))))) (q (q (q (q (q (w 0x144436b84b70116 0x76c0ab80270162 0x248e0878a9a83bb 0x774505c53519d5) (w 0x76c20e841f0846 0x25ac2dc85ce83bb 0xf9c18886ed040a 0x2ec469583931c66)) (q (w 0x14d46d043e78d8e 0x34140c08774947f 0x28fa2a2c5451026 0x39c07b884300be) (w 0x22c1a1897307ce 0x292c427886f1242 0x17040ee84d3104a 0x15fc28886ab096e))) (q (q (w 0x76c01980b107da 0x38cc1f28c5e83bb 0x361c1888af70d2e 0x96a1f3c2190d8e) (w 0x185c57b8ab1846a 0x3dc421805f17c2 0x1c5c10c85fd07ce 0xfb44b9892d12d2)) (q (w 0x2c461f28d6287cf 0x2db44a28a751271 0x135c26980c7083a 0x21bc4368a4b13fa) (w 0x7741f383431242 0x144436b86ab096e 0x76c01980b10afe 0x2f7c5258d4283bb)))) (q (q (q (w 0x22c4a2892110de 0x1b1c28886ab096e 0x14d420543e785ce 0x4aa205c2e7133a) (w 0x12842c384f90166 0x22ac03c807d0a8a 0x6bc0d980770186 0x21bc49083f507f2)) (q (w 0xd402f87af13fa 0x2074414881f1496 0x102c06380e709ae 0x3754596883715c6) (w 0x9c0ee831707ce 0x12dc36381db02ae 0x15fc28886d70d56 0x22d203bc0330162))) (q (q (w 0x1e659288ad01c2 0x2ce4a980df1185 0x15fc061c48b00f1 0x21bc52584d70066) (w 0x2c403b8c0f1242 0x4ae25b85110d56 0x4aa0edc10f030d 0x19343af412b9642)) (q (w 0x15d458084fa83bb 0x7c43228c8700f2 0x22d43ff8119069a 0x144436b86ab00ba) (w 0xf9e1f083170e4a 0x15d43ff8b010be1 0x21bc52584d700f2 0xf841f383491242))))) (q (q (q (q (w 0x144435584b718be 0x188433543e78de2 0x4ac57d83e687eb 0x15fc058803300ee) (w 0x4ae5258d8c8067 0x25741a4892110de 0x1dc0198945146a 0x1b5c35584b70162)) (q (w 0xd0c45b40338a22 0x8e41984077869a 0xf9e3b588b88163 0xcc1fcc5551b2d) (w 0xb54310825c8067 0x17c63b5895e8a8b 0x352241bc76b11b5 0x12d251ac6cb0432))) (q (q (w 0x15546b34a7581e6 0x2ce43ff8cfe96bb 0x2ce637882e70746 0x20625b6c34d1c35) (w 0x1ffc05e83310472 0x70418582871806 0x27c437882e7038e 0x1ffc59b8a82850f)) (q (w 0x7cc4494bcb87c2 0xa1e59c8286984f 0x2afa67fcdc10615 0x1a467f4d018472) (w 0x302c5154cff8422 0x33fc40d4d438d8e 0x2afc198812f0ffe 0x252267fc6f105ce)))) (q (q (q (w 0x14d459d4d638ed6 0xaf4164826e9ae7 0x36d631082591b0f 0x1aac05a811f03a5) (w 0x354205ac5110dae 0xe7445c4dc18232 0xb7c4664deb915a 0x4640f48c8685bf)) (q (w 0x397636b834b1c37 0x24b446c839d12bd 0x23545f6892e9cc7 0x24b470c88f297db) (w 0x1c9c4b84e659286 0x8645954e6792be 0xf641374e698d96 0x16e411743d987be))) (q (q (w 0x39ae1d088c8845f 0x188a26ec4dd0769 0x30245294623831e 0xc6635583189cdb) (w 0x25fa737c01f15e5 0x2934308842315e6 0xd145e94a4d896e 0x43c6044e71823e)) (q (w 0x24ac496892f17a6 0x35844a44e738116 0x1d6273ac98712be 0x39de22884a70952) (w 0x2c2a73cc70b1ccd 0x15a44c14b0b8ffe 0x24bc25689428ad3 0x191443d44ad925a))))))) (q (q (q (q (q (q (w 0x17141aa87869cf7 0x361c26543558efa 0x19ac1528af69cfb 0x1b1c3218dbb0e76) (w 0x16842d389829cff 0x361c32b86669d03 0x190c39d839315ee 0xdb2741c6c70e2e)) (q (w 0x31241aa4e8587ba 0xd5626c82fd05f6 0x32aa624c2111655 0x24ec1378bfd05da) (w 0x394434864d0cae 0x118473d89390ffe 0xa1427d4bfd8de2 0x1884164864504be))) (q (q (w 0x3a1e0d38e629957 0x3a2644d880b1139 0xa5415b8189011d 0x1214244809f0146) (w 0xa1c2a1408f88e2 0x144436b84b7073a 0x150a04fc1a70006 0x27c1ce85ab09e2)) (q (w 0xc28886d7096e 0x37f458b87fe813f 0x114413b864f0d32 0x27c232845b00c6) (w 0x12742338425013f 0x1ed406384ef011e 0x3a1c20e88350f26 0x1f2c3d387910fda)))) (q (q (q (w 0x743ba877d100a 0x292c5c684b709a6 0x1aac36b89f3105a 0x57406686210a22) (w 0x2f4c0d38deb02b6 0x23e00180331466 0x30fc265823908a1 0x1cc16a854508be)) (q (w 0x11f404f40a38c42 0x11b42348d1b0b82 0x18840518e89011e 0x3a1c20e80c709de) (w 0x1dd4447876d0e4a 0xc0d38deb019a 0x28cc25b84d3003a 0x27cc4168a4b171a))) (q (q (w 0xcc28886ab0dae 0x254c4f7897c811f 0x28e1ce8948813f 0x2f620adcb7d116d) (w 0xf4416984011c9e 0x62617388db02bb 0x3441a7877b0fcd 0x1e40ad818901b2)) (q (w 0x2e345e98003011e 0x20b452584d3003a 0x1aac25b86d713e6 0x23e0198a330a22) (w 0x8ec1268e7708bd 0x31fc18583310d12 0xb9c4058b391796 0x34631086f1034e))))) (q (q (q (q (w 0x10740638e870146 0x3640ae88b8849b 0x1e40ad82e70312 0x13bc0478035049a) (w 0x292c2698a330006 0xcc36b89f3105a 0x23e28886ab096e 0x56e08782e71cd9)) (q (w 0x69c7438deb0146 0x257c60a894682bb 0x30240ad88b88313 0x1a745cb415b821e) (w 0x4641e8804911ea 0x1bc40ad88b51292 0xc047810f0312 0x2ce45cf8bc28093))) (q (q (w 0x27c46981a71cea 0x69c06384d1133a 0xe64464408f9d0e 0x2f2c05880d0813f) (w 0x117a058c2e70de2 0x3ac40c8b9d00c6 0x2ce44f886210162 0x23c26c841d013e)) (q (w 0x1aac25b84ef05ce 0x3a1c37881a70a22 0x23e00180a30006 0x23644a3855f0f51) (w 0x261a04fc55512be 0x305446d855f1a86 0x1c9c4ad40a38aaa 0x252403c88d710e2)))) (q (q (q (w 0x292c047809f0146 0x1b5c4f9882d13fa 0x172047c0030a22 0x56c2af88b50232) (w 0x43c0ae81891962 0xc0198049011e 0x23e10285ca8093 0x39c445a8c151171)) (q (w 0x12601980030092 0x12dc4f9812b1059 0x27e28886d70d56 0x3dc40c40a39ce6) (w 0x302411c818701ce 0xb9c051810f157e 0x2522051ce730312 0x2c673981890e16))) (q (q (w 0x3460d380f3050d 0x157c73a8cd10711 0x62460a80d111b6 0x39cc05880a30aaa) (w 0xf5c5888e4c8147 0x43c09388f30b3a 0x22c497892b17a6 0x346491809e8163)) (q (w 0x952095c58f1305 0xc0c0adc235057a 0x1c5c363873d15ee 0x20642af805f130e) (w 0x3cc07380f711b6 0x34460a8555096a 0x12405180b10066 0x49c04f415d8066)))))) (q (q (q (q (q (w 0x256c46b855f04f6 0x5744a48727073a 0xcc02480a30162 0x31c6b088cc8093) (w 0x2f4c519834d00ee 0x2c62ce8d2a8147 0x22dc4b8811911ee 0x242c08c88cc82bb)) (q (w 0xb9c5248d610313 0x2c2a0aec10f02ba 0xd3403b88cd18fa 0x135c525886f1242) (w 0x28c087815d018e 0x144435584b70ed6 0x28e01980490006 0x21220aec2191a3d))) (q (q (w 0x93645680eb01fa 0x22dc08c8e2f11ed 0x38dc579896a84f7 0x13640b48af70036) (w 0x3640fb873d0b3a 0x1b1c47b855d0ab2 0x25c408c871715d2 0x155435588b700ee)) (q (w 0x1444279803f081e 0x622143c4b70dae 0xb9c5858a49147a 0x350c4664189850e) (w 0x622143c34d00ee 0x43c3d18a4b13fa 0x2f4c43b886f10da 0x15543b582871242)))) (q (q (q (w 0xc02480330146 0x4643b5805c8147 0x28c45a834d17a6 0x34aa02ec0490066) (w 0x1dac46685b116ce 0x22d428886ab096e 0x1674490886f1496 0xd0c5e98127115e)) (q (w 0xcc02e8e710092 0x28e1738d0080bb 0x2f4c51981590115 0x39c00688108313) (w 0x36b42cc858f0ae2 0x1b1c5968a3d167a 0x24b44a182e71806 0xa5633a84f2850f))) (q (q (w 0x31c26b881f13fa 0x12dc14381db83b6 0x43c28886d70d56 0x14b447942878312) (w 0x292c26b80c7030e 0xd0c093892110de 0x12dc0c4810f050e 0x1743b585110d56)) (q (w 0x24aa0c4c0330092 0x1aac25b81db013e 0x62449585110dae 0xcda04fc03300ba) (w 0x1b1c0878bf91b4a 0x250c5e986f10e2e 0x24720c4c08b125a 0xc444ec868917e6))))) (q (q (q (q (w 0x85c11483290476 0x4bc09c881b19fe 0x25c471586f105ce 0x188433441db82ae) (w 0x2bdc6c38657050f 0xade3638a2b0726 0x20c442c818903b6 0x76e28886d713e6)) (q (w 0x16d21a7ce2912e1 0x6220b6c1db02da 0x15540b681db830e 0x119e11c881a8713) (w 0x3dc15b897117a2 0x6240b6838901ce 0x15540ed416d8aaa 0x1dac04f816d021e))) (q (q (w 0x76e02e80330092 0xade4b8846717ad 0x2bdc421805f02b5 0x1b1c5158c0b0606) (w 0x76c07380f7056e 0x15540c4816d021e 0x12402e876b013e 0x38bc479415b8066)) (q (w 0x6266b284d882db 0x292c0b68187018e 0x2f4c437810f024e 0x12dc0ad83431242) (w 0x12402e85110d56 0x56e04f85550066 0x1a461f8e771ae5 0x1bc42778c450272)))) (q (q (q (w 0x2c2c03a8caa82db 0x2f4c607816d03b7 0x5b64ad87171256 0x256c49581db128d) (w 0x15540ad816d021e 0x12402e876b013e 0x16746b341db8066 0x5b40ed812711ea)) (q (w 0x1dac04f855502b6 0x126019804900ba 0x100202ec01f195d 0x17141ae409f873e) (w 0x7c39685570f0e 0x306426b84d909e6 0x1720adca4f05f6 0x136426b82fd06aa))) (q (q (w 0xdd410382f880bb 0x76e39388cc82db 0x22e46f58a4b1832 0x2f4c4f9834b105a) (w 0xc28886d7096e 0x37c0708dea856f 0x2c2c162840685f3 0xd2c45c88b707a2)) (q (w 0x1cb42e287868713 0x2a32233ca0505fa 0x4640878a5318d6 0x119c00f835c890b) (w 0x103c36b8a0505fa 0xb642428e6286bb 0x30642ab8deb06ba 0x135c43688770f0a)))))))) (q (q (q (q (q (q (w 0x24844378a4b09b2 0xcc15b810f0712 0x12400182f9096e 0x172233c6ab0a22) (w 0x1b5c08a848505b2 0x1444355803f081e 0x76c45c4485896e 0xe2417c8e67090a)) (q (w 0x1e145258467021e 0x248443b886f10da 0xcc15b810f0712 0x27a0edc0490006) (w 0x306458588cd058a 0x22e46f588b707a2 0x27f4525886d1b26 0x43c0ed84f3105a))) (q (q (w 0x144436b84b7056e 0x27e00180490066 0x1720edc38d0c45 0x76c45680791832) (w 0x373c2ce81e31622 0x1f943c28a4b115e 0x21b408781270246 0x22e45e9887710de)) (q (w 0xb6c2988129012e 0x27c18b8e71067e 0x144436b86ab096e 0xc02482f50066) (w 0x163c32180e2813f 0x15d473d41db8b32 0x1ffc0ed8c5e856f 0x1bc42ba887b056e)))) (q (q (q (w 0x37c7248079119a 0x2f4c3b5810f05ea 0x12404f80330692 0x8ec2f488c483b7) (w 0x39419c864d0452 0x1a0416c86f10ffe 0x14fc46142b79cf6 0x1fcc17d835506de)) (q (w 0xbe646684d70aaa 0x204c21d87e91189 0x156417b801f0eea 0xbe415b88ad06ee) (w 0xc45b88cd05ca 0x214c43b8785021e 0x1dac01f84390fe6 0x1b5c43689fd09e6))) (q (q (w 0x121c2aa803317a6 0x12dc0ed84d909ae 0xd24490886f1496 0x1aac2888049013e) (w 0x135c2aa827a856f 0x24844378a4b096e 0xd245e986ab0a22 0x17416c8a4884f7)) (q (w 0x12dc36b890b0fe6 0x2412172c6ab0a22 0x1934114823b0bd2 0x1bc43ff80e50672) (w 0x174322868105b2 0x1aac3f988530692 0xb9470c88d110f6 0x21dc3c2810f0006))))) (q (q (q (q (w 0x27f4279876b007e 0x135c2aa86d710da 0x292c25b85110d56 0x45408c892110de) (w 0xadc13d834917a6 0xcc024809f03b6 0xfec1d88a8c85cb 0x1e2c3e280550566)) (q (w 0x11bc3b9877b04e2 0xb7417b8169003e 0x36dc1bb81f705b2 0xadc08a827b05ca) (w 0x76c26b84d9090e 0x1e8c0aa810f0d56 0x292c3f988770f0a 0x27f4279803f10de))) (q (q (w 0x1b5c288892110da 0x27c1a48bd3096e 0x27a0edc0330092 0x122c466427b8ed6) (w 0x36dc456859d04f6 0x248443b878505b6 0xd245e98127115e 0x76c7388049013e)) (q (w 0x12d45f6409f8066 0x12407080c71cc6 0x15cc00641db813e 0xafc140809b038e) (w 0x63c0c8840504de 0x78c3af84af071a 0x16741eb8a911622 0x61c49788f311aa)))) (q (q (q (w 0xcfc5e9810f024e 0x384063803303b6 0x108204dc09f0092 0x36620edc921021e) (w 0x43c519827b8aaa 0x398c5f682819536 0x28cc43781da856f 0xadc60c855f1496)) (q (w 0x1240198511096e 0x56a0edc09b013e 0x21b43c28a4b13fa 0xb6c298887710de) (w 0x1aac25b81db067e 0x12401985110dae 0x26c04f8157004e 0x20cc09585ae82b7))) (q (q (w 0x39e44c385351ab6 0x248c2568a330aaa 0xd542ef412b895a 0x135c26c801f04e6) (w 0x1e145258a4f05f6 0x21dc437886d0246 0xb6c298812917a6 0x26c0ad812b067e)) (q (w 0x144436b86ab096e 0x55c01380490066 0x15d45fe409b813e 0x1b5c496894311aa) (w 0x21b4429810f030e 0x31c3b583491242 0x1674245412b81c2 0x56e4a188f311aa)))))) (q (q (q (q (w 0x183c32782c90cc5 0x49c0c3815a83b7 0x43c06380e10256 0xcc1a48bd30ed6) (w 0x4ae024809f0136 0x128c3e282b30141 0x204c1388057093e 0x1dec3ba8caf0f16)) (q (w 0xb7417b801f0ee6 0x4846db83770ab2 0x9c73288d51132 0x135c243803f0692) (w 0x1aac28884b709b2 0x28600685ba80af 0x214c0878bfd11a9 0x292c09584d70aaa))) (q (q (w 0x1dac4a186ab10de 0x1b5c288892110da 0xcc1a48bd3096e 0x11720adc0490136) (w 0x7b402b80710a6a 0x24b4732815b034e 0x21dc3c9878502ae 0x136420e876b0872)) (q (w 0x4ac355886f1496 0x248443689fd09e6 0x2f4c25b86d70a22 0x27c04d80330692) (w 0x167448540578092 0x56e0068e4280e3 0xcc5e9892300ad 0x12404d8349013e)))) (q (q (w 0x7c1ba85de80af 0x48c52782fb06aa 0x135c26c805705b6 0x13cc01f876b0256) (w 0x21b43c28a4b13fa 0x24845e9887710de 0x55c013809b0692 0x1aac25b8049013e)) (w 0x9e01985110dae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6198790622437203173461),(3,963870386419851397),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(16,66498889919007499012456581),(19,77073670124933020702662741),(20,98967322140813),(25,38085627907365398196707413),(30,13208413748962577801223),(37,118758464233607),(46,169915421148263577692534357339672664378075992316052183286945038342),(51,972894630789128325),(56,1148556458410868766),(59,819738703185846329),(60,810733705034899477),(61,38365811920806453636391324482660539411576364630033),(69,1376313),(71,107600485893723258083909730),(75,1491011),(76,1148557009240957109),(80,119860593524904),(81,9408663735840825065607),(82,6494042135699504857224),(85,7527064310176384426126),(88,1148557005348397204),(89,8412526029114077519893),(90,321047155025504792638101754159215139189910351785435156),(96,8117436686676624883860),(97,9335052399380557111317),(103,124824616379946375282081811),(104,51082761127391875887194197),(105,9408965512753543741599),(113,981897982155882520),(114,1148557009173799084),(120,761194658957279365),(127,8449599696438547423365),(132,9076798002144061571207),(133,1032478869355459468289500438581),(134,19275591001400993670946697155134767124),(136,9408978994412616229012),(137,93696104730989123407650835),(141,28317776302989068642133190450579977017154502541316),(148,933443362874238885030605004807),(155,9187577519935368642584),(163,14429708423),(168,963870386419859607),(169,106114684649631),(170,3547457),(172,11342651413),(173,981897982156128310),(174,9003042540049216643220),(175,127241508693904909555367944),(181,138549740380225),(182,762606126775098141238918266925),(186,16980582615),(193,9408839382824302059689),(194,703177750965524787600768081940),(195,92919001432212),(196,841850309475163457510150127636),(202,9224371956933029240979),(206,139101174407337),(207,1416262034386664868545352607301676048245497881),(209,9408979010357816631455),(218,307041168638452088749129302044),(219,8560316189677756973254),(220,140201625632927),(221,140202632405182),(223,923324245609709713),(232,8191327264457945718919),(233,2096708343687157076980366556645598685327418915267044098068),(235,1148553159809392795),(236,1802453),(237,1148547662855119017),(238,140202632265839),(239,762599173791374336295316987924),(245,1040432131183132807),(254,136905573720233),(255,93393799624234754296659988),(256,16980287641),(257,1139548161054310557),(262,7221260810945623479514783197593604),(263,1315106069726666756),(265,8560081978854747472005),(270,99517413433477),(274,2072789),(279,7261830582517546880699940540432390),(280,1324114368627269638),(287,855784546259615879),(294,6678405983748827086872),(304,9335151482972352520340),(306,307041169708493860410606764060),(307,5608377720133963186200),(311,12483674284),(312,93091014645394101443600404),(315,1148544913740587177),(317,1253469),(320,51082761127391875551633428),(323,15973351593),(325,13288939673),(329,108203214755541699464142895),(330,846802069632313989107737616466),(331,9003042531802678108308),(333,1040457421293019305),(334,1148557006153883817),(335,128452426897000134244352014),(340,79791723824976111685672964),(357,93091568025198314727579668),(359,95117487751308),(367,5608377720134097420312),(377,1121499673456427156),(379,11363464596172608667668),(384,139649252008001),(389,103366241058964),(394,139101174407316),(396,2454463747326589378295916654927897),(398,11437260579666835849238),(399,140202498261207),(402,6715326459403781218327),(403,17282053251296826546188019068156821526),(407,104465886920854),(411,1107989974220185750),(423,76167972019532010070442038),(427,14905541226988472623148),(428,14899970261),(430,93411106605242704186565538351645320500304387269136864731750355867982673158164),(436,126034796609696959604080660),(437,12953452607),(450,140204712566941),(451,475423685399129162254771232789),(454,106115557081245),(462,140200685936797),(469,864795044384989340),(470,93998336402091954316001318),(471,1135011022027219100),(474,106115154444447),(478,544755279439118144215819878532),(481,108312969494662),(484,106115691282591),(485,140200686117036),(489,1031445275444158612),(492,105015642783903),(499,864774699728445464),(506,15839133865),(508,778333),(517,73751227320067808908460180),(521,125359158239381),(522,108311694327940),(523,109411205955716),(524,116008275722372),(525,124804368744580),(530,1459221259950268420),(539,1026937276964839556),(543,1468229558850871302),(551,1098994319703179412),(552,1035945575865442438),(556,2039961),(560,140204712960220),(568,15053020595190753755202),(570,112709740839044),(572,113809252466820),(574,1148556459015700687),(575,120406322233476),(576,5152348602382944499075917903282326),(581,16980361373),(582,128452353245149422426816524),(585,887303695062114436),(594,1139544858291314836),(602,11342651540),(604,102762974726249779869425732),(613,140203303493808),(614,981902380739747986),(618,102762421323925919113617413),(622,9334921799941246754975),(626,990910679573102740),(627,972870438513442949),(630,1107989974488637606),(634,12617996333166656798742),(637,139104060407996),(640,140204712845502),(642,999917878961578119),(644,74356907868128918665355417),(645,14430101654),(654,1040432131183288470),(664,113643491678315717419524149),(670,139654889537657),(672,127008090144964),(673,261366768508411777458722016411404252889152),(674,92919873806472),(679,93998484012079937745469490),(680,17114529999),(688,37480390175752494325661700),(692,76472712479359561232523328),(699,93696104730988573517668377),(700,136899466543252),(735,15436906723),(742,9335097462319832539309),(745,9335174023512826806453),(748,1062977070777794724),(750,16980123831),(751,30225580658762184805892100),(759,14899937373),(760,864791192402862134),(764,1071984270166769830),(766,1031423831812808851),(773,139103791849648),(780,2040037),(782,2040024),(790,9335183005420361162902),(791,140203236565158),(792,127557845958789),(793,1144052860663316666),(795,106115154387103),(797,37480722203628425615786028),(805,1135037413527748780),(815,1144045712428351662),(822,11437508280944943357974),(827,157906306158329487247986210662206088093716),(831,1022571721747150195846537592854),(834,126035018231867610875183154),(845,93696104730989123407880214),(866,139102651064516),(871,1745053),(884,136905574121687),(893,76473118406814423301275824),(896,16712007895),(897,2039977),(899,959366238378950809),(900,16712122600),(901,140200686051497),(906,8117134914162153488436),(912,20106500488009867426289934124628099076),(913,1144045712428294318),(915,140204712665257),(927,762606126184779814531544555545),(928,42041784859015451887744660783618039958),(929,11363577188362450542617),(935,4605525854735443687072302089335079348677828627),(943,140203706269886),(944,125355601207437),(951,1751936540138848260),(952,2427704917051201767569032745533530221412291155915287085060),(953,1769950938648330244),(954,1787965337157812228),(955,106115489980583),(956,93694961046367352297766943),(957,1823994134176776196),(958,1842008532686258180),(959,126037121178707512993267794),(960,126034796753829742013726740),(961,140204713099471),(962,3547445),(963,124826092412252981700476978),(964,2435051291319650533380),(966,3252489),(967,3350793),(970,8412530518421664464950),(971,127006882168968),(972,26296534901074886576562205),(975,12953534641),(976,3514649),(977,3547417),(978,3219739),(981,8191210148874180280465),(982,16980418736),(983,3547421),(984,981897982156251301),(985,9335151507164830122148),(986,3547423),(988,3219749),(989,3186983),(990,1148544911861424294),(992,1783483730447679532),(993,140200686092471),(994,1819512527466643500),(995,1842030525603495980),(996,9408843893572164059160),(998,14942340130748496445506),(999,3252549),(1001,2531609),(1002,3121461),(1003,2089175),(1005,869299194304995473),(1006,3383607),(1008,2039913),(1010,3547447),(1013,1139511323186667673),(1015,311992928795602618697247981598),(1016,3350847),(1021,999899734335545494),(1022,84122707067025),(1023,140200551833772),(1024,119688268305299409180672066),(1025,3285329),(1028,3318087),(1029,106115020169373),(1030,14062130189804028540437413788047707933858803634155374208253956),(1031,80273342496875),(1032,92368775725188),(1033,14610298737421724516418),(1034,1026940575633997924),(1035,954843394345042004),(1036,864771401797632064),(1037,1134987379439861884),(1038,1143994578694602878),(1040,215427259092119380839597547540),(1041,103065538357668497993728060),(1043,3514709),(1045,2810197),(1047,21103969179244283185913056284169977878),(1049,16980312269),(1051,864776898751701020),(1052,4612231012810467229724),(1053,1022574140041488761575499587639),(1056,963850593599782998),(1057,819735405523927094),(1059,1035947774888738918),(1060,684627416702812184),(1062,869298643810984093),(1063,3481957),(1064,107900909459610304393134148),(1065,3383655),(1067,3449191),(1068,3481959),(1072,631425892784853728715590672532),(1073,810728206269186100),(1074,657604719426961424),(1075,16711876777),(1076,140204712976574),(1077,140203236270257),(1080,102763306898245296610058260),(1081,36573991003988746660413476),(1084,138549740429433),(1086,7084373967159050666048),(1087,3121473),(1088,75564874335441879278198931),(1089,8191210155471250104470),(1090,3137817),(1091,972885831676248197),(1093,1148557009711120606),(1096,7121289991447958069407),(1103,3434472669205577010997255577311419462680887300),(1112,1802455),(1117,815235655193903188),(1118,125908578640008),(1124,106115490046121),(1134,103064173001319434529439752),(1135,136901480063145),(1144,139103791612077),(1149,71636972302900499045367829),(1150,711649014467035166),(1159,139103120842965),(1160,125908376821907),(1161,15235457229),(1162,127556503412872),(1163,103669742742809814099181590),(1164,1117012568181407864),(1165,15369674888),(1166,13208413752811003355174),(1167,16979828889),(1168,13872496536164938457144),(1169,11342651415),(1170,125908847075538),(1171,139103590383803),(1172,15369183365),(1177,126034796825896133218549796),(1183,135802303979684),(1190,968374537145360519),(1200,125908578640070),(1201,887309742174822532),(1211,9150409303414520447096),(1217,981897982156210240),(1222,9408969986663605567636),(1224,8560329705973257527465),(1226,1098977826827436053),(1227,1062977069301235887),(1228,76473007690308537493561500),(1230,1031424932129874068),(1231,130857454837965),(1233,1116972980930379896),(1235,140202699489415),(1237,93696437038111870624899103),(1242,981901280825409620),(1249,981902380337037398),(1254,1148557009174192350),(1263,93696104744499372198453273),(1265,869298644079460476),(1267,1144034165945630846),(1272,846776247090651269),(1273,103367511432038939215175702),(1274,779213455781740692),(1275,1040440378728456328),(1276,3416421),(1277,1148536666665402575),(1278,3383639),(1279,1785005566613209172068741805162504),(1280,2393542236369772647757286555721750),(1281,3416445),(1283,1071984270166614182),(1284,693272719272588296476533399572),(1285,13154721945),(1286,19608019702233996569353263451172159508),(1287,84931392682915844300881942),(1288,12617996333166656643094),(1289,93694961032856553415680031),(1290,140204713017557),(1291,1148536666665402518),(1292,16711491737),(1293,9002984002601855647877),(1294,972894631594729605),(1295,762606125262424593148619759641),(1296,1067452076055625780),(1297,1067469668241670228),(1298,134702322122872),(1299,108203214782563847118823494),(1300,14563606552),(1301,1148557009576755388),(1302,990909030104211609),(1303,127005338443912),(1304,139649252040825),(1305,36573474445607390108893204),(1306,1040457421158785193),(1307,139105000005852),(1308,19608465930100859682899665421626540052),(1309,36573474423088291454156820),(1311,8412715189647833211016),(1312,2941271),(1313,1031427681311695017),(1314,1148518521434792086),(1315,118759470596150),(1316,1148518522240098454),(1317,3416405),(1318,140702341345680924355627909379111879630458239669130020466886647814),(1319,11363739315200122454036),(1320,968378385771675798),(1322,1040450275608510614),(1323,19275672131039408277628379748389519372),(1324,1818717),(1325,1098997070630109389),(1326,1148557009576886460),(1327,9150553435095270719608),(1328,140202162176135),(1329,689132662241525788),(1330,106115355779241),(1331,7822288786995836600404),(1332,990910679573176468),(1333,12953551017),(1334,9150274193224595308596),(1335,139103590645948),(1336,139104663273524),(1337,262470492037476332793191841836),(1338,99517144998041),(1339,2576128491667288936085707345477676),(1340,1108012515215138985),(1341,136903694672053),(1342,1098981675319402643),(1343,1098995419684708499),(1344,106115624304809),(1345,846776247359185044),(1346,9408979015856314253487),(1347,9003002018649833898131),(1348,1139548159443738805),(1349,1031423831812767891),(1350,1148522370866495638),(1351,8560185559446818193543),(1353,1139516821281890473),(1354,9335183005420965167254),(1355,139654620700759),(1356,9335151500565008490670),(1357,11342651542),(1358,9076667379610442629270),(1359,3416373),(1360,139101979771037),(1361,84931429423264009921380372),(1362,12580949705037439074324),(1363,2924885),(1364,19275915559573569796066474858350149652),(1365,8523292078996316143748),(1366,1139511323186667668),(1367,855784546259771542),(1368,8560077473055761301639),(1369,140204444647656),(1370,103366404595866019574505497),(1371,3088725),(1372,106114684674215),(1373,14765711567),(1374,7785350250756039655556),(1376,1032468592268291441402105470996),(1377,140204444647640),(1378,84628017489329076144701465),(1379,1044941228167471268),(1380,127005405552775),(1381,139104999612573),(1382,1121499673590669476),(1383,130857454641349),(1384,14497145029),(1385,139104060407987),(1386,1044930232648499336),(1387,9335052399376060325909),(1388,12953567401),(1389,127558718169257),(1390,139103791587497),(1391,36572293687334791498874900),(1392,968374537145335958),(1393,9371635123209427206198),(1394,106114214838408),(1395,139101174366365),(1397,8560104498502420471974),(1398,972894631259308180),(1399,1044961022799683748),(1400,74357940935341591244529842),(1401,2096542207671053905721006649448592403062715895584928088068),(1402,28317910111549796070677938874462989585784925896708),(1403,139100905971886),(1404,93091568025198314727579684),(1405,1818777),(1406,1121496924677243028),(1407,93696104730989123407880230),(1408,139100905914525),(1409,628947897897755379059177734292),(1410,462824565253570890103677292448625000620114),(1411,3514711),(1412,2810167),(1413,1148518521837527190),(1414,76473634987712128990462130),(1415,12953510045),(1417,103366625961301253502320695),(1418,106115624206397),(1419,15973810349),(1420,1135037963552194764),(1421,140204578291884),(1422,8560329674634894049415),(1423,232759326963731764562383650841),(1424,1253471),(1425,16711983320),(1426,810733700538114069),(1427,9076798003793396162710),(1428,1148518522240204950),(1429,1098981675453816996),(1430,1148557008100057269),(1431,1040433780048076967),(1432,11363577185613537116185),(1433,959366238379032733),(1434,106115557138606),(1435,103915996954781),(1437,118760544739464),(1438,1098977826827509908),(1439,93090424309049696622772249),(1440,9335097462319832473764),(1441,2793753),(1442,9298023808193663434908),(1443,103064173001323283021479956),(1444,19275672138467955724196192034754838548),(1445,19275672138467955724088101795205906440),(1446,9335165015761937146024),(1447,136348636741648),(1448,1040437078246555702),(1449,1148557009711120574),(1450,93694961046367352297668639),(1451,8560320698775009263749),(1452,103367511405016790554009622),(1453,693273020434118520414937350149),(1454,14899421277),(1455,75566940623001156706558099),(1456,63475357754257671850197139),(1457,959367336615452819),(1458,12953510069),(1460,940872213290279993158461399100),(1461,118758598451348),(1462,2454458795566284658307629215588372),(1463,93998336303003415255498774),(1464,16712007833),(1465,93998262389909286474366996),(1466,74357424264358147099312296),(1467,1148518522441482390),(1468,8191196642473344655502),(1469,113260906135695),(1471,1148557008569901237),(1472,125358553636981),(1473,102763306749625409193877524),(1474,9408947485157740609695),(1475,16711868597),(1476,127008291619031),(1477,972895730301067411),(1479,9076843046387410083975),(1480,1148555358362935479),(1481,9372062948129113825311),(1482,2393611563733162676467502080507924),(1483,1148555360443285663),(1484,56826376422338053885018252),(1485,9003038032051945513128),(1486,1107994922022486151),(1488,614092010897345138692159750264),(1489,106115020169375),(1490,7646760601025529179849719768604697),(1491,127558718431408),(1492,103065279950113134065795094),(1493,9002983985007522160773),(1494,17114341557),(1495,106115154444445),(1496,7221164273386064983183097988948036),(1497,12953551007),(1498,14497276111),(1499,70126147096801536703266948),(1500,8560140525649903517832),(1501,115457101777677043888537651),(1502,9372081014208897974367),(1503,130857454346385),(1504,1107986125593821207),(1506,118757524684933),(1507,16711999704),(1508,1031423832416747653),(1509,77076068480927015890034836),(1510,6896645719727638112269359454502980),(1511,12953551031),(1513,36573843389496063554945046),(1514,1139548157161939118),(1516,1148524020133937318),(1517,103366240837765),(1518,9408915944018437120176),(1519,1148539963052540076),(1520,139105000005820),(1521,118207768871048),(1522,15237542093418975084594),(1523,628931877564583126819287711902),(1524,124807187701924),(1525,124806717800596),(1527,15973785776),(1528,1067447680156934276),(1530,1108016912255041711),(1531,1148557005482770607),(1532,1107986125795221654),(1533,138551351042169),(1535,1040435979809628310),(1536,106115154436246),(1537,1148518522441531542),(1538,93091900089111838659616788),(1539,1022566885453503851782761398294),(1540,1148524020133961878),(1542,9335115477817450897565),(1543,819754096348635193),(1544,954848893111279751),(1545,1116972981131706488),(1546,140200686035113),(1547,139101174472878),(1548,102763306749625409194074141),(1549,1148547662855143593),(1550,9076870068535266418886),(1551,73752444949314401467441285),(1552,869295344537821334),(1553,249),(1554,1148553159809417388),(1555,5608458752490387791896),(1556,1148518522441425049),(1557,12953493677),(1558,9408947485157673500831),(1559,140200686051504),(1560,9334921796642577686697),(1561,9002835366219214913669),(1562,9334876759545986842757),(1563,139654889152577),(1564,12618117933655130808342),(1565,138553766912117),(1566,140202498261199),(1567,1148544910854791304),(1568,287228385649131817761157406740),(1569,130872307921278477994967060),(1571,9408879935012627415209),(1572,9002857885317668905129),(1573,1148544913941913769),(1574,139101174423697),(1575,139101174423721),(1576,1098981675319574661),(1577,1139536063003795624),(1578,68916889132195395157598356),(1579,140203236565190),(1580,262468981064678267941168398340),(1581,1031443076219551892),(1582,16711868629),(1583,1148557009710989502),(1584,30225949706249592599789572),(1585,77078245219249011094184093),(1586,968373436358566035),(1587,140706207635732935935380901540173520658142211627873861295046844420),(1588,130857722962095),(1589,869299739899117598),(1590,972878135497531528),(1591,1139544860908814523),(1592,215427259092119380839597580313),(1593,13134604256868827963460),(1594,1785012994253444884350391602585608),(1595,1148524020469465247),(1596,869298094457880735),(1597,2821384590527285573202816272439180496963141652),(1598,140204712566957),(1599,1098981675453816980),(1600,1148557008100057247),(1601,1139542110049312935),(1602,869298094457880751),(1603,20106967047813607907177487843408920596),(1604,462803294968600701273900144005811613515780),(1605,7305793464275908952088),(1606,869298644079050780),(1607,76773910655343426886090804),(1608,20106967047813607907177487843408920584),(1609,140203303690416),(1610,77077212179059586486313125),(1611,1148524020469522608),(1612,107598678058756989990314020),(1613,9335097442526072922257),(1614,9408830375071331418176),(1615,1144020420372144254),(1616,1139532214645030940),(1617,968378385771700374),(1618,76170185763930494244798588),(1619,972895731106373767),(1620,1148557008100139191),(1622,981902929958592644),(1623,462803294846874055095127070720216266752004),(1625,1139510222534189204),(1626,9076843046387410460847),(1627,139102919237789),(1628,1022576255735541137062188507191),(1629,1148553159809441964),(1630,1148553160883183793),(1631,106115624304785),(1632,17114652848),(1633,626472017819364788885371011260),(1634,127008090284168),(1635,115461233888886349520945203),(1636,76473708657583836319948920),(1637,140203572134119),(1638,1031430430090764457),(1639,75566940623003356736667826),(1641,126034796735813694035361812),(1642,129659360333134167904780296),(1643,7646760607675248525644175455338518),(1644,1148544913472209071),(1645,4949472500775113761823840569344148),(1646,96216999379084),(1647,959376134184804486),(1648,136354877857879),(1649,1044953874564186245),(1650,1143983578880065564),(1651,824251650810216583),(1652,73752444949314404689027219),(1653,118760410521753),(1654,999917878961954951),(1655,693282995252875096854754394120),(1656,96217938927756),(1657,140202632143007),(1658,77078356151936474907336882),(1659,102763306749625409193877529),(1660,1031443076219043987),(1661,139102986346669),(1662,1148557009576632508),(1664,9408663734191557623943),(1665,1144052860663316671),(1666,311992929939422357805041467422),(1667,14497210527),(1668,1035950524204638342),(1669,9187451443338951557268),(1670,118759403757701),(1671,136905573990611),(1672,7969808683744325976196),(1673,7932955736241568268438),(1674,972877035583185029),(1675,950343643813716100),(1676,972864940955205767),(1677,254429624301692745535431551915748568815979434134781956),(1678,118757524668551),(1680,93696104843579114092019731),(1681,1148555360443285599),(1682,9003056068993060610221),(1683,1376376),(1684,9003074085041173471396),(1686,1818839),(1687,103366958029716727928627222),(1688,767561211847313592031891472406),(1689,2576153250166027710283027342082068),(1690,972895729159970963),(1691,85839452097665674579779604),(1692,9371927887426607882361),(1693,17114800372),(1694,16712122597),(1695,21103888044648668034536139977004335124),(1696,21103888044648668034536139977004359700),(1698,16712122612),(1699,1144001175160299550),(1700,9003051565391419875492),(1701,136353804632183),(1702,118757524684935),(1703,14899847325),(1704,693273020434118519865450110998),(1705,118759537975431),(1706,567521729950777398),(1707,127006546403463),(1708,8744801651410700239046),(1709,17114562767),(1710,1148555360443310239),(1711,103065206037019005284663316),(1712,1148557005482795156),(1713,864790092891234356),(1714,11342651461),(1716,93696436884972440863948831),(1717,157906306158329487247986210661656198062100),(1718,846786653540582525608260788249),(1719,14899970263),(1720,30830486412040401280090116),(1722,30830043577577798159613956),(1723,990910679572783237),(1724,1040435979809603750),(1725,73752924452054386326446228),(1726,8818588628805050089668),(1727,77078356052838581608562718),(1728,8486529194685113376822),(1729,9076870068535266394319),(1730,1148545463832297679),(1731,12483698857),(1732,140204511650014),(1733,9408911461862038323398),(1734,841850309475163459709374734418),(1735,1139514621720789020),(1736,76775497453693314715222190),(1737,113643491687322916674248729),(1738,56830784658964547859598668365763633174),(1739,1802335),(1740,1802393),(1741,17114456254),(1742,1022566885453503855081363529753),(1743,8560104494653659848837),(1744,8412715215487430205576),(1745,17114530007),(1746,9335178535359059845294),(1747,792726454291046533),(1748,117108257128581),(1749,117109331009684),(1751,139104060186781),(1752,1906764406487444022121956890583060),(1753,10268885140),(1754,837762450564874376),(1755,93090424349583742737989661),(1756,1906764406487444022121956890615833),(1757,139104194724045),(1758,14765695129),(1759,122058676109336),(1760,693273021577830175329086578713),(1761,262470492037476332790507159556),(1762,140203706007711),(1763,106114684666013),(1764,9076667379610442653865),(1765,9408843900169233825816),(1766,959366238378991749),(1768,999917878961954963),(1769,139103792046256),(1770,9334876759545986883717),(1771,70126146939151356932333592),(1772,1044931881915957381),(1773,711654505246302225),(1774,869295345141883030),(1775,7822122094977765023765),(1776,9039706321523815121043),(1777,1067474069576982676),(1778,103367511432038389324652566),(1779,130305081458861),(1780,19608019702233996569393809042360705044),(1782,990910679573119109),(1783,11437373172956055117849),(1784,262474119257666047147430658054),(1785,118757524660360),(1786,693273021504043199033845661704),(1787,130869466852455905547681800),(1788,1062179152141161841785389129750),(1789,765073542712670575809599315990),(1790,1148555359906750654),(1791,1022566885453503851782761398297),(1792,56830784658962734433836142835762536455),(1793,100616656642201),(1794,1107989974220185766),(1795,1108020211259728038),(1796,59155351767262780600931854200850915426),(1797,231979223474086450316355096172058013672210891461009412),(1798,1044931881915957257),(1799,1148555358832697527),(1800,1010197459362780703868869771330),(1801,15089828501747556081668),(1802,1044943978355826833),(1803,108203214755541699262930991),(1804,140204712583327),(1805,164716274055689075976741786635465931300884),(1806,556758779173054506858215528194726961496068),(1807,9335052399928568274998),(1808,1139548161054253213),(1809,8486317494716502687772),(1810,9408979010358219489382),(1811,626464158842126434334149943360),(1814,129757943029959),(1816,626461740068109465145184551058),(1817,631425892784853725417055871134),(1818,9261364533069216522436),(1820,1099008066954502340),(1821,9408875411621321023656),(1822,65894058146388948185825332),(1823,855784545655709831),(1824,54709649410832983379918876),(1825,8043708269823003770934),(1826,125907236135081),(1827,1135026966690889852),(1828,6715425574331791884309),(1829,140203101913263),(1832,1148548212476879039),(1833,981897982156111924),(1834,1099004218327802025),(1835,846786653429897554813570326535),(1836,1148553159809360044),(1837,140202632208556),(1838,20106926453279003920802055338839973908),(1839,869298090631675934),(1840,77077212179059586486313096),(1844,1031427681043259561),(1845,1139516820879122589),(1847,17174873765241273595666486472282868965889768630165071848480774),(1848,36573843389496063554936857),(1851,77078245480481431196590214),(1854,1148545462221357225),(1855,1139548160249143477),(1856,9408843892471847182400),(1857,1148557006959190185),(1858,77078245219249010892857498)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3214024c3c704dd 0x36443840578802 0x27e40588ef0137 0x2dc2aa862d1511) (w 0x39ac0638e3109ae 0x27c4f68c8f1862 0x133c4f9882d1496 0x144436b86ab096e)) (q (w 0x25144678e7112e6 0x92c63c409f92ba 0x8cc3438b35061a 0x24346358c21066e) (w 0xb9c04f810f0232 0x233c738897312ba 0x92c2ed409f928a 0x274c343869304a2))) (q (q (w 0xe34211833307fe 0xd744778af305b2 0x1e144d48c190aae 0x27f4279811d10ee) (w 0x121c20e8c6b10da 0x364c4378a4b09b2 0x144418c86ab01be 0x276c11984b70dae)) (q (w 0x4644868c210476 0x27c1a58bd3021e 0xcc4678e7112e6 0x397a095c027128a) (w 0x8cc09589ed182e 0x43c08c890d1842 0x25cc04f834b17a6 0x251401988cf1ce2)))) (q (q (q (w 0x257204fc0271312 0x9c4c4809f193e 0x9462118dc28257 0x27b215bcc1919c9) (w 0x232452582b71526 0x27cc19f882d12e6 0x144436b84b717a6 0x264215bc989128a)) (q (w 0xafe28e86a10c1e 0xb964648c01182d 0x27c0958923056d 0x27e01389450066) (w 0x6c579412b8ed6 0x36455688ee856f 0x18d43a042f9818e 0x274c102821110e6))) (q (q (w 0x276c1d38e69061a 0xd5636382e70a3a 0x7dc2ac82b702d1 0x1554243835511de) (w 0x27b417c84d909ae 0xb9c28e89db0256 0x1b5c35584b712ba 0x25cc4d489450a22)) (q (w 0x47408780271ce2 0x21dc3d1803317a6 0x21b44fe886f1496 0xade04f834d1242) (w 0x7ec30d8e151155 0x6c211816913a6 0x2a844f34355883a 0xa442d88b010b36))))) (q (q (q (q (w 0x32bc3bd82710f8a 0x23bc132853b06aa 0x27b424385550872 0x251426c805d05ba) (w 0x10ec355811501be 0xc644d4876b09e6 0xadc25b86d70a22 0x27f408c890d0f0a)) (q (w 0x1e8c4378a4b10da 0x2f4c08e892110ee 0x9c467809f069a 0x39bc17b405d8066) (w 0x26a402e83770ab2 0x1e140198bd3023a 0x121c43689fd10ee 0x37c26c86d70632))) (q (q (w 0x21bc52584b7056e 0x9c467834d1242 0x1763558511013e 0x18444e984231019) (w 0x107402e89db0536 0xc643b584d9090e 0x13cc21c82b701be 0x21b43d18a4b13fa)) (q (w 0x25cc490887710de 0x12dc4678e71069a 0xcc28886d70d56 0x27c01389a9128a) (w 0xa46173851c80bb 0x43c02e8a9b1289 0xcc04f834317a6 0x31c205429b804e)))) (q (q (q (w 0x25cc6ea8ae30d8e 0x1744a2812b13da 0xa52095c0270536 0xa5628886d7096e) (w 0x9c019805d128a 0x20b452581888537 0x144435584b70536 0x9c02e812b128a)) (q (w 0x17414589448257 0x21b44fe84f30872 0x4ac4ae83491242 0x12dc36b8511013e) (w 0x23ca013c0270066 0x20445e9812d0b12 0x5dc6868d1d021e 0xc04580c70a6a))) (q (q (w 0x17bc26b40339256 0x292c25b85110d56 0x14d4045892110de 0x43c688405d8006) (w 0x343402e857f17a6 0xc04580330a6a 0xa6411840339256 0xce019802680bb)) (q (w 0x257c4c38aad11b5 0x4ae31a85ca813f 0x22420c4c23b1af1 0xd1405a418f831e) (w 0x8c60c781c0816b 0x21214dc765004d 0x6f41ff849705a2 0x2160c783c90462)))))) (q (q (q (q (q (w 0x15fc042848b1779 0x63c18a88ec831f 0x32341858211042e 0x36418a88cc831f) (w 0x236a0c7c0c7031e 0x3643638d8f04c2 0x31c0c788b9130e 0x8c60ce88cc831f)) (q (w 0x1e8c52589fd0169 0x21bc43688750fca 0x25c130c92110ee 0xa1a15bc317068a) (w 0xc5616986211afa 0xa6c5b2819d12e1 0x8c415b83558066 0x1d14019829b031e))) (q (q (w 0x206215bc4ef004e 0xcbc0a2835d827e 0x31fc57b823307be 0x9821bac6c7186a) (w 0xaf46d34261868a 0xf7c19780b7020e 0x38fa1c4caf70466 0x2e40f1440b8472)) (q (w 0xf642058819016e 0xb9c5958c510422 0x10841d383888843 0x1b1c130895f06ea) (w 0x25d445c898711f2 0x13bc267818f056e 0x16242bf80330e8a 0x22d20c7c29b004e)))) (q (q (q (w 0x137446442b795ae 0xadc13089470713 0x252445a895b11ea 0x15fc019818f1296) (w 0x63e14d80270b12 0x1c8a118ce710461 0x230a130c2330476 0x8c41aa425184a2)) (q (w 0x8c60c780330536 0x31c06c8765013d 0x2dc31642b79ce2 0xb9c628873d1032) (w 0x369c1ae43558d8e 0x2bdc11982bd065e 0x33ec1ec840b06aa 0x14443558d330aaa))) (q (q (w 0xdb4137435d86ea 0xcbc40c82330172 0x8441ec862d0816 0x1b1c1738b2b18a2) (w 0xf64557437586ea 0xdd4210c3a515ee 0x38321aec35d021e 0xdd60b08233057a)) (q (w 0x31fc0f48af70c42 0x261c363895f013e 0x18846c3825c813f 0xd5438d823900c6) (w 0xd5667d86c70e7a 0xaf40b0805104a9 0x2bdc18181e90466 0x1e8c04f83551b1e))))) (q (q (q (q (w 0x27cc69988350aaa 0x261c1ae88f90232 0x39c44af82b70536 0x1b5c35582311172) (w 0x63c01980270a22 0x1d94735895a813f 0x39c44a3894900f2 0x98422f4231916a)) (q (w 0x1074310828715ca 0xb4c0b084d900a2 0x20d441687a31496 0xe2447a811913e6) (w 0x39ac44d88d703ea 0x8c414d895b189a 0x252445a8e71128e 0x1aac25b818f013e))) (q (q (w 0x9c3a285110dae 0x2e8c5de409f8066 0x299412f418f833a 0x8c610c8ccd0c36) (w 0x1d140c7c4ef031d 0x986019829b004e 0x3dc40c81331535 0x98447c84b501ce)) (q (w 0x9c2c4809f0066 0x102416283c884c3 0x29940a942b78806 0xadc162c39f071e) (w 0xd563b2895a856f 0x9844a488f5056e 0x98601980270b12 0x27a024c3cd0091)))) (q (q (q (w 0xa021aec033096a 0x27c019835d018e 0x185c113403384c2 0x354a04fc25504ba) (w 0x3743be42618a6a 0xf41174281819a 0x2aba117c8c3118a 0x1da4019435d87be)) (q (w 0x177447c4033804e 0xdfc17f44679216 0x2aa42e886810c76 0x209442788290f0a) (w 0xadc4af42ff89b2 0x11be1c488cc86ff 0x24841a48e0308cd 0x56426c8a4b10de))) (q (q (w 0xcc28886ab096e 0x56601387650b12 0x121646683891171 0x2adc6c94489915e) (w 0x11bc2a1449789b2 0x21bc49083490eca 0xc6426988af1496 0x1aac25b815907f2)) (q (w 0xcc17a85110dae 0x125a0acc0270b12 0x2c84237c8b71c92 0x1b5c35584b702b2) (w 0x56601982f50a22 0x21bc5258b5d09a5 0x56404580031242 0x15fc28886ab096e))))))) (q (q (q (q (q (q (w 0xf64441826e82b3 0x127e3b48026892f 0x380c14d876908cd 0xdfa233c0270b12) (w 0x23dc14d89710ed2 0xdfe013858908ce 0x6c00f81df16b5 0xd2c0cf81d31c26)) (q (w 0xcc28886d70d56 0x1604243847109a2 0x1e8c20680270b0a 0x21bc52588770f0a) (w 0x1b5c6c9886d13fa 0x12240cfc0330a22 0x16242438265093e 0x103401385850b02))) (q (q (w 0x77e14d837f02b2 0x162445787690909 0xcc0ef8319004e 0xdfc25b86d70a22) (w 0x1d9413241df8536 0x22dc18c819f090e 0x1b5c25b837f03be 0x16142c080330a22)) (q (w 0x5660ac840d004e 0x1fec1e78c170805 0x127c4968135125e 0xc479829b1286) (w 0x9c2bf858902b2 0x207c4fe829482b3 0x233473588b8833f 0x77e17a80df00f2)))) (q (q (q (w 0x375c461820b05fd 0x156440986210eea 0x22b4090843b0aba 0x39ac16988af118a) (w 0x233445c8485057e 0x30e46c9810f007e 0x103c21c89fd10de 0x136451d881f1496)) (q (w 0x1aac25b876903be 0xcc01385110dae 0x11bc13d829b02b2 0x1b5c35584b704f6) (w 0x9ee01982f50a22 0x185c31e86c31c69 0x359413d4295946e 0x182c1528dba85ff))) (q (q (w 0x389c4c1837f9602 0x23e42d885910b36 0x22e446d81190c42 0x7d444e4467930e) (w 0x117c028807302d2 0x107445c8a4d0696 0x14442798439081a 0x942237c4b70dae)) (q (w 0x2314090863d0876 0xafc31088af0cd6 0x1034466848505a6 0x94601f8439021e) (w 0xb94244c6371215 0x43c23782510232 0x1b5c28884f3007e 0x39ac456403f896e))))) (q (q (q (q (w 0xa5446142e5919a 0x24744624295919a 0x95a237c2290476 0x11bc24fcdd9044e) (w 0xa1c2e08add0c9a 0xa5442c82d30c42 0xd2c41888cd1172 0x144436b8bd313e6)) (q (w 0x27f401f44a385ea 0x156443b886d0f46 0x1b5c45c84671b26 0x13442aa80330a22) (w 0x2aac15f4467890e 0x2164237822f1bb2 0x193427987bf1062 0x48409282510ef6))) (q (q (w 0x15642e08423050e 0xa541698621115e 0x1b5c25b848505ca 0x43c243840d0a22) (w 0x155420e84a308ce 0xbfc01387690066 0x4860ac829b04f6 0xe244688559007d)) (q (w 0x12243d189fd1cd6 0x364c08c887710da 0x1da425184670242 0x9c28886d705fe) (w 0x155414d81590066 0x9ec24384d1083a 0x166c0318e42807f 0x16c4305845f0b22)))) (q (q (q (w 0x1da44af82d30c42 0x9ec20e8555004e 0x46447b829b12e2 0x13cc21c834b17a6) (w 0x22dc6c9886d13fa 0x1444019803f05fe 0xfe0ac84b70dae 0x1aac6c68159033d)) (q (w 0x48625b8511007e 0x18d423785b91c11 0x375c335864d1186 0xafc4628621050e) (w 0x214c42784f30872 0x207c412810f13fa 0xb4c0ef84d71466 0x1aac09087690a86))) (q (q (w 0xa6c0ac82f5004e 0x1444019803f0632 0xa1a01fc4b70dae 0x10242038c17055a) (w 0x25c43b4895f05a6 0xfe013829b007e 0x1d9449785dd1285 0x9c01f892d0ed2)) (q (w 0x71c24c80e2807f 0x36bc1d0859b0b22 0x1e446680c30aea 0x31c0c388af1172) (w 0x846f183bc8187 0x1ff46d785751066 0x3182010c3a10a6a 0xbf4243801f0b8a)))))) (q (q (q (q (q (w 0x844a1412189b2 0x30c46a8dbf0006 0xfe426b80c701c2 0x1d341908def021e) (w 0xcfc17a86d70afe 0x21bc52584b705b6 0x14c443b87e51356 0xfc01986ab0a22)) (q (w 0x8601387650ed2 0x322a061c2f50185 0x1f0457f822b14d6 0x1a1441d87750e92) (w 0x107400f836f04e6 0x136417e82fb0242 0x25c16d84b70186 0x48621c8a4b062e))) (q (q (w 0x15540908d990005 0x21bc25b81290dae 0x21dc3f289ab0f0a 0x39c401387650ed2) (w 0x14c443689fd1626 0x48c08785110d56 0xcc19f802117a6 0x247c4a14121807e)) (q (w 0x38406188d50006 0x2f4c087812109ae 0x1da43b280211ce2 0x21bc3f28a4b1356) (w 0xfc19f853110ee 0x1aac25b80270066 0x6744f040038a22 0x24f43b487651302)))) (q (q (q (w 0x8600189570006 0x8a411d85e913a9 0x2782013c6290c4e 0x60c4c0876b1c3e) (w 0x24f42bf896d13ca 0xce00189570042 0x214c50880271781 0x21bc436868513fa)) (q (w 0x278201fc6290c56 0x1ffc061c76b18fa 0x1bc45ec83311302 0x30c4c0412185ce) (w 0x30e40878c091806 0x484013885b160e 0x24f436b896d0066 0xc01089e512ae))) (q (q (w 0x272c06382968067 0x3182061cc7309b2 0x31c00e8311011e 0x30c36589ca811f) (w 0x30544c040c398e6 0x27944ab893d0ed6 0x33ba090c0030042 0x23c22f88c700a2)) (q (w 0x10f420e86211416 0xb8c2f380c30872 0x1a1442989d505b2 0x36243d18a4b13f2) (w 0x248443b886f10da 0x1b5c35584b70686 0x11ac31586250a22 0x24f44cd86290c4e))))) (q (q (q (q (w 0x844f287170066 0x255c09089e10d8e 0xa744c0408f8006 0x24f409089e1011e) (w 0xc01089e512ae 0x2c448340c38afe 0x26041a18bd3024e 0x278401089e50222)) (q (w 0x255c01980c30242 0x269a058c003127a 0x844f2808f1d06 0x203c49e812113c2) (w 0x255c05880f701ce 0xcc0618e71118e 0x1554068408f8006 0x231c090808f0e2a))) (q (q (w 0x8401980c31ce2 0x2782010c003127a 0x2eba019c76b0916 0x2604047c8c9109a) (w 0x2f9443640338066 0x23a2058c2db0a62 0x231a019c0e10066 0x292c5b684d91aca)) (q (w 0x2784640886f120e 0xd243b589e51242 0x2c44b6893d0ed2 0x1aac36b85110042) (w 0x2782061c003096e 0x16243b289070712 0x292c60c883881a3 0x27845ec802710aa)))) (q (q (q (w 0x2c44b689811952 0x2794707869d0d56 0xcc061898101a2 0x2c44b6893d0afe) (w 0x1aac36b85110042 0xfa013c003096e 0x2484378886f0efe 0x18ac3b4834913ca)) (q (w 0x2c44b6893d0c52 0x1aac36b85110042 0x9e0138003096e 0xce3b285dd13c1) (w 0x30642af83831045 0xe744748d55007f 0xcc4f2862b0c4a 0x2c44b680271302))) (q (q (w 0x24f401084b70dae 0xe00186ab0a22 0x268a010c13502ed 0x232a013c145027e) (w 0xdb2019c8eb01b2 0x8444d1826f017a 0x31fc18589f10d12 0xcc41198239166e)) (q (w 0x27ac3788bcb066e 0xc46f80b185ce 0x3465ce85fa8187 0x1ffa088c41d08bd) (w 0x1bc4198825504fe 0x23bc06c88ce8243 0x496215845c8247 0x2c0a094c9771805)))))))) (q (q (q (q (q (q (q (w 0x5661738b3d153a 0x9920c1cdc91669 0x2cdc624419f890e 0x107c03e8a5683bf) (w 0x85c094422f8aba 0x34044d141298422 0x94607b80e712ee 0x2dc0028139020d)) (q (w 0x60e173818284f7 0xcba128c2e704a1 0x96c1518c13016e 0x267430d8d9f04ae) (w 0x117a14ac2330432 0xa5457b429788a2 0xa564f489cf1cd2 0x268a14dc0730a89))) (q (q (w 0x21214ec12d0266 0x2161cc89f11506 0x246215fc6530bed 0x3ac60942e58ace) (w 0xbfe4f8830b04b6 0x188432b82bd0cd1 0x353c23e82e48633 0xef631083898b62)) (q (w 0x119e1378b1b18c5 0x12dc26c8b431411 0x6346f0830e88d7 0x9720c6c2eb01d6) (w 0xa72237c2bd046a 0xa764658a291a1a 0x12160fb8b471705 0x20a43d1811f02c5)))) (q (q (q (w 0x232c5c1834103ee 0x121e47584b70066 0x122e1698bdd0ebd 0x128e38c859b1991) (w 0x246214ec29d1535 0x128c2d844ad8b36 0x27a41d38a251c42 0x13762cd85b08947)) (q (w 0x199a14ec1570539 0x2bdc39b82bd0cb2 0xcc0fb8b4889e3 0x246228ec8cb11d6) (w 0x320c12e452d8b42 0xaf403a8621050e 0x7ec5a7453f95ee 0x150e028834113fe))) (q (q (w 0xee44f58dc51211 0xaac15385430776 0xaf412f82570452 0x1144d14543966e) (w 0x361c075825f04ae 0x150c521830b13e2 0x86430b8a751196 0x1e8458381d28a8b)) (q (w 0x16ee3ef87e31496 0x174631e86170bad 0x9ba2f3c64904dd 0x17cc33045ef9682) (w 0x13412d84510922 0xa2c310847d086e 0x1d40c380071416 0x2a3a2f9c5c10e4a))))) (q (q (q (q (w 0x188e03a828b0c42 0x39c07b86259346 0x133c3b389eb0be6 0x144c465829d09de) (w 0x11442488cca8be7 0x188423e8437009a 0x1c940c38a0b0516 0x20ac27e41878b82)) (q (w 0x107421c857f09b6 0x12dc505828b1b42 0x2c7226dc0c700ea 0x11dc2d444fd8c22) (w 0x16b421b84a70c5b 0x10da31dca0b0516 0x18ee505863b0ae2 0x19d65058e83086d))) (q (q (w 0x2bdc5218be90bdd 0x17be12d825f0542 0x1a0610c80750c36 0x10541378c131561) (w 0x176c5a082eb005e 0x290c1858be9061a 0x2072017c61b0432 0x17c40d471580be)) (q (w 0x2cdc185472d80d2 0x13c124474181e6 0x2ec45538bcc8e93 0x21442e7476d8d6a) (w 0x8642f745cf8d6a 0x5941548ab48bdf 0x47c3d08b0702c6 0x37dc41a42a98682)))) (q (q (q (w 0xd040fb846a8eff 0x8b4193478b81b2 0x18c27e4327887a 0xba4108826e89fb) (w 0x2cdc3c8c30f0616 0xaa43f181128f27 0x10523d4c3410efa 0x10220aec15d1516)) (q (w 0x3a3e0c153050a 0x23723e5c5670ae6 0x108c55484d90032 0x11c43c682810f52) (w 0x16e435a855b1002 0x12dc289811f064e 0x246432c82868503 0x1c643218d8704de))) (q (q (w 0x2b7439e84fb0e36 0x15d4251478d8c42 0x1043f1831c8fcf 0x7dc63882a90f52) (w 0x134423882650f1e 0x144c25b841f0846 0x18e457a4265823e 0x27e426c85c901ba)) (q (w 0x20d441687e51496 0xc9c140843b156a 0x1ad408f8513096e 0xef2154c5b90aae) (w 0xe43c443bd8b3a 0x1f940b2831d0226 0x36c441a879b03f6 0x47c2898de51b3a)))))) (q (q (q (q (q (w 0x159c32a89188f53 0x1fa62d88d4f0ebe 0x26123f6cb851859 0x9446b047f38ece) (w 0xa2c3118e768ff7 0x2c44c68beb04ee 0x27ac37882510252 0xc27783ed0ece)) (q (w 0x4a65b289848163 0x18ea058c0030162 0xa5414e8a290b82 0x2c44f48dd50ff6) (w 0x13bc267896f1196 0x286409b40b18006 0x14dc53d41378d82 0x2c609b80b084a3))) (q (q (w 0xcc402183db1b69 0xb9c3438309066a 0x77c3ff41378472 0x1bc40efc33107c2) (w 0x3f44d18239026e 0x1d9c4f580c301d6 0x157c475808f130a 0x4a209bc2e70006)) (q (w 0x8e44d141298ece 0xc1c07580fd05fe 0xbfe00180c30612 0x15fc0288ad517bd) (w 0xc1e25b8b951696 0x43c08c8a491211 0xc1c2bf8c948c47 0x23ac01981f7172a)))) (q (q (q (w 0x9dc670862105fe 0x30544c286b10d16 0xb9c4f5862302ae 0x8e40ef42ff8006) (w 0x30c07580fd1346 0xc4f586f105ce 0x2e542bf8e608187 0x2d2c0288c3f19c2)) (q (w 0x30c475803303ee 0x30544c2862305fe 0x1ac409b812913d6 0xb9c0018157096e) (w 0x4a61d3878c8187 0x1cf408380b71529 0x4de1738c7f18a2 0x43c08c84211211))) (q (q (w 0x16e4499879c83bf 0x14431a89d702c2 0x9743358653040a 0x1ad4310828704ae) (w 0x361c11981df052a 0x7dc09b839315ee 0x33ec09488eb0066 0x27a45128157099e)) (q (w 0x39ac09b41298006 0x261209bc39b1862 0x55c26781370252 0x4a600189e9144a) (w 0x1cec42785b90255 0xa4454a882513ae 0x41c35a80b709ae 0x31444e782050422))))) (q (q (q (q (w 0x133c7348c7f1656 0x2464278803305ce 0x15542ba85650ae2 0x30c51289e90252) (w 0x55c00184b712de 0x2a6a058c0b10e06 0x25bc4658d0d12ee 0x1c143758a468187)) (q (w 0x143c28980c30d82 0x134a058c0030162 0x24242af81271752 0xa74475841d0872) (w 0x12dc53a8a0b0516 0x1ea2061c6b10dc6 0xa0421184d10b0e 0x25c37185570552))) (q (q (w 0x4a61dc8341062e 0x4ae08f83050a85 0x10e455a8a41144d 0x19340628c1308be) (w 0x232c371875903ae 0x172c31c8770826f 0x367441a884b0fca 0xd4409b857f13e6)) (q (w 0x173c18c841d04de 0x1dd418582050422 0x19dc06380cd01ba 0x12dc2dc83270252) (w 0x273c35880970dc6 0x5441a0811f0c42 0xee446581f1062e 0x13bc39283bd1212)))) (q (q (q (w 0xc061848713e2 0xd942b988fa8253 0x2c643308db11b0e 0x193c2bf82870eb6) (w 0x4ac09489d71b12 0xd041de890903e2 0x188406188cb090e 0x1a24346868f0d96)) (q (w 0x1d9c4f587250d0e 0x10e408841298006 0x3f4410846b1826 0xc643c980c701d6) (w 0x15141de890903e2 0x232c243811f0682 0x2c409486210186 0x1d9c4f587250d62))) (q (q (w 0x85c0c341298006 0x133c4e784db0be6 0x157c28786b109de 0x144c4658a7511d6) (w 0x17f449486248257 0x2424093812b0432 0x4a428988cb053a 0x1b8c18b876713d6)) (q (w 0x2422094c0030162 0x27aa095c9851746 0x47c5ca8589182a 0x1b8c06188cb0066) (w 0x202c475855f0d62 0x282c568828a8187 0x143c28988cb026f 0x261409580c302a3))))))) (q (q (q (q (q (q (w 0x30e00180b10252 0x1744034805f0835 0x8642fe86170bde 0x1e34209876c8253) (w 0x4a420e89cf0a7e 0x4ae00184b71416 0x1e2c2ac858504c9 0x128c47581f71b72)) (q (w 0xc5c04b86e30aaa 0xeec35a88cb0682 0x61c3f3851c830f 0xd0408f89e9096e) (w 0x1e320c3c6b51196 0x27a451283a70aea 0x9943a68c6683af 0x1e2c2ac855d0846))) (q (q (w 0x1b8c25b86b50a3a 0x128408f8317012e 0x27f43ee8db918e2 0xd040198a090f36) (w 0xa0646588eb03ee 0xa561c98d870cd5 0xa044e7802f0c7a 0x2894310812b03ae)) (q (w 0x221a017c00313d2 0x19d431d4007800e 0x282c094829d000e 0xbc28785131196) (w 0x289418b84ef099e 0x2732017c00313d2 0x6744c241298cb6 0x2c406189e9005e)))) (q (q (q (w 0x15cc172402f8006 0x2c41ee8e7c8163 0x18842ce85b10fd2 0x195c15e8bee8187) (w 0x18fc21485d88257 0x163c2cc89188503 0x4ac57b8be08553 0x169c29642e58e2e)) (q (w 0x974153875e85ff 0xe4c57b8d870cae 0xf746c3430590c2 0xbe381802e860f) (w 0x256218cc1f51691 0x19a2193c0030e06 0xc9a1dec38d0cae 0x1114006402f805e))) (q (q (w 0x15942b88e52864f 0x100c32483c888d7 0xec6f844878e76 0x5946f284f90b0a) (w 0x128e25b879d105a 0x128c6f28e1d1c21 0x10c42ec44a3896e 0x117a268c61b0436)) (q (w 0x209c0e944db8852 0x1f443ec89fd0f42 0x592296c74303a7 0x7c00c8ac10f3a) (w 0x14b608f852c8a7f 0x150e34386930bb5 0x1516099812d1039 0x9222d3cb9d082d))))) (q (q (q (q (w 0x1f946f745cf8542 0x156c2ab8a728bdf 0x2cc42e284d88be7 0x17f63b389e88b8b) (w 0x432311ca29026d 0x188c465410d8d72 0x27aa312c0030c47 0x1c1600186498ece)) (q (w 0x27f417d8d971421 0x1e743cd8555153e 0x24240f881631692 0x12dc24288eb0186) (w 0xd1c06f83790d72 0xfc31a866a890b 0x3094475870d0592 0x16741f180c3172e))) (q (q (w 0x4644b789090de2 0x12dc3108485023e 0xc382802f0d72 0xc4c2862513d2) (w 0x1c1605885b4890b 0x25bc6a581e91401 0x101c38588eb0762 0x2d223b6c2d3073a)) (q (w 0x1e4e2af877183d2 0x242408c84ef0ed9 0x1ea61b787428edb 0xb4c1da8c7712de) (w 0x1a142e289ce8fd3 0x20b431f87851496 0x166c6f28919106a 0x1ae425b857f0b22)))) (q (q (q (w 0x171608f82db01be 0x34cc414874d0bdd 0x17142d8855509ae 0x37c1da896f023e) (w 0x27ac3878a9705a6 0x1d4a1dac4b70d72 0x3794583888d06d6 0xed448481190b12)) (q (w 0xb4c54b89eb0e1e 0x1f644138c1886d7 0x12dc06187e911d6 0x19ac143864d06d6) (w 0x25ba061c62105a6 0x1db21dac57f1c1e 0x19ac326836b0186 0x27a431082d3050e))) (q (q (w 0xbc31284850006 0x30e381800302a2 0x2d220a8c1f102c5 0x10e422f436b823e) (w 0x1ae4296448580a2 0xee4500452d81be 0x15fc69745c583e2 0x10f421d8dc28bdf)) (q (w 0x10e420e8a388edb 0x135c00f85608fd3 0x292c6db82fd09b2 0x12dc19087df153e) (w 0x27ca17ec2db0d72 0x395c0b24561922e 0x1fee08e879d105a 0x20062ba8a290b5d)))))) (q (q (q (q (q (w 0x20362b285711231 0xadc3938b931211 0x159448c480f930a 0x28a441985af1a0e) (w 0x20ae1f883209047 0x23aa41cca291065 0x164448c48019002 0x1914137483b9a0e)) (q (w 0x19741f28b529097 0xee417e43e58dda 0xbf619d86e30b06 0x1b0c51b86990ba1) (w 0x208c41c883a909b 0x7fc6db48239452 0x15542ba88eb01c2 0x43c58541ff8d72))) (q (q (w 0x2c046c389969073 0xdfc550483b872a 0x16c42c886211232 0x30c1bfc57509ba) (w 0x16246f4484f8006 0x161c0cf48518db6 0x1a2c515485b8b06 0xbec308899106de)) (q (w 0x13d45088ce10872 0x21444f5885b1bd2 0x2a7c52589fd09b2 0x58c5a4879d0f36) (w 0x213c484811903e2 0x1ae425b81a70aea 0x37c4d080c30e4a 0xc0178625068e)))) (q (q (q (w 0x1f1c15983fa90c3 0x1fe4138873f06ae 0x1ae43ce87a1153e 0x7dc1bb834701be) (w 0x5a40298e128567 0x11c43e682b302c6 0x37c35c84b7045e 0x16140fb8377068e)) (q (w 0x34dc0f0422f8b02 0x43c41480950f5e 0x15c428e84d71232 0x229c2d885550aca) (w 0x1ae425b857f045e 0xd1c06f81571342 0x78647581f706ee 0xf6437a823b0671))) (q (q (w 0x18846dd8add0cbe 0x190c27d8ad30756 0x16c426e85911232 0x2b741ec422f9c32) (w 0x6bc0bf862103c6 0x2464414859b0f5e 0x15542b2857109ae 0x43c47584b7045e)) (q (w 0x27ac0f1c1e1141a 0x1ae417a8e19152e 0xd1c1f680df0186 0x23ac0fb802f06ee) (w 0x8be312800310c2 0x3694308868b1321 0x1db462f89d707c2 0x284427c857f0872))))) (q (q (q (q (w 0x33c6db84230cf2 0x1bc454f8ac113fa 0x15542ae85590e2e 0x14744f5879d0f36) (w 0x242408c88511aa2 0x21844758377045e 0x268406186b9096e 0xd1c06f81570006)) (q (w 0x9ba067c02f0c4a 0xce435082ed057e 0x25ba117c6f507b2 0x2842067c003019e) (w 0xdbc17d84d910b6 0x28ac54f8a4b13fa 0x2d244f5879d0f36 0x4640f8885102c6))) (q (q (w 0x69c2ba884f1212 0x268439286b9096e 0xbc312834701be 0x30c06789cf0d86) (w 0x1f3c21242b38006 0xbdc4098ac10a7e 0x58c0e9855d0f3a 0x268435c84b70a3a)) (q (w 0xddc1a380df02ae 0x26620e9c8eb03ee 0xd5e4e783ed05ea 0xbc06782b30186) (w 0x1dd43d3453f8006 0x6cc0d780150316 0x20a43d187af02d2 0x15540ff84d705ba)))) (q (q (q (w 0x74c08a811d0a7e 0x1ae425b85850b02 0x33c1a380df1342 0x23ac0fb802f06ee) (w 0x2a5c0e486250566 0x25bc0618e1913d6 0x9d42ef41d38006 0x5a417b81b30032)) (q (w 0x20a43d187850f5e 0x4741ab855509ae 0x2a5c0e98a0d022a 0x30c35c84b71c32) (w 0x25bc1a380df1342 0x7dc0178377019e 0x189400182b311d6 0x36946918a108033))) (q (q (w 0x2a7c4fe83ab1b6e 0x1e6c38b86f11456 0x58c4f585550f3a 0x242408c88510a3a) (w 0xacc47581f70032 0x55c35c82f5096e 0x18941a383ed01be 0x273c361896f005e)) (q (w 0x660618003019e 0xfbc41a87850e85 0x37c6d88de50ac2 0x47c16d86e3068e) (w 0x36dc3e98ac4819f 0x74e16d834703ee 0xd1c25b81ff1b2d 0x64067c0cf05b6))))))))) (q (q (q (q (q (q (q (q (w 0xbc31280030186 0x261462780c28033 0x2c5213ac0030032 0x1d0c16882b38762) (w 0x1f943c288a71bde 0x135c475882903ea 0x365c2aa85751692 0x47c06f86b9096e)) (q (w 0x9cc0da42dd867a 0x2cc414c81ab06a6 0x1f943c283230e86 0x37945ca8561106a) (w 0x47c19e82dd1b62 0x9d44b78d4b05b6 0x30c39286b909de 0x2614017862501be))) (q (q (w 0x15a061c0030032 0x334a02bc2d30c8a 0x58c5a4879d033e 0x6ae38180c2833f) (w 0x56a0dac79b02c5 0x54213ac5650ae2 0x38447741518232 0xd5e2bd856886a7)) (q (w 0x1ea21d5c3c90805 0x155441a873d0f0a 0x1ae425b8b9509ee 0x128a1f7c6e301be) (w 0x108c3ee89fd0e9e 0x4343e88a9f083e 0x37c35c84b70e86 0x4362c082db0dc6)))) (q (q (q (w 0x100e38184591165 0x24aa101c3a10405 0x14e4591441f8736 0x128e05b83348847) (w 0x28229cc77f13e5 0x1aec6a2453f8aca 0x16240f48a0c8ab3 0x1cf22aec6db0232)) (q (w 0x14cc4198d070a7e 0x22c2dc810d06de 0x47c1f7858911e6 0xdbc243410d8d76) (w 0x23cc08689390a5a 0x24ec08f83ef0b12 0x1c0c35d808b125a 0x1b9c34886db0806))) (q (q (w 0x4362ac86eb012e 0x15822b4c39b1699 0x23ca2bdc5890782 0x235406384870aba) (w 0xe6c56582f30ad2 0x1a5c086892b0116 0x1c0c35d85590d22 0x1ddc5ba410d8806)) (q (w 0x1aec10142f38662 0x24b416c8bf68407 0xdbc60b874305f6 0x1ae426b85551456) (w 0x292c54f86bb096e 0x22c0f481630f3a 0x46410188d501b2 0x1c5c3728d5d11e6))))) (q (q (q (q (w 0x24ac5bf8c52890f 0x1c0c0868945090e 0x1c644c1410d8806 0x1c0c086892e8807) (w 0x17a418d8752821b 0x20b442a888909ee 0x42e35c810a8637 0x135c2aa85330b5d)) (q (w 0x2f9418d881f0afe 0x1ae416d810b01c2 0x18a4313862b096e 0x6742e98c528637) (w 0x20ba243c39b0a6e 0xeac48385890782 0xa2424388c7023e 0x255c1cd893f0e76))) (q (q (w 0x25b410188e90636 0x1b9c37589e513aa 0x156434886d10dca 0x43431586271302) (w 0x19442fc410d8d76 0xc6e32283ca8407 0xd5c4c187190e79 0x2cc42e384d8890f)) (q (w 0x20d441687851496 0x1ae425b811f13e6 0x1f4c0b2455981be 0x15a6169866a82cb) (w 0x19a2086c7e10219 0x194433045818ca2 0x174e2a389188b0b 0x15ee16d81270af5)))) (q (q (q (w 0x43400180c31281 0x21a418d86628bbf 0x20d218dc86b0c9e 0x27cc0708ac71886) (w 0x49c475836f182e 0xb4c4848ae70812 0xb6c4a082b7101e 0x1ae42ff85dd12de)) (q (w 0x27aa2f4c6db021a 0x177c2ff85e90636 0x189608689d70bd3 0x176e21882210bb5) (w 0x189e4ac819d1281 0x22ba312c10d0c4a 0x22dc1e4833f0af6 0x10242ee8407073e))) (q (q (w 0xcfc2bd46298dae 0x18a616986288c57 0x22ca315c6d70c55 0x233a314c6250c52) (w 0x17fc46286290636 0x15d446a46298bbe 0x240c47883c88d77 0x1b963cf866a8da3)) (q (w 0x24b2373c5ff0cd1 0xeac2ee88f30c56 0x1b0c3d943ab859a 0x18941d584088e77) (w 0x1e7c32986e68757 0xeac1c78c170e7f 0x18f411343ab8bbe 0x194c12b8dd90cc6)))))) (q (q (q (q (q (w 0xe7c1c78c17165e 0x198e17a82d314d6 0x9723a7c2ed1af1 0x198c1d5477594ca) (w 0x1b921d5c5df0bfe 0x25aa331c63d124e 0xadc482862b189e 0xade31283ab1276)) (q (w 0xeae2ff831b1289 0xcfc16d81270ac1 0x1b9632e85f68c4b 0x2994597807504b9) (w 0x29ac1cf838f0eff 0x24ea3d3c5ff0756 0xadc3d389db0e4e 0x102215bc5df0c52))) (q (q (w 0x24ac3638b9b0f3e 0xadc2ef85ff0cc6 0x29ac204c2b7083e 0x22d403a8774883f) (w 0xe7c1c7839b165e 0x177c2ff8409083e 0x67449d4409856e 0xade15b840912aa)) (q (w 0x3522204c3ab1275 0x24f220fc4310436 0x24f22efc2b714d6 0x177c1cf838f0efe) (w 0xc2ff89d5118e 0xade08682b713ba 0x4342efc6231281 0x18a633189388c47)))) (q (q (q (w 0x18a23bfc6631205 0x180400185ff14d6 0x1e9e15b86230006 0x1ea603a8ab90ee9) (w 0x22cc4618a651bad 0x24e23d9c0030bfe 0x1e7c3d487c79ba6 0xe3c60b80030bfe)) (q (w 0x18043d3838f0f66 0x1ece15b86230006 0x230c60b8a651509 0x1f361c788b3119e) (w 0x1ea449c8a851289 0xc30085ff0f3e 0x1ecc3e6838f182e 0xc30085ff0f4e))) (q (q (w 0x2c1215bc2b70c46 0x29bc5f085550d32 0x2502311c6c30c7a 0xc6a3d3c10d14d6) (w 0x313c4b747a98c1a 0x275c4ee85e88f67 0x17a60868627021a 0x198a313c6c3139d)) (q (w 0xeb419146638c2a 0x1221d6c6730cde 0xcf43d9466f9862 0xfbc2ac86268ce7) (w 0x30c16e83ef823e 0xb1448442dd93ba 0x23ac15b8b250aba 0xb16086839b0742))))) (q (q (q (q (w 0x277406183ef0f65 0xfbc16e83b487df 0xadc16289eb0e2e 0x19cc086839b12b2) (w 0xadc2f486df1282 0x4343d3839b12b2 0xb763318968858b 0xed6207840d1475)) (q (w 0xc662aa83190d75 0x28438d854d06d9 0x101422182d90f3e 0x171c024845f167e) (w 0x13643228643083a 0x1e1452584fb0b62 0x20d4416855500a2 0x12dc61c8a330a72))) (q (q (w 0x37c1a585ff0d56 0x156449686011276 0x13ca1f7c6d70006 0x207c24e89fd1ae2) (w 0x15542b884d70142 0x190c050440d896e 0x103427d84dd0a73 0x8bc12188110026)) (q (w 0xbb41b681970332 0x10143cf82cd0e36 0x45408c88f3079e 0x24b41f7810f023a) (w 0x18a430085591276 0xc2ff86ab0dae 0xa1a08ac0df076a 0xec42e38b3f198e)))) (q (q (q (w 0x292c446840509b2 0x20d44168b070f0a 0xd2c35584b71872 0x1b5c00182d301be) (w 0x101456e83c8823b 0xed616988f7032f 0x4641da80570cd5 0x156416985ff023a)) (q (w 0x101208ec6d70006 0x15c16e862b0da2 0xc2ff86630cd6 0x45608a811d05a6) (w 0x10141d88bbb0ac1 0x47c61c8b07111a 0x15c3268947068a 0x24ac169866b050e))) (q (q (w 0xc2ff86d7022a 0x1aec62a8cb2822b 0x47606380d911aa 0x13ec22187190a71) (w 0x155420e87971512 0x33bc51984d900a2 0x20d441687a31496 0x1aac25b811f1872)) (q (w 0xb745b2892c85bb 0x198c300893b023a 0x45400185ff0c52 0x180449d411594d6) (w 0x17fc31483ab05bb 0x255418d895c8757 0x25cc3d4896a8637 0xc53583aa87df))))))) (q (q (q (q (q (q (w 0x23ca08ac1150757 0x170c342440d9766 0x1d1c6f78adf0fbe 0xb6c08f86d70e9a) (w 0x14e63558003096e 0xa1c2d8865108d5 0x1034169853912aa 0x4542bf8ad70b12)) (q (w 0x29da206c0030c02 0x1f43a6874b053e 0x8a404481af04f2 0x17e4258817f035a) (w 0x110c328836d0f5e 0x1c6c1768829104a 0x135c0fa80a106a2 0x1aec2b282b10f3e))) (q (q (w 0x226420285550ae2 0x23cc64d83cf0b62 0x24f4498893b125a 0xc2ff86ab096e) (w 0xed20d6c5890afe 0x180420681ad179e 0x2b5c2c480030bfe 0x65a13cc1150afe)) (q (w 0x65e314877f05a6 0x326c2d883191131 0x17fc35588f3023a 0x12dc1a2811f14d6) (w 0xc2e085890afe 0x47608e81ac853f 0xb4c1da866f0801 0x180413c829f023a)))) (q (q (q (w 0xc2ff81970b82 0xb141d581150b12 0x1cfc49d4115856e 0x194c143411d8c02) (w 0x15640d6c955032f 0x9e600186010dae 0x127a14fc19712d5 0x9e414f43198466)) (q (w 0x17fc2e083190c02 0x14e40d642798006 0x9e40018601053e 0x170408e8a650632) (w 0x47659280030bfe 0xc2ff879f0f8d 0x1eb418c8968835b 0x272c296895284f3))) (q (q (w 0x1eb414fc317012e 0x17fc13c86d7068a 0x4740d68a650006 0xe3c1cf836f182e) (w 0xc6a08ec39b0742 0x2d20d6c6010bfe 0x27f45f287a1104e 0x1d0c3e887d90fba)) (q (w 0x1aac36b84b705b6 0x25c0d683ef016b 0x18042048a650632 0x6b600185ff0b82) (w 0x2d4495812b12b9 0xc5c1a28097053e 0x2c9460b81ad0dae 0xe7c1c7839b0742))))) (q (q (q (q (w 0x195c072431986de 0xd464a2892d0637 0xc641a88a6504f1 0xc2ff8c17035a) (w 0x2c941c7839f06de 0x45408e839b0742 0x1e7a08ac2b7058a 0x25c05a411d924e)) (q (w 0x4da05ac0df062e 0x22e449781378a6a 0x361c3d641ad822a 0x156213cc97d124e) (w 0x37c00186d70a72 0x1cf43218402856f 0x28cc2aa84fb09ba 0xc2ff822f021e))) (q (q (w 0xb160868115130a 0x2a846618443090d 0x23e42ae88db1942 0x261400185ff058a) (w 0xb1608a86f5021a 0x260c0cd8199029d 0xec4321833906da 0x19f42aa875309f6)) (q (w 0x292c4468b3f09ae 0x20d44168b070f0a 0x9bc51d84f30b8e 0x193432884390896) (w 0x1a3c2fb85fb057e 0x13bc16286890d16 0x17fc35586d7096e 0x1bd406f834b02ae)))) (q (q (q (w 0x257c001860112fe 0x43408a8985056e 0x80e22182028337 0xb162b285711305) (w 0x66c2bf82030b62 0x25fc15b8b5115ba 0x24bc4a485ff0c02 0x45408689850006)) (q (w 0x4544978279035a 0x9e62e382f68337 0x20d441687851582 0x46411788f8856f) (w 0x154c4c14319821e 0x9bc39c835f0c86 0x29e434c868b0d3e 0x30e421c857f1322))) (q (q (w 0x2b7415b831909f2 0x2d4437a8203058a 0xd2c06f80b512be 0x12dc300897f035a) (w 0x24bc4a485ff0dae 0xdbc08689850006 0x79a18cc1150336 0x12bc47c8b49021e)) (q (w 0xb142ae81f50956 0xd7c51b88db0aaa 0x227438d839506b6 0x1eb416a8d870cc2) (w 0x17fc35584b70c7a 0x43408a89850006 0x25f40d6834b01be 0x261449789490632)))))) (q (q (q (q (q (w 0x66e0cd8115021a 0x257a0d6c6d70c49 0x3a0447c81ad187e 0x21a42bf8dbb0762) (w 0x25242ff8d890c9e 0x1d40cd89890e2e 0x2614001892f1172 0xd5a162c115021a)) (q (w 0xcfc16543199076 0x2c2c1428bb88673 0x1e1419c895f10fa 0x236c07084d71052) (w 0x1554268836f0632 0x25f464e863d17c2 0x1d4162897f0c02 0x1aac39284b71172))) (q (q (w 0x1c5c49789490bfe 0x2614001819b1312 0x76a162c115021a 0x257c07281db8c8a) (w 0x3624327857f0ab2 0x252436b860112fe 0x66c4c48717125e 0x45408689850006)) (q (w 0x3a046bf4351858a 0xa043d18dc111f2 0x81405a88db1052 0x31ec1b7831909ae) (w 0x1b0c31e8be10aaa 0x37c1a8897d193a 0x1c9425b82c50696 0x24bc4a485ff0d56)))) (q (q (q (w 0xc0cd89890e2e 0x66e08a810d130a 0x1bb41378b2f0dc9 0x2a6420989f6858b) (w 0x39c40c844b1592 0x1d4517879101ee 0xc6649786c71172 0x19a411b824b070d)) (q (w 0x2a844c186510406 0xd4606c88db196e 0x361c2c0860b1305 0x1dca1abc7190e36) (w 0x201c08984370026 0x128421f874d0f2e 0x1fec51980510872 0xd1408f8cef156a))) (q (q (w 0x1e8c3f286d7099e 0x292c40f89fd1052 0x44e35584b709ae 0x121c05b827b08fd) (w 0x80c19a8c511306 0x2d441738c7f0dea 0x1cf42aa811312be 0x25d4267831906a2)) (q (w 0xd5c73f85c10d8e 0x17fc497860112fe 0x4344c280030336 0xaf41434113822a) (w 0x2bdc1cac653070f 0x25fc497819b0226 0x4344c280030c02 0x15545194113822a))))) (q (q (q (q (w 0x1b1c18c873d06a2 0xc2ff892f06ae 0xc641c38af68633 0x39447c895f024e) (w 0x3624327857f1d02 0x39fc089898918fa 0x1804497897f06ae 0x261400185ff0b82)) (q (w 0x44e0cd810d022a 0x175c34c829517c1 0x25f431e892f0432 0x261400185ff0226) (w 0x66c363810d022a 0x193c32889e6821b 0x45632780e48227 0xc6a0cdc6511b05))) (q (q (w 0x198214acb010752 0x174c3ae43198cb2 0x190c07287ff0caa 0x1c5c52e873d0c8a) (w 0x20cc29f431b8de2 0x1c6c65a826e86a3 0xa5403c43578d32 0x18146944387919e)) (q (w 0xea638d85e6873f 0xda21d5cb0909ed 0x13ea1b4c79d0cf2 0xea6580873d0752) (w 0x1ae46f4836902a1 0xea62ba83a886d3 0x208c70c80cf12dd 0xac24943b5821a)))) (q (q (q (w 0xfbe28f8b888057 0xa02201c2e71b99 0x183410142818c2a 0x10263718d208407) (w 0x1742206c6ad0a61 0x1b2c2ed44138d86 0xce635683388897 0x66a243c6f51969)) (q (w 0x104462c419b8c1a 0x68e2d281a28823 0x33ba249c4bd1ad9 0x1adc0b6449f8a2a) (w 0x119e59b846682db 0x36c21d4c6c30751 0x1b8c5d244bd8a26 0x13ce1738e3289bb))) (q (q (w 0x57201fc6b3007d 0x103c3b6415d8d96 0x14c608b85c48a5b 0x15ea29cc5130ab9) (w 0x1b841d6453f8db6 0x15363d686fa875b 0x37a22aec5131419 0x1b8c700457b8a26)) (q (w 0x171e06b8e5c8b8b 0x15822e8c075147d 0x1ad464445618dc6 0x176e36f8e1c8ba7) (w 0x18ea2f3c6b918f5 0x104468d45e98a6a 0x103e20787208823 0x171a29cc0d90a71)))))))) (q (q (q (q (q (w 0x1ac420845c78a2a 0x155435a8b488823 0xf761ee8bd48c4b 0x349a313c5ff0355) (w 0x1c6c42546298e06 0x19a2315c73d09f6 0x9d4230463b8cb2 0x15944f342758f06)) (q (w 0x19be6be86608cc7 0x157420f81e1139d 0x23ac087802703ee 0x2144484837f045e) (w 0x2b741a38a9713d6 0x25bc11d80190bfe 0x144c4ee810d019e 0x2b7408a86291196))) (q (q (w 0x33c4b780190bfe 0x232c28989dd021a 0x1ae40f141158c52 0x2774067896f07da) (w 0x23ac1bb81f719c2 0xd1c428890906fe 0x232c289810d1a4e 0x79a0f1c62912b2)) (q (w 0x12bc255892706be 0x19846c38919004e 0x1eb42b2857109a2 0x78c4e789990c7a) (w 0x2144484837f07b2 0x17fc56e834707da 0x434067896f0032 0x232c2898d2713ba)))) (q (q (q (w 0xda20f1c62912b2 0x3094484836f0afe 0x1bc41da831b0ffe 0xd1c08a81e313d6) (w 0x25bc00c85ff15ba 0x349c4ee810d019e 0x18a44ac88cb0a26 0x43c0fb855c822b)) (q (w 0xdfc11781e111d6 0x2a5c4f588511212 0x17fc1a3823b04ee 0x434067896f0032) (w 0x18a4465851313ba 0x24242bf857a83c3 0x27ac1da87ff184a 0x273c0f08ce103c6))) (q (q (w 0x454343868b0d86 0xd1c56e80cf12de 0x277408680190bfe 0x256446585131a4e) (w 0x164425640cf8c52 0x349c70180ce822b 0x132c183875e83c3 0x366406741e38caa)) (q (w 0x256416d833b03fe 0x7844b7810d096e 0x1fa450541e18c52 0x1ae40ffc4b70516) (w 0x2a5c69380cf12b2 0x78448489eb0b12 0xcec2b043078c52 0xcee16d83b9024e))))) (q (q (q (w 0x2b74228804d1615 0x1e0c03a828b187e 0x25bc2ff83698de2 0xddc2bf880086ff) (w 0xc1c1bf8c410676 0x1ae400c81571212 0x256469380cf03c2 0x43431489dd09de)) (q (w 0x78639287e6819f 0x31445ea8881020d 0x77c54a8aaf18fe 0x232c17386c7021e) (w 0x1e8c1ba8af683bf 0x13dc2aa88350f1a 0x1b1c31484b7172a 0x2422183c621019e))) (q (q (w 0xc1c08c81df07b2 0x349c31081d715ba 0x2a5c06784cf0e4a 0x18a446586b512de) (w 0x24240f088ea83af 0x77e46581f103ee 0x8cc15e8dd9004d 0x2f52183caf70842)) (q (w 0x2a5455780b906da 0x31fc6288ba1020e 0x2b741ec840b060e 0x24240f08d270c42) (w 0x133c0ef81d70b12 0xb9c4f586c7021a 0x2e6067862912de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(3,65289890352962715876794501),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(12,614069340512605500804619214913),(16,972878135497531540),(19,9150409306713055330424),(20,98967322140813),(21,108313439338637),(23,6235476935654773530676),(25,9150287705672744869909),(30,13208413748962577801223),(31,309521886043736398337828888605),(36,106115691372716),(37,118758464233607),(43,9335119960524209971369),(46,1324114369768120326),(51,972894630789128325),(56,1148556458410868766),(59,819738703185846329),(60,810733705034899477),(61,38365811920806453636391324482660539411576364630033),(66,7121258456903845126292),(69,1376313),(71,106115154387101),(75,1491011),(76,1148557009240957109),(77,102763306898245296610058265),(79,54408155911284314405404804),(80,119860593524904),(81,9408663735840825065607),(82,6494042135699504857224),(85,7527064310176384426126),(88,1117014217448464504),(89,8412526029114077519893),(90,36573216159650315363590169),(92,42208120692170846281295842754049785876),(96,8117436686676624883860),(97,74959636293042663672438869),(103,76471199458972170373996564),(104,609136625549358419929361334407),(105,9408965512753543741599),(113,981897982155882520),(114,1148557009173799084),(120,761194658957279365),(127,8449599696438547423365),(132,9076798002144061571207),(133,1032478869355378396349382189109),(134,1139459090075525184),(136,127556637491269),(137,1076487319165960318),(138,1117015316825890936),(141,28317776302989068642133190450579977017154502541316),(142,1139536612759666865),(144,631406548532830796058300022920),(145,9371648634557662142485),(146,972890232742543493),(148,1148557008704356559),(149,140203101905065),(155,1384601),(163,14429708423),(168,693273021577870709375000322068),(169,106114684649631),(170,3547457),(172,76775866442592144233513108),(173,981897982156128310),(174,8449424030210194456708),(175,127241508693904909555367944),(178,93392766444402401131790344),(181,138549740380225),(182,93091014645394101443641389),(186,16980582615),(193,9076667382909313130665),(194,703177750965524787600768081940),(195,185592166912117190847375483855570168922582484139909175),(196,1040435979809603753),(198,6936791010669057196179),(199,76773910803985854089650263),(202,9224371956933029240979),(203,127005405601961),(205,135255434215631),(206,139101174407337),(207,760204599458177231376541656833199129788804152013508231188),(209,1148557007630278815),(213,6235476935654840655957),(214,2454404321368815920620022624854047),(218,124522606299482950872514580),(219,8560316189677756973254),(220,140201625632927),(221,140202632405182),(223,923324245609709713),(232,8191327264457945718919),(233,26297272815874931079487513),(236,1802453),(237,1148557008703955113),(238,140202632265839),(239,76473708490920958729134113),(241,9408884434765104881823),(245,1040432131183132807),(254,136905573720233),(255,3428106068336745374654615192772628),(256,16980287641),(257,15503843494),(262,7221260810945623479514783197593604),(263,1315106069726666756),(265,8560081978854747472005),(270,99517413433477),(274,2072789),(279,70126220757663846895968406),(280,1031430429688012936),(287,855784546259615879),(294,6678405983748827086872),(296,136901480063129),(304,12282175623),(306,6227608338726719644681830589884530077423596747524917021827097),(307,5608377720133963186200),(311,12483674284),(312,93091014645394101443600404),(314,9408979023552895696950),(315,1148544913740587177),(316,762602802229112217606421913620),(317,7822243731756700311687),(320,15369609380),(323,15973351593),(325,13288939673),(328,1040432131384615062),(329,108203214755541699464142895),(330,1148557005885464733),(331,70126184003805981636100230),(333,11342758033),(334,9150400305011895771256),(335,310367428655372987124070311547009132584985),(340,1148554259388268664),(345,106114683756605),(347,6957126491989396840336952983461908),(351,9076843046387410395302),(354,77077581330138582339649705),(357,93091568025198314727579668),(359,95117487751308),(366,1035920281392980069),(367,5608377720134097420312),(370,1148557008569802921),(377,609136019684333936175377432744),(379,11363464596172608667668),(380,628950011267387356729242230805),(382,1382782331042034527578856128124622722893529108),(383,9408956492908697215096),(384,139649252008001),(386,5172640916716943117333512808726664),(389,103366241058964),(394,8486475169086804861097),(396,129757943029935),(397,77078356169960767545073784),(398,11437260579666835849238),(399,140202498261207),(402,6715326459403781218327),(403,119860459266183),(407,104465886920854),(411,1107989974220185750),(412,11363739317949035880468),(413,232759326963799324054486687775),(423,76167972019532010070442038),(424,1139532216256807080),(425,9371648620261259255829),(426,1135006070667681844),(427,76473819464163364680687788),(428,14899970261),(430,824254950418931862),(436,77078356097886680497070233),(437,157906306158334445960426050175500414033940),(450,140204712566941),(451,5131917626373720250854804923023381),(452,631425591512809682869272420472),(454,106115557081245),(458,15503581353),(462,140200685936797),(463,1099008066954502308),(468,139103590269085),(469,93998336330025563111178262),(470,289711218490205055511922262038),(471,1135011022027219100),(478,9408884418820978376861),(481,108312969494662),(484,106115691282591),(485,140200686117036),(489,1031445275444158612),(492,105015642783903),(494,77078356178938829271842975),(498,1148557008703971487),(499,864774699728445464),(503,15503941847),(506,15839133865),(508,778333),(513,959367338091946117),(516,11437373169657520111635),(517,855784545857036423),(518,13872496536165005320245),(519,2454406797852767015287941087936516),(520,3791296842547965806306443742599900221635870724),(521,1139536614974103716),(522,108311694327940),(523,109411205955716),(524,116008275722372),(525,124804368744580),(529,16711983257),(530,1459221259950268420),(539,1026937276964839556),(543,1468229558850871302),(549,1044961022799421573),(551,1098994319703179412),(552,1035945575865442438),(556,2039961),(560,140204712960220),(563,9408654724793481027741),(565,1139532215585505332),(567,1044931332159897735),(568,15053020595190753755202),(570,112709740839044),(572,113809252466820),(574,1148556459015700687),(575,120406322233476),(576,5152348602382944499075917903282326),(578,127556502741001),(579,1044962122311065775),(580,9298028308494352875550),(581,9408839382824771821737),(582,128452353245149422426816524),(585,103367511418528140332621849),(587,67102135280663800726134934),(591,84629271876933285769805832),(593,9076622340864584360083),(594,1139544858291314836),(602,11342651540),(604,102762974726249779869425732),(606,232759024658426834214059188244),(613,140203303493808),(614,981902380739747986),(616,129757741392005),(618,102762421323925919113617413),(621,1044961021390274696),(622,933433389199257004003780124697),(626,990910679573102740),(627,972870438513442949),(630,1107989974488637606),(632,9335047910626820530345),(633,77078356052838589461323934),(634,12617996333166656798742),(637,139104060407996),(638,127004935749767),(640,140204712845502),(642,999917878961578119),(644,74356907868128918665355417),(645,14430101654),(654,2765504766072522031447367652255810338748301334),(662,262474421489161483201370275844),(664,292180448775620523464566497305),(668,38386604889070058491584537),(670,139654889537657),(671,314463369556634417250026561567),(672,127008090144964),(673,1112516666678870180),(674,9371662145907978174590),(678,9335097454622311760048),(679,93998484012079937745469490),(680,17114529999),(684,19608242840928193490152244789146722329),(686,2393557092255555536847344857432084),(692,129757942915241),(699,93696104730988573517668377),(700,136899466543252),(701,2393557092255555577392936045977620),(704,127558852665520),(706,129757943226575),(723,9076694401208206639236),(733,28409253977494771330067935834976720441966164361236),(735,15436906723),(738,6937351633872806237982882082660359),(739,299616552193145460409961259033),(742,9335097462319832539309),(743,1035927981732978822),(744,1026942772173807765),(745,56494340006368608151984496294695583748),(748,1062977070777794724),(749,67963718123630520544414784668303507460),(750,16980123831),(751,16643981336),(755,344407298648350281235017976964796685516820),(756,5152358505904070569455151769395332),(759,103371385288826814867349526),(760,864791192402862134),(761,2535563671855448907461402672087084),(764,1071984270166769830),(766,1135043454063018049),(773,139103791849648),(780,2040037),(782,2040024),(785,6896645733027593339735923028041810),(786,36721972124831409421092475226195935252),(787,8596943904965699231829),(788,2039928),(789,1139544860908814510),(790,9371950409822926119070),(791,140203236565158),(792,127557845958789),(793,1144052860663316666),(795,106115154387103),(797,127557241798831),(804,1144050653183541313),(805,1135037413527748780),(815,1144045712428351662),(817,9372085521660037922942),(822,11437508280944943357974),(823,8707908164362792779972),(826,631425893006304725743556567172),(827,157906306158329487247986210662206088093716),(831,1022571721747150195846537592854),(832,1139536611954204825),(845,93696104730989123407880214),(866,139102651064516),(871,1745053),(883,15973351529),(884,136905574121687),(896,16712007895),(897,2039977),(898,1117011468669395064),(899,959366238378950809),(900,16712122600),(901,140200686051497),(906,76773025234156882953797758),(913,1144045712428294318),(915,140204712665257),(918,9297920205609078169724),(925,1139538264443338916),(928,815247201072816281),(929,11363577188362450542617),(932,1035937327917416615),(935,1040435980078080166),(943,140203706269886),(944,125355601207437),(951,1751936540138848260),(952,157906306158329493292615200647311234613268),(954,8560158547195238596744),(955,106115489980583),(956,93694961046367352297766943),(957,1823994134176776196),(958,1842008532686258180),(960,126034796753829742013726740),(961,140204713099471),(962,3547445),(963,124826092412252981700476978),(964,2435051291319650533380),(965,2352977417767780825497491048996889),(967,3350793),(968,9002857884217687482516),(969,170160459051470632724915397936035731259412),(970,8412530518421664464950),(972,26296534901074886576562205),(975,12953534641),(976,3514649),(977,3547417),(978,3219739),(981,8191210148874180280465),(982,16980418736),(983,3547421),(984,981897982156251301),(986,3547423),(988,3219749),(989,3186983),(990,1148544911861424294),(992,106114684592287),(993,140200686092471),(994,1819512527466643500),(996,9408843893572164059160),(997,121509860581523),(1001,2531609),(1002,3121461),(1003,2089175),(1005,869299194304995473),(1006,3383607),(1010,3547447),(1013,1139511323186667673),(1014,1148553159809269919),(1015,311992928795602618697247981598),(1016,3350847),(1017,1116998269227999352),(1022,84122707067025),(1023,140200551833772),(1025,3285329),(1028,3318087),(1029,106115020169373),(1030,1139547059999326328),(1032,92368775725188),(1034,1026940575633997924),(1035,954843394345042004),(1036,864771401797632064),(1037,1134987379439861884),(1038,1143994578694602878),(1040,215427259092119380839597547540),(1041,1139547055837872152),(1045,767558490066965881947639136278),(1049,16980312269),(1051,864776898751701020),(1052,1148518521837527063),(1056,963850593599782998),(1057,819735405523927094),(1059,1035947774888738918),(1060,684627416702812184),(1062,1139536614571450532),(1064,2576083923407949186645162518061076),(1065,3383655),(1067,3449191),(1068,3481959),(1073,810728206269186100),(1074,657604719426961424),(1075,16711876777),(1076,140204712976574),(1077,140203236270257),(1081,36573991003988746660413476),(1084,138549740429433),(1087,3121473),(1090,3137817),(1093,1148557009711120606),(1103,3434472669205577010997255577311419462680887300),(1112,1802455),(1117,815235655193903188),(1118,125908578640008),(1124,106115490046121),(1150,711649014467035166),(1159,139103120842965),(1160,125908376821907),(1161,15235457229),(1162,127556503412872),(1164,1117012568181407864),(1165,15369674888),(1166,13208413752811003355174),(1167,16979828889),(1170,125908847075538),(1171,139103590383803),(1172,15369183365),(1190,968374537145360519),(1200,125908578640070),(1201,887309742174822532),(1211,9150409303414520447096),(1217,981897982156210240),(1222,9408969986663605567636),(1224,8560329705973257527465),(1226,1098977826827436053),(1227,1062977069301235887),(1228,76473007690308537493561500),(1230,1031424932129874068),(1231,130857454837965),(1233,1116972980930379896),(1235,140202699489415),(1242,981901280825409620),(1249,981902380337037398),(1263,93696104744499372198453273),(1265,869298644079460476),(1267,1144034165945630846),(1272,846776247090651269),(1274,779213455781740692),(1276,3416421),(1277,1148536666665402575),(1278,3383639),(1280,2393542236369772647757286555721750),(1281,3416445),(1283,1071984270166614182),(1284,693272719272588296476533399572),(1285,13154721945),(1287,84931392682915844300881942),(1288,12617996333166656643094),(1289,93694961032856553415680031),(1290,140204713017557),(1291,1148536666665402518),(1292,16711491737),(1293,9002984002601855647877),(1294,972894631594729605),(1295,762606125262424593148619759641),(1296,1067452076055625780),(1297,1067469668241670228),(1298,134702322122872),(1299,108203214782563847118823494),(1300,14563606552),(1302,990909030104211609),(1303,127005338443912),(1304,139649252040825),(1305,36573474445607390108893204),(1306,1040457421158785193),(1307,139105000005852),(1314,1148518521434792086),(1316,1148518522240098454),(1317,3416405),(1319,11363739315200122454036),(1320,968378385771675798),(1322,1040450275608510614),(1324,1818717),(1325,1098997070630109389),(1326,1148557009576886460),(1327,9150553435095270719608),(1328,140202162176135),(1329,689132662241525788),(1330,106115355779241),(1331,7822288786995836600404),(1332,990910679573176468),(1333,12953551017),(1334,9150274193224595308596),(1336,139104663273524),(1340,1108012515215138985),(1341,136903694672053),(1342,1098981675319402643),(1343,1098995419684708499),(1344,106115624304809),(1347,9003002018649833898131),(1349,1031423831812767891),(1350,1148522370866495638),(1354,9335183005420965167254),(1355,139654620700759),(1357,11342651542),(1358,9076667379610442629270),(1359,3416373),(1360,139101979771037),(1361,84931429423264009921380372),(1362,12580949705037439074324),(1367,855784546259771542),(1369,140204444647656),(1370,103366404595866019574505497),(1373,14765711567),(1374,7785350250756039655556),(1377,140204444647640),(1380,127005405552775),(1381,139104999612573),(1382,1121499673590669476),(1383,130857454641349),(1384,14497145029),(1388,12953567401),(1389,127558718169257),(1390,139103791587497),(1391,36572293687334791498874900),(1392,968374537145335958),(1393,9371635123209427206198),(1394,106114214838408),(1397,8560104498502420471974),(1398,972894631259308180),(1399,1044961022799683748),(1400,74357940935341591244529842),(1403,139100905971886),(1404,93091568025198314727579684),(1405,1818777),(1406,1121496924677243028),(1408,139100905914525),(1409,628947897897755379059177734292),(1414,76473634987712128990462130),(1415,12953510045),(1418,106115624206397),(1419,15973810349),(1420,1135037963552194764),(1421,140204578291884),(1423,232759326963731764562383650841),(1426,810733700538114069),(1427,9076798003793396162710),(1428,1148518522240204950),(1429,1098981675453816996),(1430,1148557008100057269),(1431,1040433780048076967),(1432,11363577185613537116185),(1433,959366238379032733),(1434,106115557138606),(1435,103915996954781),(1437,118760544739464),(1438,1098977826827509908),(1442,9298023808193663434908),(1444,19275672138467955724196192034754838548),(1445,19275672138467955724088101795205906440),(1447,136348636741648),(1450,93694961046367352297668639),(1451,8560320698775009263749),(1452,103367511405016790554009622),(1455,75566940623001156706558099),(1456,63475357754257671850197139),(1457,959367336615452819),(1458,12953510069),(1460,940872213290279993158461399100),(1461,118758598451348),(1463,93998336303003415255498774),(1464,16712007833),(1465,93998262389909286474366996),(1466,74357424264358147099312296),(1467,1148518522441482390),(1468,8191196642473344655502),(1469,113260906135695),(1472,125358553636981),(1475,16711868597),(1477,972895730301067411),(1479,9076843046387410083975),(1480,1148555358362935479),(1482,2393611563733162676467502080507924),(1483,1148555360443285663),(1484,56826376422338053885018252),(1489,106115020169375),(1491,127558718431408),(1493,9002983985007522160773),(1494,17114341557),(1497,12953551007),(1498,14497276111),(1499,70126147096801536703266948),(1503,130857454346385),(1506,118757524684933),(1507,16711999704),(1508,1031423832416747653),(1509,77076068480927015890034836),(1511,12953551031),(1514,1139548157161939118),(1517,103366240837765),(1520,139105000005820),(1521,118207768871048),(1523,628931877564583126819287711902),(1524,124807187701924),(1525,124806717800596),(1528,1067447680156934276),(1530,1108016912255041711),(1532,1107986125795221654),(1533,138551351042169),(1535,1040435979809628310),(1537,1148518522441531542),(1538,93091900089111838659616788),(1539,1022566885453503851782761398294),(1542,9335115477817450897565),(1543,819754096348635193),(1544,954848893111279751),(1545,1116972981131706488),(1546,140200686035113),(1547,139101174472878),(1548,102763306749625409194074141),(1549,1148547662855143593),(1550,9076870068535266418886),(1551,73752444949314401467441285),(1553,249),(1554,1148553159809417388),(1555,5608458752490387791896),(1556,1148518522441425049),(1557,12953493677),(1558,9408947485157673500831),(1559,140200686051504),(1561,9002835366219214913669),(1563,139654889152577),(1564,12618117933655130808342),(1565,138553766912117),(1566,140202498261199),(1571,9408879935012627415209),(1573,1148544913941913769),(1576,1098981675319574661),(1579,140203236565190),(1581,1031443076219551892),(1582,16711868629),(1583,1148557009710989502),(1586,968373436358566035),(1588,130857722962095),(1590,972878135497531528),(1591,1139544860908814523),(1594,1785012994253444884350391602585608),(1595,1148524020469465247),(1598,140204712566957),(1599,1098981675453816980),(1603,20106967047813607907177487843408920596),(1606,869298644079050780),(1608,20106967047813607907177487843408920584),(1609,140203303690416),(1611,1148524020469522608),(1612,107598678058756989990314020),(1617,968378385771700374),(1618,76170185763930494244798588),(1619,972895731106373767),(1622,981902929958592644),(1628,1022576255735541137062188507191),(1629,1148553159809441964),(1630,1148553160883183793),(1631,106115624304785),(1632,17114652848),(1634,127008090284168),(1637,140203572134119),(1638,1031430430090764457),(1639,75566940623003356736667826),(1642,129659360333134167904780296),(1643,7646760607675248525644175455338518),(1644,1148544913472209071),(1645,4949472500775113761823840569344148),(1646,96216999379084),(1647,959376134184804486),(1648,136354877857879),(1649,1044953874564186245),(1651,824251650810216583),(1652,73752444949314404689027219),(1653,118760410521753),(1654,999917878961954951),(1656,96217938927756),(1657,140202632143007),(1658,77078356151936474907336882),(1659,102763306749625409193877529),(1660,1031443076219043987),(1661,139102986346669),(1662,1148557009576632508),(1665,1144052860663316671),(1666,311992929939422357805041467422),(1667,14497210527),(1668,1035950524204638342),(1669,9187451443338951557268),(1670,118759403757701),(1671,136905573990611),(1673,7932955736241568268438),(1674,972877035583185029),(1675,950343643813716100),(1676,972864940955205767),(1678,118757524668551),(1682,9003056068993060610221),(1683,1376376),(1686,1818839),(1688,767561211847313592031891472406),(1689,2576153250166027710283027342082068),(1690,972895729159970963),(1692,9371927887426607882361),(1693,17114800372),(1694,16712122597),(1695,21103888044648668034536139977004335124),(1696,21103888044648668034536139977004359700),(1699,1144001175160299550),(1701,136353804632183),(1702,118757524684935),(1703,14899847325),(1707,127006546403463),(1708,8744801651410700239046),(1709,17114562767),(1711,103065206037019005284663316),(1713,864790092891234356),(1716,93696436884972440863948831),(1717,157906306158329487247986210661656198062100),(1719,14899970263),(1722,30830043577577798159613956),(1723,990910679572783237),(1724,1040435979809603750),(1725,73752924452054386326446228),(1726,8818588628805050089668),(1728,8486529194685113376822),(1730,1148545463832297679),(1731,12483698857),(1732,140204511650014),(1733,9408911461862038323398),(1736,76775497453693314715222190),(1737,113643491687322916674248729),(1738,56830784658964547859598668365763633174),(1740,1802393),(1741,17114456254),(1742,1022566885453503855081363529753),(1743,8560104494653659848837),(1745,17114530007),(1748,117108257128581),(1749,117109331009684),(1753,10268885140),(1755,93090424349583742737989661),(1757,139104194724045),(1758,14765695129),(1759,122058676109336),(1762,140203706007711),(1763,106114684666013),(1765,9408843900169233825816),(1768,999917878961954963),(1770,9334876759545986883717),(1772,1044931881915957381),(1773,711654505246302225),(1774,869295345141883030),(1775,7822122094977765023765),(1779,130305081458861),(1782,990910679573119109),(1783,11437373172956055117849),(1785,118757524660360),(1786,693273021504043199033845661704),(1788,1062179152141161841785389129750),(1789,765073542712670575809599315990),(1790,1148555359906750654),(1791,1022566885453503851782761398297),(1793,100616656642201),(1794,1107989974220185766),(1795,1108020211259728038),(1797,231979223474086450316355096172058013672210891461009412),(1799,1148555358832697527),(1803,108203214755541699262930991),(1804,140204712583327),(1805,164716274055689075976741786635465931300884),(1809,8486317494716502687772),(1810,9408979010358219489382),(1814,129757943029959),(1820,1099008066954502340),(1821,9408875411621321023656),(1822,65894058146388948185825332),(1824,54709649410832983379918876),(1826,125907236135081),(1827,1135026966690889852),(1829,140203101913263),(1832,1148548212476879039),(1833,981897982156111924),(1834,1099004218327802025),(1836,1148553159809360044),(1837,140202632208556),(1844,1031427681043259561),(1855,1139548160249143477),(1857,1148557006959190185),(1858,77078245219249010892857498)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722678 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24242c481ff1281 0x1ad405c81571046 0x2e63148a9713d6 0x2f8413786990b99) (w 0x19841528af7124e 0x273c3d6863d0c2a 0x2e606786290172 0x41e1ec87ab092d)) (q (w 0x33c4ee8725030d 0x232c1a088511212 0x18a44f580b9021a 0x2bdc3368622830f) (w 0x1e6c1528a4b0fba 0x18f450486610f3a 0x12dc3d6861503be 0x27ac08f83bb019e))) (q (q (w 0x2e408688cb0682 0x2e63148187139e 0x7fc14e85891211 0x33c6938a9713d6) (w 0x61e35a80b90c52 0x61c4e786811281 0x2e631480cf0172 0x1b1c18d809901c9)) (q (w 0x3a145ea409998fa 0xbfc679418795ee 0x18545f08e7f15ee 0x18944e741d78e2e) (w 0x208c0eb85b103ee 0x75e38b8acb11d6 0x1c5c1f283dd10d1 0x1524237818683bf)))) (q (q (q (w 0x3dc48c86971346 0x78c2d880d301ce 0x232c17f8075060a 0x1c5c093811f1212) (w 0x3a0c04c896f18fa 0xbfc0eb40d39282 0x17fc0698e83096e 0x2e44ee89410032)) (q (w 0x18a408683ed019e 0x232c33681fe830f 0x61c484857b0772 0x12dc27b88350fca) (w 0x13bc04c8d4b12de 0x250400c85ff01a6 0xfb406780b913ba 0xc120ebc629021a))) (q (q (w 0x78617280750ba2 0x232c28e82650f15 0x23ac4e786b503c2 0x161c1dc8acb05ca) (w 0x15fc0c389090b06 0x12dc39280d303ae 0x25bc38b83ed1342 0x33c05c80991a96)) (q (w 0x250400c85ff09de 0x6631489dd021a 0x34e33a80071415 0x232c34088231452) (w 0x13bc04c896f0682 0x6405c80cf099e 0x66314810d1a4e 0x18a400c85130bbd))))) (q (q (q (q (w 0x18f471684508033 0x17a204cc61b1676 0xda205cca0b000e 0x1a0406940cf8c42) (w 0x22cc06c88d481a7 0x49c1d58d68830f 0x25720ebc6e30b12 0x38447341e186a6)) (q (w 0x384472426592aa 0x3c71e42e592a6 0x166417fc58f134e 0x233c17c8972860b) (w 0x231406c88e685f3 0x361c119825c860f 0x1b1c63f839315ee 0xd4e57b87908637))) (q (q (w 0x232c06384b51a4d 0x2564314801901be 0x31c25243758c52 0xdfe1ba86c70032) (w 0x1d418d80d30171 0x13bc340829d1452 0x30c2ff80c7099e 0xcc1ba89dd1a4e)) (q (w 0x18a41bf88eb01b2 0x12d446540b98032 0x349c31480b90a26 0x24e200cc019018e) (w 0x163c05040b985ba 0x1c640cd89e68187 0x1e0c06140d38d22 0x193c6c486ed1b76)))) (q (q (q (w 0xc05c85ff0e2e 0x144408683010032 0x1a8419940c38032 0x1954050429d8d26) (w 0x118433085650ae2 0xc31e85ff128a 0x4343b480c30032 0x1ffa061c0190a22)) (q (w 0x19a20edc86903b6 0x247c46742dd9b0e 0xc064ae81e101be 0x303c1a481db12b9) (w 0x1e8c1fb81628637 0x154a1bac835056e 0x10ac4f385650332 0x17ec22f826f0d3e))) (q (q (w 0x13e42bf843914f2 0x2074036837509ee 0x43c09f814505be 0x8bc70183570406) (w 0x1c9418b86f50476 0x144408686d7096e 0xc2ff80c315ba 0x233a0ccc1c90032)) (q (w 0x2802101c1ff0ab2 0x47c05a83f107ee 0x80c2bf8afb119e 0x1aac36b819912e6) (w 0xc0618511021a 0x15ec46741998032 0x9e426c420383fe 0x67c54f8a4b06ee)))))) (q (q (q (q (q (w 0x4640a881f10f3a 0x10ac331419f896e 0x282c2f485ad0886 0x67c46785350516) (w 0x80c2bf85870b06 0x25741808199121a 0x13bc4e989e51352 0xc36b84cf0e4a)) (q (w 0x434061831b0d56 0x218a0ccc0190a22 0x2400788fd035a 0x15fc288815b134e) (w 0x76c6dd858f0b3a 0x362437687830762 0x66438b88690c9e 0x30c00c80030bfe))) (q (q (w 0x274c30089da8333 0x254c3008954833f 0x15fc41c84f6835b 0x1bc456e87ff184a) (w 0x17fc36b8511096e 0x64001819f0186 0x78c71285b08407 0x6400185ff0c02)) (q (w 0x20aa117c59d0186 0x37c08f829f0b76 0x230a13cc2db1396 0x8bc4b48279026e) (w 0x1aac36b8e19012e 0x6b41a4819f0186 0x144408680030332 0x99415b422f8032)))) (q (q (q (w 0x190c27d836f1602 0x195c2c788470ae2 0x2b743ff80e5184a 0x1bc43c185ff0c02) (w 0x7fc2bd88c284cb 0x190c27d8b0105ca 0x15fc2c788150ae2 0x1ffc0728c250cae)) (q (w 0x1e0c132890315ba 0x1aac36b86f10406 0xd240cf80c30bfe 0x4340018199035a) (w 0x7fe11780190a22 0x247c54f8db711cd 0x14c450988c50fbe 0x25ac48283b905b6))) (q (q (w 0xd2400186d70c02 0x80e00c8511021a 0x230c17e891f05c9 0x25a409385310676) (w 0x8bc0ff82031206 0x1b5c3928199035a 0x64288810d0006 0x64288810d0ed2)) (q (w 0x7fe3b4895c8333 0x80e31e85751819 0x15942b885850f61 0xe7c2ea82031332) (w 0xfb400185ff0b7a 0x30c00c8511021a 0x80e0cc863d0d86 0x2de40f381451039))))) (q (q (q (q (w 0x12bc493835f0956 0xaf46c383d90cbe 0x13443d68add0cc2 0x2d220f3c63d1c32) (w 0x266446785550232 0x22ac1d4828b03e6 0x198416a82bd0e46 0x1aac25b890d0f5a)) (q (w 0x18f4288810d07da 0x30c0cc820303ce 0x79e00c80030bfe 0x34007841b0825) (w 0x15c43c182050012 0x118437885e70aca 0x30c25b81e70e2e 0xd240cc863d0d86))) (q (q (w 0x79e00c8511021a 0xc0452e8369070d 0x17fc27781e701be 0x18f436180190006) (w 0x233a0f3c0c30332 0xea414588ef03a6 0x1eb433082bd0e46 0x4340f3863d12e6)) (q (w 0x17fc06181990406 0x74e00c80030a22 0x1e14349833904e9 0x135c10288290826) (w 0x155438b86ab0bce 0x1b0c52e836f08c2 0xc9c04c422f8c7a 0x1e429a828b00ea)))) (q (q (q (w 0x15942b88575045e 0x13bc0f381d308c2 0x80c0cc80c3096e 0x64288810d0692) (w 0x64288810d0ed2 0x11ac32a81fe8133 0x198415e83a91332 0x66431e80990f5a)) (q (w 0x4341f680030bfe 0x26606180190a22 0x66618b8dd515c5 0x394255854b108d) (w 0x39663e8b2d1d06 0x23120e9c6c706a5 0x23920f3c8c30c02 0xfe45a441ff8c02))) (q (q (w 0x22ac0fd855d0407 0x233c087829b069a 0x12dc0ed82910476 0x144408686ab0dae) (w 0x8be04c80c30032 0x16fc0cf80e519e9 0x8ba072c2e70d8e 0x180407281db05f2)) (q (w 0x26418b87250f2a 0x66406180190006 0x180407281db0522 0x6400187250f2a) (w 0x39618b80990186 0x1b1c57b8c6f04dd 0x4343b480e48333 0x23ba072c0190a22))))))) (q (q (q (q (q (q (w 0x15542ba8b4903ee 0x76c1ca819883b7 0x12dc4b9811f15ba 0x17fc288810d0d56) (w 0x26406180190006 0x3c47e41db81ca 0x16644d380090af6 0x3a0c0ef857f0b1e)) (q (w 0x1b5c0ed87171b12 0x30c00c8511021a 0x163c6e541db8132 0x233c38b8d891d06) (w 0x1dc04c80c303b6 0x640728511021a 0x64288810d0ed2 0x1a6455080d283b7))) (q (q (w 0x34e0918acb074e 0x2420d84171b15 0x163c2cc89a7001e 0x1c5c3278d891d06) (w 0x76c3b485ff01a6 0x43404c80c30006 0x388a069c0190a22 0x80c25e41db83fe)) (q (w 0x1c5c56581db03ee 0x1aac25b8725033e 0x144408680770132 0x79c0728d81023e) (w 0x1da400c800301a6 0x1de00c8511021a 0x1c940cf838503b5 0x79c03b80d90ed2)))) (q (q (q (w 0x1444086800301a6 0x30c09b80990032 0x3c004841a8033 0x1a645f084f1001a) (w 0x213420985650ae2 0x30c04c80190432 0x58a03bc9350033 0x82c44f4099941e)) (q (w 0x30e35b827105ee 0x2d5c069c02d09c9 0x75405340e5886a 0x166c04a81e4821b) (w 0x15942b889b4812b 0x16f43038aee83ab 0x3764144822683b7 0xa8c13741df84ae))) (q (q (w 0x15b42ba88e083cb 0x80e2c885b083ff 0x105c4c8420b936a 0x1fc086422f8836) (w 0x99607689a2821b 0x18b2138c52707a5 0x3c20a427588e6 0x9e621a8433001a)) (q (w 0xc9214dc2db13bd 0x244053429f823e 0x19ac3228048814f 0x19c417d42a38802) (w 0x2a7c4fe84f71422 0xade0b1879d0f36 0x1f8a0efc22903bd 0x49c6f7833d1bf2))))) (q (q (q (q (w 0x1f944fe8d9485bf 0x1b5c37f887710da 0xeb466b86fe85cb 0xbe6108830c85ef) (w 0xbf6134826b07d5 0xadc0b186791545 0xb7e1e082de856f 0x6d2180c69917c1)) (q (w 0x1c6451b41b5980e 0xc962c78d888637 0x49c2c483c105c9 0xcee28a8e1a864f) (w 0x2662c481e90131 0xc9a1a9cc170c55 0xf5c0dc4327867e 0xb4c4cb8c168373))) (q (q (w 0xd7e06b833886af 0x32c06d85c50ef5 0xdd608c82b686d3 0xedc1d983690f89) (w 0x37bc0b68c8702ce 0x1e8c3f282db023e 0x21b44fe88770f0a 0x7720b6c6d70dfe)) (q (w 0x21b426e867f0762 0x2dcc6f741dd823e 0xdfe32f866686d3 0x309203bc22500ed) (w 0xa344da87ff0b1e 0x1c5c39e87390c86 0xe16378878303aa 0x253a094c5990251)))) (q (q (q (w 0xc9e00c8327033a 0x7540ccccfb0331 0x15a21c3c6510ca6 0x13d21c9c63d0c2e) (w 0x21b40ee89fd0afe 0x19540ea41dd823e 0x288c23086150cc2 0x170439287691376)) (q (w 0x163c343875c872b 0x195c0ea89b506a6 0x299c143860b0996 0x2b7438b874505a6) (w 0x163c00443538c42 0x14d421b85ad187a 0x82c47f43a79416 0x14540b681f11ab6))) (q (q (w 0x26cc4c583a7117e 0x5b619f8b81135e 0x23841d3c79911fd 0x1a1c580835b172e) (w 0x13ec32b82b11b0e 0x190c6dd860b0e72 0x25e4310871702da 0x89400c807706a6)) (q (w 0x78c15883a682db 0x7540ff85990996 0xd4c4bc862102da 0x5b6112801900ee) (w 0x23842e380cf117d 0x26d432184fb052a 0x317c47f81d50b1e 0x1bc470c87ff0f06)))))) (q (q (q (q (q (w 0x64277816d12ca 0x188456e82251702 0x36ec4da40cf80ee 0x4a46c4864f0b1e) (w 0x1074106416d8e2e 0x59c3db805108be 0x27e421c843d0ede 0x77406a80c90f46)) (q (w 0x1bfc643887710de 0x22fc28a811f03ee 0x23844b281370686 0x253c5388acb070a) (w 0x26c42dc8601019e 0x18841a9897902da 0x644d780771316 0x1c5c1128b810dae))) (q (q (w 0x214c0ef891c819f 0x1b5c17a8d9310da 0x22fc28a862105a6 0x25920b6c9af0c02) (w 0x2e8c15188ff064e 0x18040b6894f0736 0x18843358b81135e 0x145416982870c9a)) (q (w 0x1da44bc8137117e 0x89403b80cf1376 0x371c470416d8032 0x259410588ff05be) (w 0x253c0ea8c1700ae 0x26c41c385810ca6 0x4dc45f851502da 0x188433582870c16)))) (q (q (q (w 0x26ec3b4897905a6 0x1dc00c8225019e 0x15c38189b680af 0x15e03b82250032) (w 0x25e41ca8619136d 0x6403b80570726 0xb0c0554057844a 0x18342c0407784d2)) (q (w 0x1de04980768157 0x212067c62103c5 0x20243df40858202 0x14e029852c82db) (w 0x13d20efc61b15dd 0x78e4fe8c070bca 0x7fe4bf860112f9 0x82e3ba83c70e9d))) (q (q (w 0x836232804708b5 0x145408f834502c5 0xa8e0748714852b 0x59a158cbc502f6) (w 0x662161c11903d2 0x1bd4702419984da 0xa9412c42df8476 0x2cbc1378b8f140e)) (q (w 0x1a5c17582e9082a 0xaec0528254854b 0x1bc03f82170e82 0x165428f8502814b) (w 0x193c43586688577 0xd4e0818bc8864f 0x140a1c2c5210c39 0x30721c3c4c10a32))))) (q (q (q (q (w 0x1a3428143938ca2 0x17d40278244872b 0x1f5439a42458bee 0x1acc070855f05f6) (w 0xe2c3cf439b8706 0xe9e6158bb302a6 0x1ac40708d5f1831 0xeae2b285ae8753)) (q (w 0x24da1d6c7691391 0x22a1d9c9c51432 0x7c444b43b59bb2 0x7bc44e43b783f6) (w 0x381a1ddc3b711f2 0x163c70743d38d0e 0x1b6c08c809887bb 0xf9622085028133))) (q (q (w 0xf921fbc6d31391 0x10621f2c5930a3e 0xf946768dd10c62 0x164c37b851f0882) (w 0x107e28f8bb48827 0x1502210c8330142 0x244238415195a 0x10d628f800d001e)) (q (w 0x26d2230c6f70a11 0x222a237c9c30032 0x105436244978dde 0x12b62c683aa894b) (w 0x10821cac6870729 0x32b41458523095a 0x148c25688330012 0x1bbc15d428b883e)))) (q (q (q (w 0x10862cb8d2c8577 0x12f635586ad129d 0x13460a581430829 0x58a1afc38306bd) (w 0x172a00bc167002e 0xdc2e942098412 0xde26a816302d2 0x13561108beb16ad)) (q (w 0x59c01c803b0bd5 0x1da440e4039807a 0x13c6176879e807b 0x53a27bcb75080e) (w 0x11cc6c84503816e 0xda616d83688a13 0x254228ecb350f21 0x1884408452180ae))) (q (q (w 0x152e19f869a8a63 0x16ba2acc56f09c9 0x15a62c685618ac6 0x15ee06680dd0ef5) (w 0x20422c2c1831cd1 0x1f6a2d7c863182a 0x14a456145c787ae 0x156629585588b97)) (q (w 0xb72084c58d0211 0x3624327860f0e3e 0x6435889e885bb 0x174602b89e88b9b) (w 0x13a22e9c23904a9 0x1dac4e345df81f2 0xd244a88dd50bcf 0xd34460834312ce)))))))) (q (q (q (q (q (q (q (w 0x3dc42045e98116 0x4e405145eb81ce 0x4bc09c88408147 0x17ee07981728beb) (w 0x39c5fc81d30bcd 0x28c2f488410bea 0x259c4a883ad0de2 0x22c1a183491182)) (q (w 0x1a442041d3869a 0xa4c1fd434380be 0x21dc0aa85b91c2e 0xea20aac86d10a6) (w 0x14a44dd42938706 0xe4a1a4c9eb10ce 0xd244a24393889a 0xc601880d28693))) (q (q (w 0x34e62d842d176d 0x15140bd82a302ed 0x3e4012817c8547 0xa145f342a38546) (w 0x9ba1d4c26904d6 0x37ea1d6ca9d05da 0x35c1a58a4f022e 0x15ac2b18008889b)) (q (w 0x192c1fa40318062 0x179e3668ce88a8b 0x279a2f4c56b0b69 0x26ec5da85e90ad2) (w 0x181e61b89888ad3 0x15a64dd85190ad1 0x6f2158c2b102ed 0x692311c0b7017a)))) (q (q (q (w 0x2b644a241a58a92 0x2512142c2850092 0x23ba142c2851192 0xc3c06381010676) (w 0x21dc3f2832105b2 0x27b435386d70dfe 0xd1408f851500ae 0x355c0cf45498d9a)) (q (w 0xec41e4890d0a92 0xd2453f881d1502 0xa144b985691392 0x84410c89bb0d9a) (w 0x32645b44549842e 0x1df419084710cfa 0x1f944fc8a030076 0x161c2c180d50192))) (q (q (w 0x324443b886f09ba 0x1b9c37f82e50676 0xf24156890d03d2 0x1b5c4d489e50762) (w 0x47c28a89ed0d4e 0x101c1b789d3068a 0x2cd415c839911de 0x25cc10c82110a92)) (q (w 0x15a44e48057050a 0x179a01dc2050692 0x149c01840c9898a 0xfd2018c2d30b02) (w 0xb4c01882270512 0x2432018c5ff033e 0x1b3c4778153089a 0x85428a820505a6))))) (q (q (q (q (w 0x13d2018c95d0062 0x17140208c910396 0xdcc3f7811b1aea 0xa6406580db0702) (w 0x37bc1918a4f15f2 0x21b43f2878513fa 0xb6c0188d9310ee 0x26a44f2803b12ba)) (q (w 0x27b435386d7040a 0xfb428a89bb00ae 0xd142b489c9023e 0x25141a4828512e6) (w 0xee26284e88063 0x272402b80310c0d 0x30da018c3490ad2 0xd242b489c900ae))) (q (q (w 0xb601684e68197 0x27a06acae30561 0x14ac016821505a6 0x36e13e83a8813f) (w 0x12c07d809f044d 0x36ac074881d00be 0xb406a831701b6 0x26244dd852b0546)) (q (w 0x251401888cf0196 0xc62c68b26805b 0x95a04fc76b13d5 0x111c2a040cb85a6) (w 0x36e21785de81ab 0xd6207ac0f50ab1 0x1a0c01f411b8ade 0x19ec1cd41538cfa)))) (q (q (q (w 0x145c1a581530526 0xac24c85d8850b 0x191c335402b810e 0x18fc30b866a810f) (w 0x32b422080088533 0xac62198aec8547 0x2721a4c5631ca5 0x12fc2a7409d855e)) (q (w 0x9ba157c2e30812 0x140824373855a 0x2ed423585b48737 0x10ce21c8a268753) (w 0xdca226c7031255 0xd6c3358669051a 0x13bc290835486e7 0xd22235c44d12b2))) (q (q (w 0x14642da8bb50bd2 0x11c61c684048693 0x256225fc4f10801 0x219c49544e98a66) (w 0x19a2274c95909d2 0x472278c38d0ca6 0x31208ec2c1182e 0x1bcc1c942f185e2)) (q (w 0x152631f8e388727 0x1bdc286427984f2 0x12bc04e450d8292 0x148428f83a8813b) (w 0x44608884d2895f 0x2efa269c06b1a2d 0x182c15145598c42 0x19542d184968ad3)))))) (q (q (q (q (q (w 0xe4e3028392892f 0xcd22c0c6ef1975 0x161e37b82ef0286 0x12bc4ad876509d1) (w 0x163607c8c1e89d3 0xe6a2d1c56b1ca5 0x14646d1439b8016 0x1c740ca451992ba)) (q (w 0x168e2b185a2832b 0x361a2e2c36503c9 0x176633487590e3e 0x177e09c812f102d) (w 0x7961ad827f03c9 0x238a13fca9707ed 0xfde4a888c101ae 0x250a2f3c75f13d9))) (q (q (w 0xd6c63f46258e06 0xd6c05f8bfe86b7 0x2ffa05dc6cb0176 0xd841b38c7f016e) (w 0x16f437a80bb0d4a 0x9ba05dc6cb05ce 0x1b2c2de82411a4a 0xb9c25140bf8176)) (q (w 0xc4a120c6f5017e 0x1b2c10f85d7051a 0x87c5fa826e843f 0x2ec05f85f70482) (w 0x2ee17385bd0dea 0x16f437a824301a1 0x8bc40840bf85ce 0x16f422580bb017e)))) (q (q (q (w 0x2fe3658d248177 0x2c3205dc6050175 0x7c446840d1898e 0x7ae09c81ea843f) (w 0xb9c59e8b291605 0x9063ff84ec845f 0x2712121c4b70525 0x126a1adc9b70032)) (q (w 0x3e423c40298052 0x15ac05040e981d2 0x5b402e40f98ac6 0x1c7c162416d887e) (w 0x179418e42c58d32 0xc8402e832286cf 0x10fe1a58df480bb 0x246224dc53718d9))) (q (q (w 0xc72251c5630ad6 0x12dc08f851316de 0x173635585cc8baf 0x75213fc6f904fd) (w 0x4f42fa41d58ada 0x18a63668a7e8beb 0xbe21d5c58f0755 0x15ac1ac42f9872e)) (q (w 0x135608184d48c57 0xf72316c52714b5 0x131c08443dd8e3a 0x131e30a8ba68213) (w 0x122206ac51f01a9 0x7941b944898bba 0x106020816c86e7 0xda20b6c517087d))))) (q (q (q (q (w 0x12442844369867a 0xabe37182ae887f 0xbda19dc6d70675 0x47c0da42f78dc2) (w 0x142628985ba836b 0x118a01cc6010071 0x1bf400145bb8a6a 0x276430089d08c8b)) (q (w 0x1245328aea8ca3 0x198e11d82df078e 0x2ad461c84a10081 0x233406f895a8083) (w 0x12dc41680408cdb 0x135a020c11f0a22 0x2a7c52587430e66 0x142419183210082))) (q (q (w 0x173436b80df05b6 0x47c28884b70df2 0x5b424284f88ce3 0x17fc28884b70dae) (w 0x5b6416879d0006 0x23b44f6812b166d 0x2fc1528994890b 0xc2ff85bd0896)) (q (w 0x19ce3658219146a 0x262455a843918ad 0x2cbc065467592be 0x16f405f8219199a) (w 0x54403882dc8cf3 0x2fec33a8c370ed6 0x20a440f87a313fa 0x173400c867309b2)))) (q (q (q (w 0x191428884b70df2 0x19e451a841d0176 0x391a038c0030bfe 0x1dac16e8d850b1e) (w 0x105407388b9186e 0x17fc00c831109fa 0xa9433c80710006 0x28d405f844b0502)) (q (w 0xc2ff86cb0432 0x1d9446640718b7a 0xa9600c813702a3 0x233c16e8d850f91) (w 0x19ce2c782dc89fb 0xa04152813709f9 0xa9600185ff0b7a 0x233427ec765119d))) (q (q (w 0x18ba33ac1370032 0x19d433ccc930496 0xa9600185ff054a 0x27944f6867112e5) (w 0x19d604b801912ba 0x37fa33dc01906a9 0x1f4454f874d0082 0x144408f8b3115be)) (q (w 0x1d944b8404181be 0x6433d80410d03 0x1240c446838bc2 0x9bc1768bfb0313) (w 0x17fc00c8683090e 0x622342c0030b7a 0x121c4c4826f05da 0x1a144f68675013e))))))) (q (q (q (q (q (q (w 0x1be410282150cf2 0x191400185ff0032 0x1c42de85e10b82 0x32c4c44487854a) (w 0x312c11d89ed013e 0x2c7c729409f8032 0x10e4114857f02b6 0x18bc16e8d850ce6)) (q (w 0x1be404f867518ae 0x191400185ff0a22 0x1c42de85e10b82 0x27e2438281054a) (w 0x172317c0190d01 0x83c4f080010a12 0x2d416d82730eca 0x173400c86d7023e))) (q (q (w 0x1a0c34080df0df2 0x191400c80970cf6 0x21743dd885f0f72 0x178400185c10c06) (w 0x604f82a500e2 0x411d80cb17f5 0x17fc00c8487013e 0xa414040018006)) (q (w 0x44a140298c7e 0x80c485405d8032 0x1763b2805c80e3 0x131c59a839900ed) (w 0x152203bc2d7197e 0x105c62b409f8852 0x279c007800d0012 0x83c6c28944841f)))) (q (q (q (w 0x42de80030bfe 0xa84122427380ba 0xa4a122c6650bee 0x25cc4ae88ef05b6) (w 0x15cc122864f13da 0x27c34386cb0052 0x6413984290c7e 0xc2ff8511096e)) (q (w 0x17400085bd0c8a 0x135c1c18aa4813f 0x27b44ae81e111de 0x8142aa85731996) (w 0x10a431f82810052 0x2ec37a819b041e 0x1be42e68019013e 0xc2ff8511096e))) (q (q (w 0x17400085bd0c8a 0x78638e8324813f 0x36620a9c1530525 0x80a107cafb0a8e) (w 0x7844a242038ace 0x6000805d013e 0x2d406f87331465 0x202c2d8895d0afe)) (q (w 0x17600c89ed0ace 0x17447781230f25 0x17340ab8c371312 0x191428884b70df2) (w 0x25cc093801913da 0x17409b88ce80bb 0xd7c5d1895c80bb 0x20a40fb87851312))))) (q (q (q (q (w 0x47c2af809b1692 0x80c46788ef0246 0x12dc37c85cd026e 0x644f686450a22) (w 0x25144b9805d121a 0x27e00c815080bb 0x27c093c13710f1 0x18bc02e409f8032)) (q (w 0x9ce10c80ca848b 0x8a44ad8bfb1286 0x643b281d70a7e 0xc2ff8511096e) (w 0x1d3469941d78c8a 0xb6c2aa85090642 0x2e8c235807100f2 0x173436b8bfb0406))) (q (q (w 0x170432285110df2 0x242c4f0811f02ae 0x1d9400c894303ae 0x25c02e809f048a) (w 0x1e62b385b080bb 0x235c04fcb150169 0x190413783cb199a 0x235409582d30cd6)) (q (w 0x3412122c0030bfe 0x6c41318731091a 0x540c584b3078a 0x176c3d288030fe2) (w 0x107441e883f108a 0x162c18e84091972 0x12842f285e308be 0x127c55a80510872)))) (q (q (q (w 0x1f943d187af13fa 0x207c41281f503d2 0x3645198b491052 0x1b5c122855f0136) (w 0x144425b86f90b9a 0x1d1432280030bfe 0x1da00ac76b023e 0x7a4452890507ae)) (q (w 0x157c4aa8b4903ea 0x275447383070ce2 0x1be42e68079002a 0x17043228511096e) (w 0x163c04b853b0002 0x1de08f815700ba 0x86432084310055 0x10e4335845f015e))) (q (q (w 0x2ad416a80731292 0x1e144fe889d06be 0x2d24414881f03ea 0x236c2af809b01b2) (w 0x144425b86f90b9a 0xae08f80030bfe 0x86420e85430eb9 0xc744a484d90762)) (q (w 0x1e742f280b51496 0x2d2414a88210e66 0x1be42e686d70a12 0x17042ff8511096e) (w 0xc4978981023e 0x2fc137418b8ed6 0x6c618986a105d2 0x1dc49780790055)))))) (q (q (q (q (q (w 0x1742c786450ed6 0x9bc66688b48057 0x19ac31a864102a6 0x22b4459812b05a6) (w 0x163c2ff8afb00f2 0x1dc3b58dbe80ef 0x144425b80030056 0xae02e858f0c8a)) (q (w 0x2d541f98017081d 0xb6c4ad848b130e 0xc7419184090762 0x78c55a85e5087a) (w 0x207c3f287a313fa 0x47c4a186d71052 0x1b2c10c81b0802f 0x31c06c866d090a))) (q (q (w 0x296426b4077919a 0x4dc466801700ee 0xac4ec89430256 0x12dc37c85cd0032) (w 0x191400185ff0a22 0x163c3a2853b0002 0x54c4a3401780ba 0x23643358c150c6a)) (q (w 0x1dac4af807905a6 0xc2ff8511096e 0x644b8858f0c8a 0x5e00b892d00ba) (w 0x19ac164816b125d 0x163c3ae87ff0c82 0xae37883dd0e3a 0x258c54d405d8bfe)))) (q (q (q (w 0x24a44a18ceb02d7 0x13f20d8c8cd0a6a 0x1740d8843102d6 0x5ae0018019002e) (w 0x1740b58a0b09f9 0xc00c80170362 0x5c0d8805d1462 0x276a02ec0030032)) (q (w 0x4643b8416b8eca 0x48c486855f0363 0x2624047863711de 0x643b28945186e) (w 0x144425b86f90b9a 0x1740ab80170c8a 0x122429c88ec8247 0x91600c8987011e))) (q (q (w 0x27b44a18263986e 0x5c32280190246 0x6400b802b00ba 0x396200bc0030bfe) (w 0x195472384291c8a 0x902015c6f10bb2 0x131c7228d870496 0x166472384290502)) (q (w 0x2332015c6f10056 0xac4f6813704c6 0x250c00b86450bfe 0x391a015c0190006) (w 0xb4c2d884c70b36 0x15540eb890b17f6 0x12dc37c85cd09ae 0x25c44a180170a22))))) (q (q (q (q (w 0x2fea02ec0190056 0x644a1866d1016 0x48e00c8943026e 0x2ad416d85e50645) (w 0x202c466895b023e 0x1f944fe8bfb026e 0x48c02e8829103e 0x191428884b70dae)) (q (w 0xc00089d91286 0x17600c802b12e2 0x391c2be84ab0b61 0x2fec16984c7050e) (w 0x644a18017099e 0xd9c410405d80ba 0x1d7c06783bb0762 0x19542cc82d305aa))) (q (q (w 0x48e08f85ff0996 0x261c05a83f11bdd 0x131c10c82d312b6 0x14240918e470502) (w 0x4dc4668077023e 0x25c402e89ed0256 0x26944ec89430056 0x173400c86d713c2)) (q (w 0x191400185ff0df2 0xae00b80010b82 0x1dac3c28b311291 0x144425b8ab5106a) (w 0x117c21c85f107ce 0xc2ff82d304a6 0xa0410c82050852 0x233c26580e280bb)))) (q (q (q (w 0x5b4399878080ef 0x333472980b501be 0x260c137811f082a 0x56c0078009001a) (w 0x1be42e6812b0996 0x131c00b8511096e 0xc2ff866b0c82 0x1fba091c02b0ed6)) (q (w 0x37bc19181cb0456 0xe042848b491466 0xb6c05a80df0e66 0x18ec1378ccd12ba) (w 0x27944f38989023e 0x1dac091897313b6 0x19ac263864100ee 0x12dc37c85cd0dae))) (q (q (w 0x191400185ff0a22 0xac00b80010b82 0x35ec4a44123812e 0xeec0c58a01018e) (w 0xec41b983630d0e 0x361c3af85d9019e 0x19542cc811f1636 0x26244c1895f12fe)) (q (w 0x144436b876b1172 0x5c00080030bfe 0xb2415e82d3012e 0x1914015805d05aa) (w 0x2eb4495405d8246 0xfe40da40cf81be 0x226447981ef1692 0xb0416682d708ce))))))))) (q (q (q (q (q (q (q (q (w 0xb6c4958399080a 0x142418e83230762 0x24f425b85e5019e 0x7bc02a4123823e) (w 0x201447980350f1e 0x117c212859d1a12 0x156c20e801b0b62 0x135c26c80510aaa)) (q (w 0x17342778821093e 0x191400185ff0df2 0x1e8c01580010b82 0x13e44168a4b106a) (w 0x47c36b8511096e 0x8b404684108037 0x5fc2f681ef039e 0x3042db864d1132))) (q (q (w 0x15cc2ea866105ae 0x120c214863f098e 0x16742cc88f30142 0x1b2c49e85c10afe) (w 0x48c067801a806b 0x1be42e686d7002a 0x1dac49780030a22 0x19142e080011276)) (q (w 0xec40dd40158056 0x8b46a785d70142 0x3344958411006a 0x235400e80c701be) (w 0x216404d84b909ae 0x20b441887b51496 0x173436b84f9106a 0x17fc28884b70df2)))) (q (q (q (w 0x24bc08f80170006 0x449d893d0ed6 0x11a423686450b82 0x6e01580150aae) (w 0x23cc6a781b90141 0x27f40f184930afe 0x61c06e8411103e 0x11b4459811f127a)) (q (w 0x136c050401d88d2 0x23cc24f81b900a2 0x28cc41485830f46 0x10f4157801d09ae) (w 0x6c21c85e50bc6 0x24bc00a85570e22 0x22cc49d811f0ed6 0x1b5c02e8945125a))) (q (q (w 0x144425b86f90b9a 0x170432280030bfe 0x25c01580170002 0x28200ac02b0eca) (w 0x1954164827d0502 0x6e3208b170cd6 0x181a00ec5ff1cb6 0xd600c828705a6)) (q (w 0x54a02ac019186d 0x19ac4ae88ef0c6a 0x26241698ccd011e 0x144425b826f00aa) (w 0xac32280030bfe 0x196426389e680ab 0x2b6c02a8035057a 0x5400b85ff128a))))) (q (q (q (q (w 0xbb454640358006 0x269c007826f029e 0x361a02ac5990b3a 0xa04263824b09da) (w 0x17fc00d86f100aa 0x24ba02ac12b003a 0x16ac0148e3b0ed6 0x10a431f86611afa)) (q (w 0x16643ff80550142 0x13bc01a801b003a 0xac00b80010bfe 0xac3b28003002a) (w 0x10a431f866e802b 0x25142cc80a08037 0x1d9457d801b026e 0x400185ff09de))) (q (q (w 0x5429a802b002e 0x194423e816a8003 0x400185ff0032 0x5e1de8404802b) (w 0xa144aa8b351501 0x195c1e5801711ce 0x19443238765033e 0xa1c09b81e70032)) (q (w 0x2e4169866b0c6a 0x5e00185ff0002 0x1e447383070f25 0x31dc2c7829f120a) (w 0x9a4146865f192e 0x5400b88470c96 0x144425b86f90b9a 0x79c00c86510c8a)))) (q (q (q (w 0xa1c2ff866b026e 0x400180b905a6 0x2e8c0d88902802b 0x157c06c8285035a) (w 0x144425b86f90b9a 0x79c00c86510c8a 0xb4c3358635026e 0x18042ff80010172)) (q (w 0xc8200bc003002a 0xb6c05a85090566 0x36040598953023e 0x5c472808f1016) (w 0x5430089cb1326 0x1b5c09b82d303ce 0x2e432286f90b9a 0x7fa00ac0010006))) (q (q (w 0xc32880150ed6 0x24ba00ac0010032 0x25143b58c9310d6 0x2c6200bc5ff1286) (w 0x4dc00b401b959e 0xc9c45c401d824e 0x23343b2876b119e 0xc2ff8019003a)) (q (w 0xfac6f3401d802a 0xa61358203011e 0x2e8c540866307d5 0xa4477828512ba) (w 0x44c325826b051a 0x19ac31a8c9313da 0x29aa015c65305a6 0x27b4142895d0716)))))) (q (q (q (q (q (w 0xd9420240358032 0xd447784f10386 0x191c24c849504de 0xa1c31a86530056) (w 0x641698c930cd6 0x7400080030bfe 0x20dc476402b802a 0x157406380d9038a)) (q (w 0x1ffc1b98365053e 0x12541dd82c51bfa 0x361c2bf859d0932 0x2c642ac8661162e) (w 0x181c3278c9305ba 0x6436b80170056 0x432280030bfe 0x16a200bc01d002a))) (q (q (w 0x13c42d884050792 0x19ac24a864708ee 0xf2404f895a8057 0x36404c890b1746) (w 0x13bc323802b11da 0x19ac3a28511096e 0x2fec16980ab0bfe 0x1da41228971002a)) (q (w 0x19140018943003a 0xae00c80170eca 0x207c3a385c30f0d 0x135c519804105b6) (w 0x1c45d1855512b6 0x23b406c80991216 0xac723864b0052 0x2ac4b88653023e)))) (q (q (q (w 0xb4c122866b050e 0x2fec3b489d11286 0x1b5c00b87450eca 0x12dc37c85cd0032) (w 0x191400185ff0a22 0x7400a85e10002 0x2c6c15085f68003 0x2572001c6ed0d32)) (q (w 0x10a421a401586aa 0x178406a839307de 0xa61348b44802f 0x105c20c84611085) (w 0xcf435982fa8057 0x124198403585b6 0x25e4000897a8083 0xe0c50f4055930a))) (q (q (w 0x3b4543405d8d66 0x23630986e880e3 0xa745578e5504dd 0x26e02b89428133) (w 0x1f6204fc5910ac1 0x123c0db40b399aa 0x15bc6bb40b588b6 0x6442b385528173)) (q (w 0x206c1a9895a8183 0x391c476844501ae 0x316c2b1856f0d46 0x31c13882b119f2) (w 0x27a400089b90a4e 0x113a067c9c70c4a 0x206c66f8a1d0442 0x3b621680c90d92))))) (q (q (q (q (w 0x44e26185631249 0x1194091c61b1285 0x44dc842d0a4e 0x179a093c62513d2) (w 0x256c2a583b10e9a 0x1f744fe80ed09ea 0x127c6be8d090f36 0x49c0288457008e)) (q (w 0x1b7c2f0842d019e 0x26e42938515023e 0x271c31289e90002 0x7744f640cf8872) (w 0x27f433f84f50ea2 0x194437f886d09ba 0x178421c80cf1876 0xd1428a811f0dbe))) (q (q (w 0x33e4e3862513d2 0x36744f683c11215 0x14542bf858f0b22 0x16b431289e9068a) (w 0x44dc85270ac6 0x178432886ff10da 0xd1436f8c3b0a2a 0x16ca076c62513d2)) (q (w 0x44dc81278a4e 0x391a095c62513d2 0x116c213801b0956 0x3b409589430c42) (w 0x27a400089b90a4e 0x48c22d40ed8c4a 0x149c06780ed085a 0x18944f480011372)))) (q (q (q (w 0x8644ad40cf938e 0x9ca076c6ad1876 0x1b410941238c2e 0x189400089e88257) (w 0x54e10d825e829f 0x311a0adc3af0eed 0x5b61698c1b1ca2 0x5fe38e85a10eb9)) (q (w 0x11420c3c12f069d 0x1a8c5d5418b8c1a 0x61c4b841918b1a 0x67e4f18b2a830f) (w 0x4c609d81311035 0x6c626185631459 0x3ec2958b6b1285 0x5f469a872c836b))) (q (q (w 0x6d44dc814f138e 0x26e40a789c70a46 0x1cb45f141b7836a 0x6dc07b80e70262) (w 0x6d44dc814f138e 0x6d61738ae08263 0x174a0dbc1311285 0x6ee6ee881b0086)) (q (w 0x1aac0768aef1371 0x71611d820a81db 0x72e14784990c95 0x73e2f483050b65) (w 0xc820e1c5c50385 0x1b8c3ee89fd16b2 0x7765fa8b7483af 0x2320f1c4a91631))))))) (q (q (q (q (q (q (w 0x15ec3e2408d8d7a 0x7be0368ce283cf 0xb3a0afc05102bd 0x12bc4ad41ff8102) (w 0x11344ac876b040b 0x84e1a489508417 0x54a10dc70b1255 0x86c4ae415380da)) (q (w 0x25642ee895b0eca 0x82e1058949089a 0x324a10dc28f17e1 0x73a110c2d30c1e) (w 0x148c2d941cf8a56 0x253c00089510b2a 0x73e2268959039e 0x90629085230751))) (q (q (w 0x9162268d6312b1 0x97c125c0450491 0xb2430b821504ae 0x8161228204842b) (w 0x12f44ad8a211429 0x11344ac86a70d52 0x1454109894e848b 0x84e22689590a2e)) (q (w 0x1cd404481a90399 0x10e43da8a030962 0xcec26e887710de 0xec431a81e90dfe) (w 0x199c47a85ff0e1a 0x32f433487590ebe 0x19540dc859911ae 0x1b642aa85a30ade)))) (q (q (q (w 0x11344ac8345040a 0x251c08f8213048a 0x14844ad81d90416 0x2264ae851912a2) (w 0xd643168c3d05fd 0xa1c49541a98a4e 0x16643af83cb059a 0x1a540d485a30caa)) (q (w 0x257410280890d0e 0x254c21980b48113 0xa1c3108adb0c9a 0x82c4a386d90a3e) (w 0x25644a7800112a2 0x214c10282d3089a 0xd1436c86ff10da 0x84c122820b128e))) (q (q (w 0x165416e89550b02 0x11344ac800112a2 0x2244a7892b12ba 0x2b6c0d641a9840a) (w 0xb7410285810bfe 0x253c00089510b2a 0x35ba0d6c44d12b2 0x24ac2ca81ad0352)) (q (w 0x2244a7800112a2 0x13a4226895912ba 0x73c12080148113 0x11344ac8089116a) (w 0x2262ce811a802b 0x1f944368d311bfd 0x24da0d4c11f10ee 0x4743d641ad8e4e))))) (q (q (q (q (w 0x6e609b8936823b 0x7361d5855108dd 0x270c3b285991391 0x16cc2b68563138e) (w 0x26b428785e903b2 0x73e0dc88c10a2e 0x15c433086551385 0x28dc102c63d0aca)) (q (w 0x1c5c2ff8601137a 0x28dc30a82048417 0x7dc01b42058e2e 0x14d424e88c101b2) (w 0x15c447181cd1386 0x27042aa85650aea 0x30a01bc225135a 0xdbc00a815501be))) (q (q (w 0x1ce427d80390d8e 0x11bc480864303e2 0x16c4460858f0b3a 0x16e401b8d991ab6) (w 0x292c4298205137a 0x21bc43687a30f0a 0x26b435586ff10ee 0x1c5c4c789c1044a)) (q (w 0xde10586d503a6 0x190c27d81e50ccd 0x193c09489c30ae2 0xdc4df886903c2) (w 0xde0e781ad12f6 0x24da01ccbad0029 0x2b6404540c38442 0x385c1df8e0a8253)))) (q (q (q (w 0xdbc2bb833905b6 0x542028967040e 0x270460a82d30e16 0x18042dc86d5131e) (w 0x14d400f88c1126e 0x1e144fc88530b92 0x21dc437886d0fca 0xf2c09486ff10e6)) (q (w 0x16e436a86350c8e 0x2b6200fc9bd0c02 0x24dc16986670eae 0x240406189bf003e) (w 0x73c2d885b50b3a 0x271c3b5897b0d4e 0x163c2d8401f806e 0x7c6ad89c30187))) (q (q (w 0x16cc29588c0803f 0x270c471859900ba 0x4a62b585630ade 0xce20aac39d0af9) (w 0x5520d6c0e10706 0x6b447185730ace 0x21dc3c28129135a 0x180416d840d067e)) (q (w 0x1c2c4df801512ce 0x24dc4e38221182a 0x25ec0e789bd003e 0x7e01b89c70ed6) (w 0x2b641ea82150795 0x4a618b893702da 0x4a44b3870b126d 0x271c3b5897b003e)))))) (q (q (q (q (q (w 0x2cd400a401f806e 0x270c2b2831a806f 0x18f430b829906ae 0x26b2094c38f0f3e) (w 0xbd41fb80e10402 0x65c4df40e191c6 0x305c09489bd0c02 0x1bfc49b838f0f3e)) (q (w 0x38419c8a9f10de 0xcfc356836f0742 0x24da070c5dd12ce 0x24da070c0e114d6) (w 0x271c0708015033a 0x9fc3b4876512f6 0x7e0e7801f1392 0x6ea070c60d064d))) (q (q (w 0x2674201819f01de 0x4a66668a650d9a 0x27b44f182ab0ebd 0xb641d8874d061a) (w 0x37fc191831d0afe 0x1f94436811f0452 0x145436b812310ee 0x86409888cd068a)) (q (w 0x145436b83450dfe 0x15c3668131119a 0x206c0778a8a8247 0x1354139825f008a) (w 0x333453281230bfe 0x3292091c0570432 0x1b3459a851d0c52 0x1154229803a82ab)))) (q (q (q (w 0x1b42fc881b19be 0x55451782370ca6 0x17fc32882d31592 0x7d4454403b8d9a) (w 0x1dd402880731922 0x13bc067416d8c22 0x33e02b8131119a 0xb4c139862d0a89)) (q (w 0xbe402086950c42 0x33c4b886cd05ce 0x25c2020c05713b2 0x15c10c81230252) (w 0x48e3048272819f 0x4a661d803b0dfd 0x4a410c8be903bd 0x7d414a87a110ea))) (q (q (w 0x14742e380c71152 0x145436686d7166a 0x23b40db88cd068a 0x102042c057010a) (w 0x8dc0aa41238246 0x2140c74131847a 0xcec436890b1bfe 0x145436b83450252)) (q (w 0xec61d81b7119a 0x147408088ed018e 0x6220cbc0570d9a 0xb920c4c2e705f2) (w 0x2143ed818f0762 0xcec0fa890b1152 0x31c08088ed190e 0x145436b8b350a3a))))) (q (q (q (q (w 0x4c4091803b1876 0x6244b88345023e 0x15c0db88cd0d9a 0xffc0b68c8c810b) (w 0x145436b82e50762 0x6dc4668345023e 0x1d8c30882c482db 0x63c37683d50cba)) (q (w 0x9b415c816d0afe 0x6244b8808504d2 0x4c40918c3b0076 0x122a042c0570d9a) (w 0x6a46ff89ed0afe 0xec09482f710da 0x8a44ec85150dae 0x6dc4668345023e))) (q (q (w 0x21402082a700ae 0x574077841a8077 0x33c30d80ed02a6 0x15c15c82350076) (w 0x8c201dc0850082 0xec0aa8197008a 0x214020822900ae 0x8cc11c81548077)) (q (w 0x214020803b12e2 0x181405f403b80ae 0x1a5411740418b7a 0xd8413740858d1a) (w 0x37bc08f8508817f 0x260a067c33d0d72 0x52076c6c904f2 0x5bc0c84123931a)))) (q (q (q (w 0x18468c41298d9a 0x271c0a789b88263 0x3424023846482ab 0xf041b4404795a2) (w 0x3062c880c082bb 0x3ec0b6c56b14d1 0x8cc1e941898a6a 0x64630881c4831f)) (q (w 0x54c0f7812b0c95 0x65e16986210cd6 0x17740cb419d8116 0x67e2ca8e5a832f) (w 0x328c197815b0759 0xbca0adc0490dee 0x125432541a9897e 0x18342238630835b))) (q (q (w 0x2aec1c3857c8377 0x1c8c239847b0b26 0xff414686670cbe 0x1bdc2ee8049079a) (w 0x101c16084f6838b 0x73658786f7038a 0x2e443af869d03b9 0x73e37b83d10b2a)) (q (w 0x73c37b81cd0351 0x6a628f81970376 0x73c0d481c5179d 0x147c0dd8197161e) (w 0x545928dde8353 0x71616680868377 0x73649b80011269 0x18840368191052d)))))))) (q (q (q (q (q (q (w 0x6462158473000a 0x7645f801d1181 0x1ac232818b0249 0x10ac23980050a6a) (w 0x6a40c881cc824b 0x6462b581d88317 0x366c004418b8316 0x11920e7c3d107ba)) (q (w 0x139422880230c1a 0x1400485631bda 0x15020e9c42f0a4e 0x1d9448541df8886) (w 0x7d668485b283df 0x10bc0e981df000a 0x376c44a41df8a4e 0x80608c82c302ce))) (q (q (w 0x1e8c10081ef1219 0x14428a86ff10ee 0x30ec00f827f1166 0x18540358d070bba) (w 0x18c4033845d0bfe 0x6740cb81d303be 0x177429380b9085e 0x151c2da4067839e)) (q (w 0x44dd406b8b66 0x54c32540b99392 0xb4c31083f50256 0x62c03381cd0bba) (w 0x1d9405c40678352 0x17740a9c1550257 0x238c00088e08317 0x270c00089b4832f)))) (q (q (q (w 0xf441ee8d9b033b 0xc5405041a98316 0x3400780e1082a 0x2861e883dd1b36) (w 0x2842ee8d391c8d 0xb0c6a341cf8a4e 0x1d9447741d38a2a 0x7be5b2801483bf)) (q (w 0x21dc3d181d303bd 0x250c36b85150dfe 0x17fc30a80511876 0x150422d845d062a) (w 0x74e36785270bba 0x10b400d86210a79 0x341c25584a703a6 0x74e29385dd0b66))) (q (q (w 0x77e0228043065d 0x73c29380a103a5 0x3a40bb41d38352 0x1d94466818704c2) (w 0x149c2ee8317128a 0x4dc0a8807681d3 0x74c07482d30c42 0x149c05085dd039e)) (q (w 0x8ec06540a18352 0x192c13482890cbe 0xb4c310828707ea 0x1ac05040cb8bba) (w 0x24da050c1a90a4e 0x11ec1ee81130196 0x17743b289c68197 0xf446cd40e99392))))) (q (q (q (q (w 0x28406589c301d2 0xc52050c0670352 0xbe4331864b085a 0x18842ee82e70d9a) (w 0x32e29382d307ea 0x116c6be844301c5 0x38e293842d0226 0x192c1468c9709f9)) (q (w 0x541a588cd01c6 0x188409b85dd0196 0x22c16983f5050e 0xa3464b812a8197) (w 0x38e2ee815505a6 0x9cc365832d0131 0x1243258585199a 0x741a5801501c6))) (q (q (w 0x188409b83f50196 0x1774050808b05a6 0x22e20b845a803b 0x2660a5814309a2) (w 0x34007841508b5 0x104c04c80310546 0xa8a050c6f70a3e 0x147c0a18b8b0062)) (q (w 0x142c00640318dee 0x1bdc28f814b0212 0x28401885308197 0x76033801d0196) (w 0x329c351814b14a1 0x191c1bf40318a3e 0xf1c02483cd0f3e 0x52c53080310143)))) (q (q (q (w 0x11cc050403188e6 0x50c2648a170666 0x1784018847505de 0x56a018c6f70a3e) (w 0x188404781c50132 0x24ea047c51f0bba 0x2762047c08f0c1a 0x7140cf85dd02d6)) (q (w 0x1146894099811e 0x33145c586a3082a 0x2642238a5501aa 0x147c04781c50092) (w 0x52c0a184748093 0x5b2018c0310092 0x1c2c0c540498a4e 0x740188191039a))) (q (q (w 0xec4a1401d80ce 0x2332018c9c702aa 0x15c00f403b836e 0x23e011847880cf) (w 0x2662b985670011 0x2f1a050c28d0c95 0x1f4c01a40cb8a66 0x17201ac33d02c6)) (q (w 0xd202ec0d702ca 0x23fc1c180d583d2 0x38e17a81bb11c2 0x3a626481410a0d) (w 0x52084c3990029 0x166407c412b98a2 0x79a0a0c5b30b6a 0x5020a8c22b045a)))))) (q (q (q (w 0x1f5c49b41418a4e 0x25140a089350002 0x26a0a0cc231282 0x25040a089370eca) (w 0xd4443c409b9846 0x50404d851f0b6a 0x147c5da8c231282 0x40400a409b8136)) (q (w 0x50635982ca8203 0x56e32b8c690eb5 0x520b1c5a50fd9 0xbac00a40f381e6) (w 0x5ae1d1801482cb 0x520b6c2110029 0x87400a41878622 0x6a619b80148317))) (q (w 0x520ddc30f0029 0x3ec00a41cd872e 0x73e189801481f7 0x520e9c30b0029) (w 0xbd408241e793e2 0x3f607e8014820b 0x52075c0eb0029 0xe781ce))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8120885333),(1,77078282337941882249027756),(3,65289890352962715876794501),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,1474612),(11,15504023767),(12,16979255381),(13,1135037963552194757),(14,12953510009),(15,14362288214),(16,972878135497531540),(19,9150409306713055330424),(20,1135012671898640540),(21,65289927048272686871511094),(22,139649050722388),(23,6235476935654773530676),(24,9298122889584891101305),(25,9150287705672744869909),(26,2535519096039289704697708442468372),(27,106115557081140),(28,17114341428),(29,138550612819992),(30,9371603588666186735681),(31,309521886043736398337828888605),(32,127008962420909),(35,8560325200725570928839),(36,14295867540),(37,118758464233607),(41,17614360255194815450199046304487841801),(42,1117010369560707136),(43,2072663),(46,2535519094830290084594336280002568),(51,16980295801),(53,1794264),(56,9003002018649833971859),(59,70125741236895720705867800),(60,14899962013),(61,38365811920806453636391324482660539411576364630033),(66,7785390790851347792020),(67,127557107581101),(68,140202028032157),(69,8560262135482682491012),(70,16711983319),(71,932327046280978566),(74,932349587141869713),(75,1491011),(76,121509860581509),(77,168),(78,131402243891334),(79,120411020501151),(80,1135037413527748797),(81,9408663735840825090183),(82,6678482549341814923397),(83,716152064741277831),(85,15503843504),(88,1117014217448464504),(89,93391585744695292663595016),(90,8560316192426804543686),(92,1144031967324389497),(93,127008962437301),(95,138001394286764),(96,1126020317460029597),(97,17114562779),(100,972894630655205523),(101,2040039),(103,160630891486083492514140404995917533618196),(104,76473634987712128990503090),(105,574473397201542190603923783812),(106,20770972434753861260879126160298131476),(109,9002984002601855688837),(112,17114652865),(113,35227746895292722031784763275075592214),(114,70126147164368727669645445),(115,84122639949876),(116,9076798002144061153427),(117,86321663205428),(118,69823915673432424395046976),(120,761194658957279365),(121,86321931657268),(122,117111142981785),(124,121510330745000),(125,117108257234996),(126,86321663090740),(127,8449599696438547423365),(128,117108525670452),(130,5756068780064155664437),(131,67102135271649454511538321),(132,106115556941876),(133,1032478869355378396349382189109),(134,48060594305461619596001413),(136,6896593729266642468369951993012306),(137,15369724117),(138,1117015316825890936),(141,14899912861),(142,16980418753),(144,631406548532830796058300022920),(145,9408969986661927780404),(146,117661502742661),(147,1818837),(148,7859128211055597133957),(149,1098981675117879348),(152,118757927362695),(155,1384601),(160,93091900066591641499508756),(163,14429708423),(167,138546787311701),(168,17614360242809067532637432951517421589),(169,1144052858180239481),(170,138552828133500),(172,76775866442592144233513108),(173,1148555360443662511),(174,2576153248049226785699225850290196),(175,127244497174535090051661844),(177,1148553159339507871),(178,12013690932),(181,103915459944500),(182,95119098552372),(186,16980582615),(191,1148553159608090783),(193,9076667382909313130665),(194,703177750965524787600768081940),(195,1098976176620339252),(196,117111747158169),(197,95118292983860),(198,6936791010669057196179),(199,1103486374592766121),(200,1745101),(202,9408839397670124757139),(203,963886878959804444),(204,139102986395829),(205,135255434215631),(206,8043744303019680432249),(207,140202162446508),(209,1148557007630278815),(210,995397782834733202),(212,1107989974219931700),(213,6235476935654840655957),(214,1135037413527888044),(216,120410818912409),(218,968374537346662550),(219,138550613057660),(220,14362550358),(221,1098981675118002228),(223,923324245609709713),(225,66497967581814809926279308),(226,127557107720365),(229,138554371768461),(230,106115557072948),(231,9002857882567748780084),(232,8191327264457945718919),(233,103365100077108),(234,139103053660244),(235,1022565072027804383796517068822),(236,1802453),(237,127008962683044),(238,74357756485899307592335528),(239,104465886683271),(240,17114652891),(241,9298203973621382742215),(242,12819341489),(243,846769649215381556),(245,1040432131183157383),(247,12953509940),(250,1035946675913941126),(254,136905573720233),(255,95118293082254),(257,14698143901),(260,881448370804924729788666847237),(262,127557845942407),(263,1794201),(269,130302598029444),(271,5829873724570430832665),(279,74357940782199410422628500),(287,855784546259615879),(289,309511609399492896150295822365),(293,1035927981531652233),(294,6678405983748827086872),(296,136901480063129),(304,12282175623),(306,74961259836229473207877752),(307,5608377720133963186200),(311,12483674284),(314,1144036915261579422),(315,1148544913740587177),(317,7822243731756700311687),(320,15369609380),(325,16980304025),(328,1040432131384615062),(333,93696104744499372399779865),(335,819741999438700567),(337,119861197504711),(340,1148554259388268664),(343,302092432050355293726123016211),(347,15620214017937585642841472216059789332),(349,140202162667718),(351,9076843046387410395302),(366,140203236507817),(367,1040435979809628329),(376,7748474768760792842387),(382,1144019320927789214),(384,139103590703292),(396,129757943029935),(399,140202498261207),(407,104465886920854),(417,7895967656007152246870),(428,14899970261),(429,1139547059529613432),(430,824254950418931862),(431,93091900341310668878880793),(436,287228385538451353318900047892),(437,157906306158334445960426050175500414033940),(441,15570821309),(442,15620214017937585642841472216462467092),(450,2040023),(452,631425591512809682869272420472),(454,106115557081245),(457,127008962699471),(458,1103503968993730758),(461,810733705035423879),(463,1099008066954502308),(467,12953493663),(473,117658012811350),(474,1044931881714360377),(475,711647910324084761),(477,864777999537676313),(481,108312969494662),(484,106115691282591),(485,140200686117036),(492,105015642783903),(498,135254360342735),(499,864774699728445464),(506,15839133865),(513,959367338091946117),(517,855784545857036423),(522,108311694327940),(523,109411205955716),(524,116008275722372),(525,124804368744580),(527,1761487),(528,1761439),(529,16711983257),(539,1026937276964839556),(543,76775349870719781284741294),(549,1044961022799421573),(552,1035945575865442438),(556,2039961),(563,9408654724793481027741),(567,9335034403677772824780),(568,869299193499730077),(570,112709740839044),(572,113809252466820),(574,1148556459015700687),(575,120406322233476),(576,5152348602382944499075917903282326),(587,140204712845519),(589,1121496923200757896),(593,1117014217918627960),(594,9335020892324705124484),(598,139102919524567),(602,11342651540),(613,140203303493808),(614,981902380739747986),(617,116008745582729),(626,990910679573102740),(627,972870438513442949),(633,77078356052838589461323934),(640,140204712845502),(641,7895918115861831000198),(642,999917878961578119),(645,14430101654),(646,8191322758108935544991),(662,262474421489161483201370275844),(668,38386604889070058491584537),(671,314463369556634417250026561567),(673,1112516666678870180),(678,9335097454622311760048),(679,93998484012079937745469490),(692,9335097456271780536496),(700,136899466543252),(707,118209782268051),(723,9076694401208206639236),(727,9408708752593296326708),(733,127556637630600),(735,15436906723),(741,140204444647637),(743,1035927981732978822),(744,136347764326487),(745,6752301057431852613767),(747,2393539760489989256428764312944665),(750,16980123831),(751,7822243730107432730708),(756,14497259725),(757,7896021699202881994838),(759,103371385288826814867349526),(761,2535563671855448907461402672087084),(762,824242854582845526),(765,815237854485725320),(766,1135043454063018049),(771,1144052856703139961),(773,139103791849648),(780,2040037),(782,2040024),(785,846763051743076492),(786,16913473660),(787,8596943904965699231829),(788,117110606307475),(789,14899912909),(793,1144052860663316666),(797,127557241798831),(804,1144050653183541313),(805,1135037413527748780),(815,1144045712428351662),(827,157906306158329487247986210662206088093716),(871,1745053),(884,136905574121687),(896,16712007895),(898,1117011468669395064),(899,959366238378950809),(900,16712122600),(913,1144045712428294318),(925,1139538264443338916),(928,815247201072816281),(929,11363577188362450542617),(932,1035937327917416615),(943,140203706269886),(944,125355601207437),(956,93694961046367352297766943),(963,124826092412252981700476978),(964,2435051291319650533380),(976,3514649),(983,3547421),(990,1148544911861424294),(992,106114684592287),(993,140200686092471),(997,121509860581523),(1003,2089175),(1006,3383607),(1013,1139511323186667673),(1017,1116998269227999352),(1022,84122707067025),(1023,140200551833772),(1030,1139547059999326328),(1035,954843394345042004),(1036,864771401797632064),(1037,1134987379439861884),(1038,1143994578694602878),(1040,215427259092119380839597547540),(1056,963850593599782998),(1059,1035947774888738918),(1060,684627416702812184),(1067,3449191),(1074,657604719426961424),(1084,138549740429433),(1087,3121473),(1090,3137817),(1112,1802455),(1117,815235655193903188),(1118,125908578640008),(1150,711649014467035166),(1159,139103120842965),(1160,125908376821907),(1161,15235457229),(1162,127556503412872),(1164,1117012568181407864),(1165,15369674888),(1190,968374537145360519),(1200,125908578640070),(1201,887309742174822532),(1211,9150409303414520447096),(1217,981897982156210240),(1231,130857454837965),(1233,1116972980930379896),(1235,140202699489415),(1274,779213455781740692),(1276,3416421),(1277,1148536666665402575),(1278,3383639),(1291,1148536666665402518),(1293,9002984002601855647877),(1294,972894631594729605),(1298,134702322122872),(1299,108203214782563847118823494),(1300,14563606552),(1307,139105000005852),(1314,1148518521434792086),(1316,1148518522240098454),(1317,3416405),(1324,1818717),(1327,9150553435095270719608),(1329,689132662241525788),(1333,12953551017),(1334,9150274193224595308596),(1341,136903694672053),(1342,1098981675319402643),(1354,9335183005420965167254),(1369,140204444647656),(1374,7785350250756039655556),(1377,140204444647640),(1382,1121499673590669476),(1388,12953567401),(1394,106114214838408),(1400,74357940935341591244529842),(1403,139100905971886),(1405,1818777),(1406,1121496924677243028),(1415,12953510045),(1419,15973810349),(1420,1135037963552194764),(1428,1148518522240204950),(1429,1098981675453816996),(1433,959366238379032733),(1435,103915996954781),(1437,118760544739464),(1438,1098977826827509908),(1444,19275672138467955724196192034754838548),(1445,19275672138467955724088101795205906440),(1447,136348636741648),(1450,93694961046367352297668639),(1455,75566940623001156706558099),(1456,63475357754257671850197139),(1457,959367336615452819),(1464,16712007833),(1466,74357424264358147099312296),(1467,1148518522441482390),(1469,113260906135695),(1475,16711868597),(1482,2393611563733162676467502080507924),(1483,1148555360443285663),(1484,56826376422338053885018252),(1498,14497276111),(1499,70126147096801536703266948),(1509,77076068480927015890034836),(1517,103366240837765),(1521,118207768871048),(1532,1107986125795221654),(1533,138551351042169),(1535,1040435979809628310),(1537,1148518522441531542),(1538,93091900089111838659616788),(1544,954848893111279751),(1545,1116972981131706488),(1553,249),(1555,5608458752490387791896),(1556,1148518522441425049),(1558,9408947485157673500831),(1559,140200686051504),(1561,9002835366219214913669),(1563,139654889152577),(1581,1031443076219551892),(1582,16711868629),(1586,968373436358566035),(1594,1785012994253444884350391602585608),(1609,140203303690416),(1632,17114652848),(1639,75566940623003356736667826),(1644,1148544913472209071),(1645,4949472500775113761823840569344148),(1646,96216999379084),(1648,136354877857879),(1651,824251650810216583),(1656,96217938927756),(1657,140202632143007),(1659,102763306749625409193877529),(1662,1148557009576632508),(1665,1144052860663316671),(1669,9187451443338951557268),(1670,118759403757701),(1671,136905573990611),(1674,972877035583185029),(1678,118757524668551),(1690,972895729159970963),(1693,17114800372),(1694,16712122597),(1695,21103888044648668034536139977004335124),(1696,21103888044648668034536139977004359700),(1701,136353804632183),(1702,118757524684935),(1703,14899847325),(1708,8744801651410700239046),(1717,157906306158329487247986210661656198062100),(1719,14899970263),(1723,990910679572783237),(1724,1040435979809603750),(1726,8818588628805050089668),(1732,140204511650014),(1741,17114456254),(1743,8560104494653659848837),(1748,117108257128581),(1753,10268885140),(1758,14765695129),(1762,140203706007711),(1763,106114684666013),(1768,999917878961954963),(1783,11437373172956055117849),(1785,118757524660360),(1804,140204712583327),(1824,54709649410832983379918876),(1827,1135026966690889852),(1829,140203101913263),(1837,140202632208556),(1844,1031427681043259561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722678 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52077c0ef0029 0x40c00a40f781ee 0x80636080148207 0x52102c6c70029) (w 0x1b2c00a42078d9a 0x84618480148417 0x52109c2170029 0xba400a421585ce)) (q (w 0x8761c88014842f 0x88a10cc2190029 0xbd4113422185ea 0x89618180148447) (w 0x52113c3a50029 0x2cac00a4231944a 0x91656680148483 0x52131cb370029))) (q (q (w 0x2f6c00a427195fa 0x9e6614801484e7 0x5213ecb3d0029 0x300c00a427f95ee) (w 0xa1e5fc8014850b 0x52146cc650029 0x287400a41a38346 0xa4e5998014851f)) (q (w 0x5214ac4810029 0x343400a429799b6 0xa7645d80148533 0x52150cd9f0029) (w 0xbd45db42a58e0e 0xac669a8014854f 0x52159cd150029 0x2a5400a42b98806)))) (q (q (q (w 0xb0e3f580148583 0x52162cb770029 0x2ffc00a415982b2 0xb3627980148597) (w 0x520c1c1830029 0xa4400a424d849a 0xb3e23380148523 0x520c6c18d0029)) (q (w 0x2f2c00a42d79cd2 0xb96720801485b3 0x52173c7410029 0x112c00a42e994fa) (w 0xb7e16f801485d7 0x520ccc1990029 0xe9c00a40a5814a 0xbde53d801485e7))) (q (q (w 0x52128c2510029 0x28c00a42f98bf6 0xbee5c380148147 0x52064c0c90029) (w 0x8bc00a42ff8c52 0xc0e17a839a845f 0x5205dc0bb0029 0x6d400a41b18362)) (q (w 0x6de0db8014836b 0x52182cc330029 0x17ac00a403b8076 0xc60188014860f) (w 0x52042c0850029 0xbd406941298252 0x6260c4801481a7 0x271200ac0410029))))) (q (q (q (q (w 0x32c4d84041803e 0x4dc04d42f5936e 0x1c7c10b86a4826f 0xc2e16c82de8613) (w 0xc3628984b719ed 0x73e10b821d039d 0xc3e20f851f0e09 0x27ea132cd7704c9)) (q (w 0x2122188c4c10a36 0x129440d402b8056 0xc5616983f48627 0x15ac2b1841f001d) (w 0x1414047431b83b2 0x2502047c4e108ba 0x10c59d894510f2 0xc6c0ec856d029a))) (q (q (w 0x1104285831118ba 0x13041f286f70a3e 0x23c50d8478829b 0x23e22083950982) (w 0x76428f814d028e 0x23a0a3c5930636 0x147c2c9814703a2 0x3e2047c31b03b2)) (q (w 0x105c20a845b0c42 0xc6c047800d0012 0x147c0ec85630ad6 0x15942b882a2811f) (w 0x51e07b81d281f3 0x1bbc38e859f0eb1 0xb6c19f8322829b 0x53e00c814e83a3)))) (q (q (q (w 0x76613782ed0665 0xc462b585631305 0xc6e3438697030d 0x16d20cbc19711d5) (w 0xc76239847b0afa 0xc8e5da880d0b69 0x22f2192c43f086d 0xc9e48884d30a5e)) (q (w 0x119422d8061082d 0x14bc19380db0c2a 0x18621686c91222 0x3c12984a90cd1) (w 0x9414481050442 0x1a542a185d518b6 0x18421686c90d26 0x246c2b581130c2a))) (q (q (w 0x94007841681b7 0x66e2de81db0336 0x7d20edcbfb0c0d 0x44c2b580db0336) (w 0x36e04789611236 0xc0c06980631235 0x185403080db000a 0x1314072810481a7)) (q (w 0x34c27184e50d3e 0x1854030842d0d92 0x1064031846480c3 0x138c07f8071054e) (w 0x18430a842d0d92 0x22a030c0610ade 0x10b403080c90c2a 0xbac34f828e80e3)))))) (q (q (q (q (q (w 0x10b410680708117 0x18630a80610116 0x18201ac11f0069 0x86c05440618a4e) (w 0x22e18c827e80e3 0x71a054c0571389 0x1e22064c07f01fa 0x1d9c0a740d3856a)) (q (w 0x3640fb836a81b7 0x53c2af84b70a26 0x3fe42b8a2681cb 0xc5416985691ab1) (w 0x147c256808f0c42 0x1002089c09b023a 0x19c054411d85fa 0x211a033c1131846))) (q (q (w 0x2712089c9190196 0xecc460419b9846 0xba409589a2838f 0x6a41ae868704c6) (w 0x98a0fac40b042a 0x3f40f38305031e 0xcc20c7c1f5004e 0x7d610a86f105b2)) (q (w 0x233a10dc2df0135 0x94e45c82218ed2 0x26a147c7651195 0x308c14742a78c2e) (w 0xf4446785dd119a 0xa46148809a851f 0x26a147c28f07cd 0x8ec04d42d785ae)))) (q (q (q (w 0x165416e809a85bf 0x2594000896685bb 0xbf629184e685d7 0x26a181cc230081) (w 0x188404d43158c1e 0xc9e109809a8633 0x26a196c25f0135 0xbf60dc80f705fa)) (q (w 0xa2c19bc765036d 0x148c15882fb1346 0x148c15885ae8517 0xbec145881c85f7) (w 0x26a145c5230562 0xbf414542b182da 0x17c04d428b8372 0x8f611e809a80bf))) (q (q (w 0x26a10cc2190135 0x148c6a642fb94d6 0x4ee0dc828b0276 0x6e60738165030d) (w 0xdb2145c2b3114d 0x95404d42fd842e 0x8de11b809a84ab 0xce6344869d0375)) (q (w 0x16a219dc2b10795 0x12d404d431d863a 0xd26017809a867f 0xc720c1c1830135) (w 0xcda107cafb041e 0xe405c431d80ce 0xcfc07d84ef063a 0x804561431d8276))))) (q (q (q (q (w 0x3ec53689bb0a6e 0x2dc42ff8348866f 0xe44f589e50276 0xcde19f831d066e) (w 0xd6c1798535041d 0x3cc09d84ef08b2 0x1d1418e833f01f6 0x187c04d413b866e)) (q (w 0xc7656c809a841f 0x26a19bc5250c39 0x2b9404d425b84b6 0xd2609e8284867f) (w 0x98a1a7c3cb0809 0xd4610a83310466 0x7721a9c2b90135 0x371428785ff0356))) (q (q (w 0x232c1008ac31566 0x231c37882150002 0x81c2e541ab87c6 0x4ac0148b7483bb) (w 0x1dac4654029842a 0x23040d588bf03ba 0x6a470c803b0292 0x2e620d5c6f107c6)) (q (w 0x9ac0b580810c46 0x5ae00088be8103 0x9bc42480bd05f9 0x8cc04081e70672) (w 0xb640fa81a906a2 0x77645686f1049a 0x1ffc163816d0ba5 0x77411c805b0662)))) (q (q (q (w 0x7b40f988930136 0x1bc410a81ab115e 0x6ae09e8be280b7 0x2384474802f11c6) (w 0xbc0d5890083bb 0x7740f6890711fe 0x97c15282e70bfe 0x85413482c702da)) (q (w 0x14d4159402f80de 0x4bc05181ed11fa 0x16c13c802f050a 0x84c13881968357) (w 0x2dec05640a5814a 0x1be037847905aa 0x1bc07b82b90149 0xa14198812f0356))) (q (q (w 0x85401787ff0692 0x16c05182790de2 0xca41a88196805f 0x5cc1388121027a) (w 0x84c15c8069028e 0x1be378821501ee 0x29643281f311f9 0xb641008207032d)) (q (w 0x148c37881a9045e 0x29409780e702ee 0x28c13c83ed00de 0x7e40f6889680df) (w 0x9e4017806f0147 0x4484402f80b6 0x26a02dc90111fe 0xa2c4d1402f805e))))))) (q (q (q (q (q (q (w 0x258c07a85de80df 0x29609781390022 0x29415981291141 0x2102056ca6302fa) (w 0x2b400088a30566 0x4e409e82f700de 0xf8c0d440ad825e 0x7dc0f886f111a2)) (q (w 0x3ac47e40f5805e 0xa1416c82390316 0x26c0d48a49066a 0x7c4378821501ea) (w 0x1a2412040f5805e 0x8cc167816d172e 0x1bc410a83510662 0x34ea090c09b07c6))) (q (q (w 0x8cc0fa41478402 0x447f81010526 0x240404d81471212 0x16542d84147842a) (w 0x5b46cd809882db 0x23f407e80810ffe 0xedc0a381430296 0xbc0f880f50242)) (q (w 0x2acc31380288243 0x23840cb85130402 0x238c47486f107da 0x51409f801106a6) (w 0x23441f18e190292 0x7c40fb80f50242 0xf8c10d4029805e 0xa84182402f8052)))) (q (q (q (w 0x1ef4307868b0b4e 0x8ec378821504ee 0x74a07ac0290136 0xf843ff826313ea) (w 0x196c2cc87628243 0xa5c0e086890f96 0xeec61388ae828f 0x163c2cc800f037e)) (q (w 0x51c131865d0ebe 0x4bc05e830b0242 0xfb410a80f5016e 0xbc01480bb0de2) (w 0x7dc0f688ae816f 0x2ec10f88ac8177 0x65c29580ac81eb 0xa406581ed03e6))) (q (q (w 0x2b601780b701ea 0x225c47f852b0565 0x240447e81f90002 0x2b407a82e51212) (w 0x2dc07a81eb025e 0x32c3a28215062e 0x1d8a056c02f0052 0x2640d2865b0e3e)) (q (w 0x26603f80c9037a 0x26604c8cd904c5 0x99c1268893051e 0x7c40f988cb1092) (w 0xa406586f10e8a 0x2ec0a581430b2a 0xbc056813d01ea 0x2043ff8098816f))))) (q (q (q (q (w 0x22bc47e83b701fa 0x50c0a580f5016e 0xbc056813d0b2a 0xa414880290de2) (w 0x440f688fc8053 0x2402017c0f701ce 0x16a040c8ff0002 0x14dc291819703da)) (q (w 0x19444b405b8a56 0x26646888fd03f2 0x7cc00880651129 0x5f4097809903da) (w 0x65a04cc1771a3a 0x6d402c86eb0146 0x9ec025817b066a 0x16c04c80fb005e))) (q (q (w 0x4450402f842a 0xc1a025c8a3114e 0xa7429189a30002 0x5ec24d80f701ce) (w 0x246202cc13502e6 0x11fc12883070002 0xa7423a84790056 0xc5c07b80e702e2)) (q (w 0x1ff4025402b82ae 0x14dc291819703f2 0x16401580210a56 0xae017813504c2) (w 0x3c40008ce7102d 0x14ac17c809b0686 0x2145b080210a46 0xac09a80f307da)))) (q (q (q (w 0xcd4343827c8043 0x8540ef804507b2 0xf6418d81a8805f 0xbc4d1818b004a) (w 0xbe40428b610042 0x3cc1f681350af2 0x3cc6d940218056 0x7cc03740258056)) (q (w 0x4052402f9212 0x7cc04040598bea 0x16403281290096 0x4bc0b78251005e) (w 0x69c012813d0272 0x30da010c0210056 0x192401582c30052 0x6dc010817d0a6e))) (q (q (w 0xa401582c301e6 0x80437581588043 0xae4a6809a804b 0x7c401080290441) (w 0xae10a802a805f 0xbc01487691219 0xf0c0a2823e805f 0x2d8c275831b07be)) (q (w 0x8542b781010526 0x2e2025c6950d0e 0xbc02580598ed2 0x6f2025c6f70052) (w 0x16e03f8273021a 0x162032c045014d 0xd4404d40598052 0x40414981bb07be)))))) (q (q (q (q (q (w 0xbc10a8059040e 0x2af404d40598096 0xf640c585a70a1a 0x5242cb828d0352) (w 0x854017804b00b2 0x24c03f8cdc805f 0x12c61180268097 0x16607e805a8097)) (q (w 0x1a942378d0316e9 0x32c10086eb03fa 0x106423a84790836 0x98c02c802708fe) (w 0x5140a482150526 0x232a013c04b027e 0x7f2025c90903e2 0x12c02cc09b0402))) (q (q (w 0x840178029004e 0x2124182809a804f 0x22bc0a2813f049a 0x232c449820103e6) (w 0x9c01781a70042 0x7ec61188a680b7 0x9e017802700b6 0x219402dc2390135)) (q (w 0x9419a80fd01d6 0x8540fd88a70dd6 0x1be013802f0052 0x9419a805b0499) (w 0x1bc012c8cb0dd6 0x69c0108029042a 0x92037c027005e 0x69c0108029042a)))) (q (q (q (w 0x192012c027005e 0x34f412382950ec2 0xa1c131824503fa 0x32c10086eb066a) (w 0x9c01483ed042a 0x20c053406580de 0xf6408381df022a 0x246203fc09103fe)) (q (w 0x91c0608cf10106 0x2540c786910d2a 0x1fc0d482cb065e 0x62c0c689a28103) (w 0x2041ef83d904c6 0x7c4032890900fe 0xbc013806f004a 0x23ac0fb88ca804b))) (q (q (w 0x7dc3b488ee804f 0xfb412980250052 0x902014c0210052 0x164013402f8562) (w 0x8601080250052 0x206a012c2590135 0xc4c420402980ae 0xf440c40298052)) (q (w 0x106420b80670576 0xa423781751346 0x206c23c847508fe 0xf6186814e8053) (w 0x58a02cc6d903a1 0xd0407240658dde 0x1fe047854c80df 0x22a040c6e30bad))))) (q (q (q (q (w 0x37c06740838e6e 0x9f405f8338810b 0x26a045c69d0d12 0xb4404d40918592) (w 0x256169809a8127 0x26a04cc2d50135 0x93c04d40a3857a 0x1ce039809a814b)) (q (w 0x26a03ac0750135 0x18c04d406980d2 0x29e119809a80c7 0x26a056c2350135) (w 0x95c04d406d80da 0x26e12e809a816f 0x26a05cc51f08b5 0xc6405c409b812a))) (q (q (w 0x117205cc415082e 0x105420b852f00ea 0x11e405c819c8177 0x2ec05fc47508fe) (w 0x2ec22c89a28177 0x4640f482b68177 0x1d9440e859d11fa 0x15fc05c88410a2a)) (q (w 0xe0c05d884901ae 0x343c68540b98052 0x2e2060c4150d7e 0x4406089a30696) (w 0x2ec42486cf020a 0xf3c18e40118b66 0x4629380108173 0x308c4d140bb817e)))) (q (q (q (w 0x285a05dc0bb017f 0xe440e40c18a3e 0xa43b587651032 0x116a014c0bf0176) (w 0x2ee23e84510a4e 0x612057c099015d 0x9ba064c8eb0066 0x3012067c0910146)) (q (w 0xc6423140e586f2 0x1a46d440f180ea 0x4cc096802881e7 0x3de0c982f081eb) (w 0x3ee3e887dd0535 0x40619685cf04b5 0xbb419780a704dd 0x2fa082cb290ffe))) (q (q (w 0x292452282ef00b6 0x33f40ad827e817f 0x41e10287170c86 0x18c18c805b0135) (w 0x9bc158832c8137 0x2da086c0ad008a 0x9241e581158562 0x25401b87c30802)) (q (w 0x100419d81d28243 0xc5411b82be8253 0x340078028825b 0x15c42b280098012) (w 0x3e0338978801b 0x86404183010e75 0x22c400f4083854e 0x107c006412f80ae)))))))) (q (q (q (q (q (q (q (w 0x4be02b801f025e 0xa9c32080910cd5 0x4bc3eb81da8267 0x5543b58054826b) (w 0x4e609786f9026a 0x391c09ec31908f9 0x76c1ac862b0ac6 0x4e409780610ed6)) (q (w 0x163c0c88e46828f 0x76c3b581470b32 0xc420a3c12f0272 0x1840ed8359027a) (w 0x52e0a38139025e 0x184293820d0175 0x163c4c184270632 0x4d40a3814b0b32))) (q (q (w 0x2ee09781db0272 0xa09ac605133d 0xe3278c93162e 0x244c23280a50bed) (w 0x3b44c185270036 0x1d642ca859900aa 0x51c3068cc10006 0x2ec0f0864f0dda)) (q (w 0x29609786f903b6 0x30a05dc10d016d 0x14ac2d940c38ac6 0x436097815281db) (w 0x27e04f859b0011 0x1f74012822900b1 0xd7c02e87d100a2 0x3c202cc2db0696)))) (q (q (q (w 0x38418c8535008e 0x405288bf15f6 0x3b2023c7d7003e 0x3cc6f98011134e) (w 0x460c8852700ea 0xc6404a80c300ed 0x29402381910022 0x1e40ce40118e8a)) (q (w 0x11c41a78757038a 0x195c26580a5071a 0x162023c7d70cd2 0x11c0cb80e30f82) (w 0x25400e82eb023e 0x4bc37c89b90632 0x4428a8001014a 0x22008c7d7003e))) (q (q (w 0x64409385990b1e 0x22008c011003b 0x107c03585b5092a 0x12ac004401f8a3e) (w 0x149c0c8812700d6 0x19a4335801f021a 0x11e0528319012a 0x304409040118022)) (q (w 0x195c01b8dc70252 0xc6404a80e10cd2 0x11c05280110276 0xac405d8120808f) (w 0x35f4213864b04d6 0x18429380e10cae 0xc6404a866b0cd2 0x440978047011e))))) (q (q (q (q (w 0xdc17f4059814a 0x114155806d0052 0x16401680b7065a 0x1d9418c80950cd2) (w 0x44052812f0062 0x46023808f099e 0x2c6404f84ab0b51 0xb62f485b300d6)) (q (w 0x11614182890659 0xbe1028227005d 0x11e6cd817f0011 0x16619481e504a9) (w 0x13e12d804f0201 0x17604980730659 0x125c083814d0011 0x1ffc067811480d7))) (q (q (w 0x85416f8d7907b6 0x85c5784077862a 0xb8c25d878680f3 0x78409a80088127) (w 0xf640ec409f8c9e 0x2ee2918322814b 0x35c19e80b30281 0x2c42d840b38706)) (q (w 0x2ce08b80b28187 0x38e18a82df0769 0x1b419683c308c9 0x19aa076c3190052) (w 0x261404a8319003e 0x1fa079c767003f 0x147c256860b0546 0x35bc07c80b480ff)))) (q (q (q (w 0x43628f832281f3 0x242407286e101f5 0x4cc0cf806512de 0x5c4eb80f313d6) (w 0x26dc06f810d13d2 0x5e00f88cb011e 0x19600f810d0bf9 0x3a4079c09101d9)) (q (w 0xa6c4848cf3185a 0x39437087d10fba 0x165437789e912de 0x2d422482dd13ae) (w 0x5c03289eb063e 0x37c08683190a3e 0x7c465808f136e 0x67c6e880f2803f))) (q (q (w 0xc7c05a8449003e 0x5c03289eb0b2a 0x4dc047851f0632 0x92c1964017870a) (w 0x17444e2401f816e 0x35c06a4065802e 0x2a600b80a8816b 0x184293801d0059)) (q (w 0x16c44fe85ee805b 0x18ec3a180b10fa2 0x47c202847106de 0xcf412188eb012a) (w 0xb44db851305b6 0x232c00b89c50632 0x42a06ac06713d2 0x27ac2dc87df0e1e)))))) (q (q (q (q (q (w 0xec41eb80851bde 0xb44db84b701aa 0x27144ee89a10632 0x5c6a5896f1196) (w 0x26144eb806713d2 0x11c40e283c8810b 0x19a405586531232 0x90c4758203012a)) (q (w 0x27a401689b70a26 0xcf404280570c1a 0x5c4e2896f05b6 0x261405c89851196) (w 0x2161c180b4805b 0x19a426587570185 0x261418c809501aa 0x1b3c4db853f13d6))) (q (q (w 0x46419e808511d6 0x5c4e2802d1212 0x261403389e91196 0xfe25b803e816b) (w 0xec40b088850ea5 0x284022840100a2 0x149c6be84270c96 0x162401f89b700c2)) (q (w 0x19c4f481190e1e 0x18d400b89c519c2 0xc64334864d0cd6 0x23ac0f480d7012a) (w 0x275c05a896f161e 0x232c0168909130a 0x2e461789ea8173 0x2d44b78985012a)))) (q (q (q (w 0xa2411140b593ae 0xb7c0718061016e 0xfc4b782b7136e 0x35c0f480850706) (w 0x27a438788cb0232 0x3844f5858900ce 0x5c4e2802d1212 0x183404a866b0c6a)) (q (w 0x23aa01fc985016a 0x19a4329803f1b8e 0x261405a860d012a 0x7a41c182b6807f) (w 0x118a042c11901ae 0x2cc02880250e92 0x2d7a012c1e912de 0x12ac319835909be))) (q (q (w 0xf44195865f08f6 0x26c20080b701da 0x9a41358289004a 0x16fc213864b0142) (w 0x27a401689091afa 0x23ac030850f00ce 0x19ac28989b70d9e 0xc644c280950cd2)) (q (w 0x232c00b89c5007e 0x25bc16f80b6804b 0x11dc325828902ba 0x27ac25183590b52) (w 0x19ac01280e10156 0xb44848319012a 0xe0c06b80610d66 0x144c4db86cf11d6))))) (q (q (q (q (w 0x232c00b89c5007e 0x964c2806713d2 0xb6012876700c9 0x1bc41f18d4f008d) (w 0xb601689ea807f 0x11e1ad856d06b1 0x5c012857f0bfa 0x15fc00b80468143)) (q (w 0xd6409e84a28157 0x292c01e89b700c2 0x5c4e281690f3a 0x232c06b8025068e) (w 0x244022866a8167 0x2d672d8319008b 0x25bc05980b980a2 0xddc00b89c5006a))) (q (q (w 0x27a446580d7004a 0x128c030813c8167 0x143c28985ad136e 0x2844f580ab0166) (w 0x5c4e288eb004e 0x2ae2bf88cb004a 0x11e2bf804713d1 0x2c448c81951825)) (q (w 0x24423e808700da 0x396c18c80b50266 0x232c4e2803512de 0x11c1bc87250afe) (w 0x27ac01280170156 0x26dc46580df0142 0xd62bf80ab0236 0xfc4b783f306d1)))) (q (q (q (w 0xde435989c50096 0x37c0128017008e 0x2844f5811b136e 0x11e465857f0156) (w 0x26dc02385130069 0x27142bf80ab0236 0x2ca01ac8cb002e 0x214484802d0b3a)) (q (w 0x232c1a38017138a 0x9401388eb006a 0xb2013c0a913d2 0x9c28989b7003a) (w 0x9e4658017138a 0x352c2aa811f1729 0x26dc01f85b112de 0xfe4e280890b3a))) (q (q (w 0xfc484804b06e9 0x232c1a38017138a 0xde43598027006a 0x96016802500ca) (w 0x12413283190419 0x15bc08d82a9084e 0x942878513136e 0x232c00b89c5005a)) (q (w 0xaa408d4017804e 0x37c4db802d0092 0x232c0138017018e 0x15b41ad4017826e) (w 0x5e6118016804b 0x51405f813f0051 0x1a6439d4027817e 0x64007402d946e))))))) (q (q (q (q (q (q (w 0x5e0088016801f 0xcc201ac06712f5 0xd44e3403f814e 0x254334403580ae) (w 0x16640018d88808f 0x29c1f44049813e 0x13242c380f70666 0x1e2032c6f705de)) (q (w 0xa9c0164079802e 0x25ba016c0170432 0x4446540858682 0x1260248648810f) (w 0x402044c01703dd 0x25ea04fc02900d2 0x28600b88c10276 0x42417482730051))) (q (q (w 0x2541968063002e 0x5c15382190416 0x18421188be8153 0x2ce00889b68157) (w 0x32055c0610156 0x2fe00b802d0106 0x62a061c017030d 0x5c0e640d5802e)) (q (w 0x37e00b81d281af 0x3ba070c01701cd 0x5c08140e3802e 0x39e00b816481cb) (w 0x81a077c0170409 0x5c10540f3802e 0x3ee00b821081ef 0x872080c0170429)))) (q (q (q (w 0x5c1124103802e 0x43600b82308217 0x98a08ac0170481 0x5c01b411b802e) (w 0x48600b827e806f 0xa32093c017050d 0x5c0914129802e 0x4be00b81a28247)) (q (w 0xa6209ac0170525 0x5c01c4137802e 0x4ae00b812a8073 0xb1209cc0170581) (w 0x5c166413d802e 0x50600b82ce827f 0xbfa0a2c0170331 0x5c01d4147802e))) (q (q (w 0xc600b80308077 0x520a5c0170311 0x5c0d84015802e 0x3ae00b80ea829b) (w 0x3f2084c0170211 0x5c17940fd802e 0x56600b81ce82a7 0x8620adc0170611)) (q (w 0x5c09d415d802e 0x22e00b808a8277 0xc9a0b0c01705f9 0x5c0104163802e) (w 0x59600b82b08043 0x41a0b4c0170371 0x5c16b4107802e 0xbe00b802e82db))))) (q (q (q (q (w 0xaa041c0170105 0x5c0c1402b802e 0x1ae00b806a82df 0xea00bc01700ed) (w 0x13c2dd4077817e 0x3dc0b4809f00be 0x17e153815d0bc2 0xa9c07b86e9010d)) (q (w 0x1864465409f80be 0x17c04f88c10002 0x3840bb40018156 0x4c409b80f50052) (w 0x108c302804880bf 0x108c00089d700ee 0x4421189850022 0x32c04340498276))) (q (q (w 0x60008049118a 0x26e4016808303a9 0x444f4402d80c2 0x1d9c024c08d017e) (w 0x20e3eb89ea80ef 0x1de04680770022 0x9bc31f80790225 0xe4c379812d073e)) (q (w 0x3dc4eb85bd002a 0x3f4014401582ba 0x24240258c7480f3 0xb2043c34102ae) (w 0x1840aa83030032 0xb603b87670033 0x1ac40a885f31691 0x33cc0a0409f8456)))) (q (q (q (w 0x59c06983fa8157 0x37406687a10fea 0x19dc0a887e30fba 0x1cac39487130642) (w 0xee435883410cfa 0x29645a440bf845a 0x144c25b811f0682 0x392c13740cd8d62)) (q (w 0x332069c133019e 0x12c0698159018e 0x1bc09981970156 0x27144f582a90d62) (w 0x3dc6118281136e 0x57400c815700c2 0x403b8011005a 0x7c15580b68033))) (q (q (w 0xb604a801f808e 0x5404a85e1003d 0x5741538011130a 0x35aa00ac08d0032) (w 0x308c02a401f8782 0x7a45a5404b80c2 0x1de48480510abe 0x12c0ae82a70059)) (q (w 0x12e00c80150bc2 0x2ae4bf80cb00a9 0xcb40cb803300ed 0x57404a80a902a6) (w 0x12dc358815700c2 0x271408f89c50a26 0x19c0aa86151846 0x4403082f50156)))))) (q (q (q (q (q (w 0x400c80150096 0x234008896e8003 0x308c4b740158002 0x4030801505d6) (w 0x5631289e88003 0xd6a00cc3851195 0x2082025c1551846 0x53c0a8809f0876)) (q (w 0x1de289811f096e 0x12a04fc0111309 0x12603080490022 0xdcc154871f0eb9) (w 0x5b40ae828101a6 0x27ac00086f1054e 0x308c00880490ece 0xdc05380b68093))) (q (q (w 0x23404f4037812a 0x40b686f702de 0xdc02a404b8092 0x57403082a71846) (w 0x12c024800102da 0x38c07280288003 0x3940b180c2806f 0x3541ec404981e6)) (q (w 0x52409483330052 0x12e01586f70202 0xcfa030c16301bd 0x182046c063015a) (w 0x1860a3802901ca 0x27e031823d067d 0x117a03cc0eb00f1 0x112404f808d064a)))) (q (q (q (w 0xc6404a800500c6 0x274038408d8002 0x19a4046866b02c6 0x25418c807300ba) (w 0x1c6107870880bb 0x22039c7670075 0xf7c197409d83c6 0x15c4c3409f814e)) (q (w 0xc601889e88153 0x3e2038c6eb00e1 0x4487851f0632 0x164c00681448157) (w 0x3603f80ab019e 0xbea03fc011139d 0x308c4e740ab8212 0x2ea056c0010022))) (q (q (w 0x1d9c01d80b782ea 0xee00881c70032 0x472023c319008d 0xcdc4c240bb81ae) (w 0x4400c80c78276 0x333a00cc03b0142 0x50c2c3813905be 0xbc09580290992)) (q (w 0x3bc08086f70056 0x40c06f402f8002 0x3b401480cf02c6 0x50c032403b80f2) (w 0xac3a280790076 0xc64006403b8a3e 0x440cd8011002a 0x275c07f807a801b))))) (q (q (q (q (w 0x120c21c84470afe 0x6b43258d591ade 0x2ec335864d114e 0x25418c804700ba) (w 0x25c36e87250e8a 0x157c28f89dd062e 0x23c4db830f11d6 0x421089090782)) (q (w 0x10840198909022e 0x26dc3b38985061e 0x32023c157011e 0x11c05640658ece) (w 0xe1400680110032 0x3405587f2808f 0x2244c240a18022 0x444b780cb8ece))) (q (q (w 0xe14023c047001a 0x11940af807a819b 0x16b424184910afe 0x192c019855f114e) (w 0x19ac4db805d035a 0x55c3a2808f0a3e 0x7a44d089dd0e4a 0x404a88eb1212)) (q (w 0x17fc3a280950176 0x1d9c4c283c1022e 0x176065890912de 0x28402e81530fe5) (w 0x33400680110032 0x17606685ff0e02 0x17403280ab12f5 0x54c3b3897a80cb)))) (q (q (q (w 0x157c06c801e80f7 0x18742878529135a 0x2b400686af1202 0x444e2807112ce) (w 0x17403288e30032 0x3602e800d00f6 0x232a00cc0b71195 0x8c12a401f818e)) (q (w 0x49c52f81630186 0xbc09080a3014e 0x1bdc0808015021a 0x102011c0890fe6) (w 0x7a017cc23008e 0xea00cc01900e6 0x26141a0896f0096 0x42c062401f8156))) (q (q (w 0x9b415681a10802 0x111c39184ff005a 0x192c6ac8d6f08ee 0x19ac07384c9035a) (w 0x23c28f808d01da 0x2543a280bb0cd2 0xd044c280670002 0x8c00f85ff12de)) (q (w 0x147c07480ec803f 0x52404f80a50122 0xd044b786f70056 0x7c2cb8153130a) (w 0xbc00680110032 0x36f2006c303070a 0x26142778073004a 0x17a00cc8cb0276))))))))) (q (q (q (q (q (q (w 0x26da00fc8cb1452 0x4ec4c2801901b6 0x6600680111196 0x13bc01a80310151) (w 0x5602b80148047 0x9600680110ece 0x6b4325827506b1 0x43a283190cd6)) (q (w 0xc5c017c0bb005b 0x5439284ef0e8a 0x242429c89b7012a 0x5605588eb02a6) (w 0x26c01680d700c1 0x25ba016c09502a6 0x944c280150112 0x308c00680190022))) (q (q (w 0x52c04e80f0802b 0xd340424019829a 0x149c18c80188063 0x25401740198002) (w 0x232a017c74502a6 0x8a01ac9850276 0x261201dc0350eca 0x8c3928011005e)) (q (w 0xbe006802509de 0x34fa023c34505d5 0x242428980330abe 0x65c14f8047136e) (w 0x55405581530d5e 0x55c017800f00aa 0x1b6c27780ad0076 0x560128015001a)))) (q (q (q (w 0x1c94008802d1309 0x9400684ef0046 0x5ac01a4015802a 0x8e27780550276) (w 0x144c019855f1a81 0x8c00889b71212 0x2ac0a986af032e 0x3c02a81550276)) (q (w 0x1b6c27780ad002a 0x366118025001a 0x342007c00100fd 0x41c3ab8009027e) (w 0x3bc0358501092e 0x17842df83ed0dde 0x344e289e913d6 0x27a44f5812f0002))) (q (q (w 0x15c0068011138a 0x2712004c01113d2 0x5600680110106 0x4446587250031) (w 0x1d540ad40198012 0x9bc26685ad01f6 0x195c23b848f02f2 0x6c21b800b009a)) (q (w 0x11940278451000e 0xc64078847d008a 0x1c9400080750b7e 0x7c00688cb13d6) (w 0x242f080190a6a 0x44465801509de 0x3400e89ea800f 0x1c28980b30017))))) (q (q (q (q (w 0x2a00cc0150022 0xabc029400b8022 0x7244ee80870102 0x824296401d8772) (w 0x75c04989f90bca 0xad41fd87f50fee 0x153c3bc401f8b72 0x7c011c07705c2)) (q (w 0x1ca42ad872f003a 0x1abc2dc87330aae 0xee40f884b7023e 0x762f08ce113ba) (w 0x14421c8a4b0221 0x2d5404380810fbe 0x7e1dc81c9096e 0x961b8837b00ed))) (q (q (w 0xad439a887f07f5 0x9401186af0c72 0x16e400e801f017e 0x7c425b811f0d5e) (w 0x2c05983190772 0x25bc00380310032 0x242f08ce113ba 0x540088097001e)) (q (w 0x2bc0e5866a8033 0x644538b4f0132 0x4400487250632 0xc641c440198002) (w 0x1674006800113d6 0x1bc47580191212 0x1abc392800b0166 0x1c4f5800f0012)))) (q (q (q (w 0x3400a801112de 0xa40918b5e800f 0x4041f0803e8013 0xdc004400f8de2) (w 0x452004c6f101e6 0x10c3ff816500b2 0x2402d83350662 0x4040798049026a)) (q (w 0x37a004c00f0de2 0x30200ac0790236 0xac52f80290992 0x1c00889eb0082) (w 0x165405a4019801a 0x27ac00c804100da 0x6600680070022 0x16c01480e11b65))) (q (q (w 0x344f58977027a 0x2d409282a8803b 0x13bc006806913d6 0x4400c88cb003a) (w 0x16c00a401d800e 0x404082833502ca 0x95200fc00f0de2 0xf6c3ff8165019e)) (q (w 0x40402d80630662 0x4400389eb0de2 0x5841374023801a 0x22c05e81650ffe) (w 0x8c2818029002a 0x13bc007811b003e 0x1c4f5802702ae 0x3400c801d0022)))))) (q (q (q (q (w 0x2d2c2bf80b8803f 0x23ac019855f172a 0x9c4848119003e 0x33844e786b50042) (w 0x144c0ab84b7029e 0x27ac00480b3003a 0x17842df80070022 0x4006801907da)) (q (w 0x10f403e8788803f 0x6045a584f90a5a 0x26844ee81190192 0x178467089cf0d6a) (w 0x207c4fe8513096e 0x20a43d781b3035e 0x53c475855f007a 0x8e00081570066))) (q (q (w 0x43c5ca857f0169 0x1b401189091492 0x273c35a80210202 0xcc009851319c2) (w 0x53c2af837d02ae 0x140b1801511d6 0x24059800f003e 0x16fc003801113d6)) (q (w 0x7400c83ed0bc2 0x275a002c001001a 0x27144f5800505ba 0x2452003c00d0022) (w 0xc54327801b00ea 0xd6c00289eb13ae 0x232c00384ef0016 0x2600680010022)))) (q (q (w 0x72c3ad81030385 0x198400180cf0162 0x193c660847d162e 0x2403788eb062a) (w 0x2c17a835b0d6a 0x275c376800709de 0x444e789eb12de 0x60068001000a)) (q (w 0x444f5801713ad 0x308c00680050002 0x3400889ea8003 0x4401c89848007) (w 0x61180030002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h20 h64 h80 h81 h92 h100 h112 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722678 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z847 1) 21),(R (R Z1654 u92 92) u128 128),Z2649⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,(R u85 Z1105 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨⟨Z504,Z3971,Z504,Z504⟩,Z1314,Z2216,(R Z3099 u128 128)⟩,⟨⟨Z619,Z4073,Z619,Z619⟩,Z1518,Z2394,Z3331⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R u65 Z62 65),(R u65 Z62 65)⟩,Z929,Z1730,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z378,Z3907,Z378,Z378⟩,(R u85 Z1156 85),(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨⟨Z525,Z4003,Z525,Z525⟩,Z1364,(R u112 Z2255 112),(R u121 Z3150 121)⟩,⟨⟨(R Z668 u69 69),Z4097,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1542,Z2424,Z3437⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3755,(R u1 Z104 1),(R u1 Z104 1)⟩,Z980,(R u100 Z1796 100),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z449 65),Z3930,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1217 120),(R u121 Z2093 121),(R u121 Z2976 121)⟩,⟨⟨Z551,(R Z4031 u20 20),Z551,Z551⟩,Z1400,(R u37 Z2287 37),Z3209⟩,⟨⟨(R Z720 u80 80),Z4127,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1572,Z2541,Z3521⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3810,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1046 21),(R u100 Z1868 100),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩,⟨⟨Z478,Z3950,Z478,Z478⟩,(R u57 Z1248 57),Z2161,(R u57 Z3014 57)⟩,⟨⟨Z587,Z4051,Z587,Z587⟩,(R u85 Z1482 85),(R Z2353 u48 48),(R Z3262 u128 128)⟩,⟨⟨(R Z772 u80 80),Z4158,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1597,Z2594,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,Z902,(R (R (R Z1658 u80 80) u92 92) u128 128),Z2677⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,(R u85 Z1109 85),(R u37 Z1912 37),(R u121 Z2931 121)⟩,⟨⟨Z508,Z3978,Z508,Z508⟩,Z1334,Z2220,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R Z643 u5 5),Z4078,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1524,Z2401,Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,Z936,(R u100 Z1750 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z402 u104 104),Z3916,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u85 Z1167 85),(R u101 Z1996 101),(R u57 Z2948 57)⟩,⟨⟨Z532,Z4015,Z532,Z532⟩,Z1384,(R u112 Z2261 112),(R u64 Z3161 64)⟩,⟨⟨Z677,Z4101,Z677,Z677⟩,Z1546,Z2434,Z3449⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z988 u81 81),(R u100 Z1800 100),Z2797⟩,⟨⟨Z460,Z3935,Z460,Z460⟩,(R u120 Z1221 120),(R u121 Z2106 121),(R u121 Z2980 121)⟩,⟨⟨Z557,Z4035,Z557,Z557⟩,Z1407,(R u101 Z2311 101),(R u64 Z3215 64)⟩,⟨⟨Z724,Z4132,Z724,Z724⟩,Z1582,Z2562,Z3540⟩⟩,⟨⟨⟨Z181,Z3835,Z181,Z181⟩,(R u85 Z1060 85),(R u37 Z1875 37),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩,⟨⟨Z489,Z3955,Z489,Z489⟩,(R u121 Z1268 121),Z2167,(R u121 Z3028 121)⟩,⟨⟨Z591,Z4057,Z591,Z591⟩,(R u85 Z1490 85),Z2365,(R u64 Z3271 64)⟩,⟨⟨Z778,Z4165,Z778,Z778⟩,Z1603,Z2616,Z3598⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3663,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z920,(R u37 (R u1 Z1677 1) 37),(R u100 Z2683 100)⟩,⟨⟨Z331,Z3891,Z331,Z331⟩,Z1129,(R u101 Z1937 101),(R u121 Z2935 121)⟩,⟨⟨Z513,Z3983,Z513,Z513⟩,(R Z1338 u92 92),Z2226,(R u57 Z3111 57)⟩,⟨⟨Z648,Z4084,Z648,Z648⟩,Z1532,(R u112 Z2412 112),Z3385⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z959 u20 20),(R u100 Z1754 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z406,Z3920,Z406,Z406⟩,Z1182,(R Z2009 u104 104),(R u57 Z2952 57)⟩,⟨⟨Z542,(R Z4020 u20 20),Z542,Z542⟩,(R Z1389 u92 92),Z2265,(R u64 Z3173 64)⟩,⟨⟨Z696,Z4117,Z696,Z696⟩,Z1553,(R (R u112 (R (R Z2485 u80 80) u104 104) 112) u128 128),Z3463⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,Z1022,Z1817,(R u120 Z2838 120)⟩,⟨⟨Z466,Z3940,Z466,Z466⟩,Z1225,Z2135,Z2999⟩,⟨⟨Z561,Z4040,Z561,Z561⟩,Z1447,(R u101 Z2322 101),Z3231⟩,⟨⟨Z747,Z4146,Z747,Z747⟩,Z1586,Z2567,Z3563⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3861,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1076,(R u37 (R Z1888 u5 5) 37),(R u57 Z2917 57)⟩,⟨⟨Z496,Z3961,Z496,Z496⟩,(R u121 Z1280 121),Z2188,(R u121 Z3038 121)⟩,⟨⟨Z606,Z4063,Z606,Z606⟩,Z1504,(R u112 Z2369 112),Z3318⟩,⟨Z783,(R u64 Z1610 64),Z2630,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,Z924,(R u101 (R u65 Z1703 65) 101),(R u100 Z2687 100)⟩,⟨⟨Z344,(R Z3900 u20 20),Z344,Z344⟩,(R u21 Z1140 21),(R u101 Z1941 101),(R u121 Z2939 121)⟩,⟨⟨Z519,Z3990,Z519,Z519⟩,Z1352,(R u112 Z2250 112),(R u121 Z3137 121)⟩,⟨⟨Z660,Z4090,Z660,Z660⟩,Z1538,(R u112 Z2416 112),Z3424⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3746,(R u1 Z91 1),(R u1 Z91 1)⟩,Z970,Z1765,Z2771⟩,⟨⟨(R u65 Z437 65),Z3925,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,(R u57 Z2070 57),(R u57 Z2956 57)⟩,⟨⟨Z546,(R Z4026 u20 20),Z546,Z546⟩,Z1393,(R u100 Z2269 100),(R Z3205 u128 128)⟩,⟨⟨Z704,Z4122,Z704,Z704⟩,Z1559,(R u57 Z2490 57),Z3489⟩⟩,⟨⟨⟨Z172,Z3789,Z172,Z172⟩,Z1038,(R u100 Z1859 100),(R u120 Z2842 120)⟩,⟨⟨Z472,Z3945,Z472,Z472⟩,Z1235,Z2141,(R u57 Z3003 57)⟩,⟨⟨Z568,Z4047,Z568,Z568⟩,(R u21 Z1462 21),Z2336,(R Z3258 u128 128)⟩,⟨⟨Z763,Z4152,Z763,Z763⟩,Z1591,Z2590,Z3569⟩⟩,⟨⟨⟨Z258,Z3866,Z258,Z258⟩,(R u21 Z1084 21),(R u101 Z1894 101),(R u57 Z2922 57)⟩,⟨⟨Z500,Z3966,Z500,Z500⟩,Z1310,Z2194,Z3052⟩,⟨⟨(R Z615 u92 92),Z4068,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1513,Z2374,Z3323⟩,⟨Z791,(R u64 Z1625 64),Z2643,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3637,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z849 1) 21),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩,⟨⟨Z288,Z3876,Z288,Z288⟩,(R u85 Z1106 85),Z1905,(R u57 Z2928 57)⟩,⟨⟨Z505,Z3973,Z505,Z505⟩,Z1331,Z2217,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z621,Z4074,Z621,Z621⟩,Z1519,Z2395,Z3337⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z930 u81 81),Z1732,(R u100 Z2693 100)⟩,⟨⟨Z379,Z3908,Z379,Z379⟩,(R u85 Z1157 85),(R u37 Z1971 37),(R u121 Z2944 121)⟩,⟨⟨Z528,Z4006,Z528,Z528⟩,Z1365,(R u112 Z2256 112),Z3155⟩,⟨⟨(R Z669 u69 69),Z4098,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1543,Z2425,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,Z982,(R u100 Z1797 100),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z450 65),Z3932,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1218 120),(R u121 Z2096 121),(R u121 Z2977 121)⟩,⟨⟨Z554,(R Z4032 u20 20),Z554,Z554⟩,Z1401,(R u37 Z2290 37),(R Z3210 u128 128)⟩,⟨⟨(R Z721 u80 80),Z4128,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1575,Z2545,Z3522⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3823,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1052 21),(R (R u100 Z1869 100) u104 104),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z479,Z3951,Z479,Z479⟩,(R u57 Z1251 57),Z2164,(R u57 Z3015 57)⟩,⟨⟨Z588,Z4052,Z588,Z588⟩,(R u85 Z1484 85),(R u112 Z2356 112),Z3263⟩,⟨⟨(R Z773 u80 80),Z4159,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1598,Z2597,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,Z1659,(R u120 Z2678 120)⟩,⟨⟨Z308,Z3883,Z308,Z308⟩,(R u85 Z1110 85),(R u37 Z1913 37),(R u121 Z2932 121)⟩,⟨⟨Z509,Z3979,Z509,Z509⟩,(R Z1335 u92 92),Z2221,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R Z644 u5 5),Z4081,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1527,(R Z2406 u48 48),Z3352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,Z954,(R u100 Z1751 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3917,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R u85 Z1168 85),(R u101 Z1998 101),(R u57 Z2949 57)⟩,⟨⟨Z533,(R Z4017 u20 20),Z533,Z533⟩,Z1385,(R u112 Z2262 112),(R u64 Z3162 64)⟩,⟨⟨Z687,Z4102,Z687,Z687⟩,Z1547,(R u112 Z2462 112),Z3454⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3775,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1016,(R u100 Z1801 100),Z2804⟩,⟨⟨Z462,Z3937,Z462,Z462⟩,Z1222,(R u121 Z2109 121),(R u121 Z2981 121)⟩,⟨⟨Z558,Z4036,Z558,Z558⟩,Z1410,(R u101 Z2313 101),(R u64 Z3219 64)⟩,⟨⟨Z734,Z4142,Z734,Z734⟩,Z1583,Z2563,Z3547⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3854,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1062 85),(R u37 Z1876 37),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩,⟨⟨Z491,Z3958,Z491,Z491⟩,(R u121 Z1271 121),Z2168,(R u121 Z3029 121)⟩,⟨⟨Z593,Z4058,Z593,Z593⟩,(R u85 Z1493 85),(R u112 Z2366 112),(R u64 Z3277 64)⟩,⟨⟨Z779,Z4166,Z779,Z779⟩,Z1605,Z2618,Z3602⟩⟩⟩,⟨⟨⟨⟨Z35,Z3665,Z35,Z35⟩,Z921,(R u37 (R u1 Z1678 1) 37),(R u120 Z2684 120)⟩,⟨⟨Z334,Z3895,Z334,Z334⟩,(R u21 Z1130 21),(R u101 Z1938 101),(R u121 Z2936 121)⟩,⟨⟨Z515,Z3985,Z515,Z515⟩,Z1339,Z2227,(R u57 Z3112 57)⟩,⟨⟨Z650,Z4087,Z650,Z650⟩,Z1533,(R u112 Z2413 112),Z3399⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,Z967,Z1755,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z417 1),(R Z3922 u20 20),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1190,(R (R (R Z2036 u36 36) u48 48) u56 56),(R u57 Z2953 57)⟩,⟨⟨Z543,(R Z4021 u20 20),Z543,Z543⟩,(R Z1390 u92 92),(R u112 (R u100 Z2266 100) 112),(R u64 Z3174 64)⟩,⟨⟨Z697,Z4118,Z697,Z697⟩,Z1554,(R (R u112 (R (R Z2486 u80 80) u104 104) 112) u128 128),Z3465⟩⟩,⟨⟨⟨Z152,Z3784,Z152,Z152⟩,Z1027,(R u100 Z1848 100),(R u120 Z2839 120)⟩,⟨⟨Z469,Z3941,Z469,Z469⟩,(R u120 Z1226 120),Z2138,(R u57 Z3000 57)⟩,⟨⟨Z563,Z4042,Z563,Z563⟩,(R u21 Z1449 21),Z2325,Z3237⟩,⟨⟨Z749,Z4147,Z749,Z749⟩,Z1587,Z2580,Z3564⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3862,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1081 21),(R u101 Z1889 101),(R u57 Z2918 57)⟩,⟨⟨Z497,(R Z3963 u20 20),Z497,Z497⟩,(R Z1282 u81 81),Z2191,(R u121 Z3039 121)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4064,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1507,(R u112 Z2370 112),Z3319⟩,⟨Z785,(R u64 Z1616 64),Z2639,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3675,(R u1 Z39 1),(R u1 Z39 1)⟩,Z925,(R u101 (R u65 Z1704 65) 101),(R u100 Z2689 100)⟩,⟨⟨(R Z349 u69 69),Z3901,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1142 21),(R Z1957 u104 104),(R u121 Z2940 121)⟩,⟨⟨Z520,Z3995,Z520,Z520⟩,Z1358,(R u100 Z2251 100),(R u121 Z3138 121)⟩,⟨⟨Z663,Z4091,Z663,Z663⟩,Z1539,(R u112 Z2417 112),Z3432⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3749,(R u1 Z92 1),(R u1 Z92 1)⟩,Z971,Z1782,(R Z2777 u56 56)⟩,⟨⟨(R u65 Z441 65),Z3926,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1214,(R u57 Z2074 57),(R u121 Z2973 121)⟩,⟨⟨Z547,(R Z4027 u20 20),Z547,Z547⟩,Z1395,Z2276,(R Z3206 u128 128)⟩,⟨⟨Z707,Z4123,Z707,Z707⟩,Z1560,Z2511,Z3498⟩⟩,⟨⟨⟨Z173,Z3791,Z173,Z173⟩,(R Z1039 u92 92),(R (R u100 Z1865 100) u104 104),Z2849⟩,⟨⟨Z473,Z3946,Z473,Z473⟩,(R u57 Z1239 57),Z2142,(R u57 Z3011 57)⟩,⟨⟨Z577,Z4048,Z577,Z577⟩,(R u85 Z1475 85),Z2346,(R Z3259 u128 128)⟩,⟨⟨Z764,Z4153,Z764,Z764⟩,Z1592,Z2591,Z3570⟩⟩,⟨⟨⟨Z261,Z3868,Z261,Z261⟩,(R u21 Z1085 21),(R u101 Z1895 101),(R u57 Z2924 57)⟩,⟨⟨Z501,Z3967,Z501,Z501⟩,Z1311,Z2195,(R u64 Z3069 64)⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4069,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1515,Z2375,Z3325⟩,⟨Z794,Z1627,Z2644,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,(R (R Z1656 u80 80) u128 128),(R u120 Z2674 120)⟩,⟨⟨(R Z296 u69 69),Z3880,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1107 85),(R u37 Z1906 37),(R u57 Z2929 57)⟩,⟨⟨Z506,Z3974,Z506,Z506⟩,Z1332,Z2218,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z622,Z4076,Z622,Z622⟩,Z1520,Z2399,Z3339⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z932 u81 81),(R Z1735 u36 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z400 u80 80),Z3911,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1159 85),(R u37 Z1972 37),(R u121 Z2945 121)⟩,⟨⟨Z530,Z4011,Z530,Z530⟩,Z1366,Z2259,Z3158⟩,⟨⟨(R Z670 u69 69),Z4099,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1544,Z2427,Z3443⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3757,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z983 u81 81),(R u100 Z1798 100),(R u120 Z2794 120)⟩,⟨⟨Z455,Z3933,Z455,Z455⟩,Z1219,(R u121 Z2100 121),(R u121 Z2978 121)⟩,⟨⟨Z555,(R Z4033 u20 20),Z555,Z555⟩,Z1404,(R u37 Z2291 37),Z3211⟩,⟨⟨Z722,Z4130,Z722,Z722⟩,Z1577,Z2551,Z3524⟩⟩,⟨⟨⟨Z178,Z3830,Z178,Z178⟩,(R u21 Z1057 21),(R (R u100 Z1870 100) u104 104),(R u120 (R Z2908 u104 104) 120)⟩,⟨⟨Z486,Z3953,Z486,Z486⟩,Z1256,Z2165,(R u121 Z3026 121)⟩,⟨⟨Z589,Z4054,Z589,Z589⟩,(R u85 Z1487 85),(R u112 Z2358 112),(R u64 Z3265 64)⟩,⟨⟨(R Z775 u80 80),Z4160,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1599,Z2604,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z904 u20 20),(R u37 (R u1 Z1666 1) 37),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z309,Z3885,Z309,Z309⟩,(R u85 Z1111 85),Z1931,(R u121 Z2933 121)⟩,⟨⟨Z511,Z3980,Z511,Z511⟩,(R Z1336 u92 92),Z2222,Z3105⟩,⟨⟨Z645,Z4082,Z645,Z645⟩,Z1529,(R u112 Z2409 112),Z3353⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,Z956,(R u100 Z1752 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3918,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R u85 Z1170 85),(R u101 Z1999 101),(R u57 Z2950 57)⟩,⟨⟨Z539,(R Z4018 u20 20),Z539,Z539⟩,Z1387,(R u100 Z2263 100),Z3168⟩,⟨⟨Z693,Z4114,Z693,Z693⟩,Z1550,(R (R u112 (R Z2482 u104 104) 112) u128 128),Z3456⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3776,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1018,Z1808,Z2806⟩,⟨⟨Z463,Z3938,Z463,Z463⟩,(R u120 Z1223 120),Z2112,(R u121 Z2982 121)⟩,⟨⟨Z559,Z4037,Z559,Z559⟩,Z1413,(R u101 Z2317 101),(R u64 Z3221 64)⟩,⟨⟨Z745,Z4143,Z745,Z745⟩,Z1584,Z2564,Z3559⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3858,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1066 85),(R u37 Z1879 37),(R u57 Z2914 57)⟩,⟨⟨Z492,Z3959,Z492,Z492⟩,(R u121 Z1274 121),Z2169,(R u121 Z3036 121)⟩,⟨⟨Z595,Z4059,Z595,Z595⟩,Z1496,(R u112 Z2367 112),(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨Z780,Z4167,Z780,Z780⟩,Z1606,Z2620,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3666,(R u1 Z36 1),(R u1 Z36 1)⟩,Z922,(R u101 (R u65 Z1692 65) 101),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z335,Z3896,Z335,Z335⟩,(R u21 Z1132 21),(R u101 Z1939 101),(R u121 Z2937 121)⟩,⟨⟨Z516,Z3987,Z516,Z516⟩,(R Z1340 u92 92),Z2233,Z3129⟩,⟨⟨Z651,Z4088,Z651,Z651⟩,Z1536,(R u112 Z2414 112),Z3401⟩⟩,⟨⟨⟨Z88,Z3724,Z88,Z88⟩,Z968,Z1758,Z2753⟩,⟨⟨Z429,Z3923,Z429,Z429⟩,Z1196,Z2064,(R u57 Z2954 57)⟩,⟨⟨Z544,(R Z4023 u20 20),Z544,Z544⟩,(R Z1391 u92 92),(R u112 (R u100 Z2267 100) 112),Z3183⟩,⟨⟨Z702,Z4119,Z702,Z702⟩,Z1557,(R (R u112 (R (R Z2487 u80 80) u104 104) 112) u128 128),Z3467⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3786,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z1036 u92 92),(R u100 Z1853 100),(R u120 Z2840 120)⟩,⟨⟨Z470,(R Z3943 u20 20),Z470,Z470⟩,(R u120 Z1227 120),Z2139,(R u57 Z3001 57)⟩,⟨⟨Z564,Z4043,Z564,Z564⟩,(R u21 Z1456 21),Z2329,Z3254⟩,⟨⟨Z761,Z4148,Z761,Z761⟩,Z1588,Z2588,Z3566⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3863,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1082 21),(R u101 Z1890 101),(R u57 Z2919 57)⟩,⟨⟨Z498,Z3964,Z498,Z498⟩,Z1288,Z2192,(R u121 Z3040 121)⟩,⟨⟨(R Z613 u80 80),Z4065,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1511,(R u112 Z2371 112),Z3321⟩,⟨Z788,(R u64 Z1619 64),Z2641,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3692,(R u1 Z44 1),(R u1 Z44 1)⟩,Z926,Z1712,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R Z352 u69 69),Z3903,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1144 21),Z1958,(R u121 Z2941 121)⟩,⟨⟨Z521,Z3997,Z521,Z521⟩,Z1362,Z2252,(R u121 Z3143 121)⟩,⟨⟨(R Z665 u69 69),Z4092,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1540,(R u112 Z2418 112),Z3433⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3752,(R u1 Z102 1),(R u1 Z102 1)⟩,Z972,Z1785,(R u120 Z2790 120)⟩,⟨⟨(R u65 Z443 65),Z3927,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1215 120),(R u57 Z2076 57),(R u121 Z2974 121)⟩,⟨⟨Z548,(R Z4028 u20 20),Z548,Z548⟩,Z1397,(R u37 Z2278 37),(R Z3207 u128 128)⟩,⟨⟨(R Z718 u80 80),Z4125,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1562,(R u121 Z2516 121),Z3503⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3793,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1040 u92 92),(R (R u100 Z1866 100) u104 104),Z2850⟩,⟨⟨Z474,Z3947,Z474,Z474⟩,(R u57 Z1242 57),Z2143,(R u57 Z3012 57)⟩,⟨⟨Z579,Z4049,Z579,Z579⟩,(R u85 Z1478 85),Z2347,(R Z3260 u128 128)⟩,⟨⟨Z767,Z4156,Z767,Z767⟩,Z1595,Z2592,Z3572⟩⟩,⟨⟨⟨Z262,Z3872,Z262,Z262⟩,(R u85 Z1103 85),(R u101 Z1896 101),(R u57 Z2925 57)⟩,⟨⟨Z502,Z3968,Z502,Z502⟩,Z1312,Z2196,(R u64 Z3070 64)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4071,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1516,Z2380,Z3327⟩,⟨(R u21 (R u1 Z836 1) 21),Z1634,Z2645,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u100 Z2676 100)⟩,⟨⟨(R Z298 u69 69),Z3881,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1108 85),(R u37 Z1910 37),(R u121 Z2930 121)⟩,⟨⟨Z507,Z3975,Z507,Z507⟩,Z1333,Z2219,(R Z3102 u92 92)⟩,⟨⟨(R Z642 u5 5),Z4077,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1521,Z2400,Z3341⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z934 u81 81),(R u100 Z1749 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3915,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R u57 Z2947 57)⟩,⟨⟨Z531,Z4013,Z531,Z531⟩,Z1367,(R u112 (R u100 Z2260 100) 112),(R u64 Z3160 64)⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,Z1545,Z2428,Z3445⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z985 u81 81),(R u100 Z1799 100),(R u120 Z2795 120)⟩,⟨⟨Z459,Z3934,Z459,Z459⟩,Z1220,(R u121 Z2102 121),(R u121 Z2979 121)⟩,⟨⟨Z556,Z4034,Z556,Z556⟩,Z1406,(R u101 Z2304 101),(R u64 Z3214 64)⟩,⟨⟨(R Z723 u80 80),Z4131,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1580,Z2557,Z3525⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3833,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1873 37),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩,⟨⟨Z488,Z3954,Z488,Z488⟩,(R u121 Z1265 121),Z2166,(R u121 Z3027 121)⟩,⟨⟨Z590,Z4055,Z590,Z590⟩,(R u85 Z1488 85),(R u112 Z2359 112),(R u64 Z3268 64)⟩,⟨⟨Z776,Z4161,Z776,Z776⟩,Z1600,Z2615,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z906 u20 20),(R u37 (R u1 Z1672 1) 37),(R u120 Z2680 120)⟩,⟨⟨(R Z326 u5 5),Z3889,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1112 85),(R u101 Z1936 101),(R u121 Z2934 121)⟩,⟨⟨Z512,(R Z3981 u20 20),Z512,Z512⟩,(R Z1337 u92 92),Z2223,(R u57 Z3106 57)⟩,⟨⟨Z647,Z4083,Z647,Z647⟩,Z1530,(R u112 Z2411 112),Z3359⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z957 u20 20),(R u100 Z1753 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3919,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R u85 Z1171 85),(R u101 Z2000 101),(R u57 Z2951 57)⟩,⟨⟨Z541,(R Z4019 u20 20),Z541,Z541⟩,(R Z1388 u92 92),(R u100 Z2264 100),(R u64 Z3172 64)⟩,⟨⟨Z694,Z4116,Z694,Z694⟩,Z1551,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3458⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3780,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1021,Z1809,(R u120 Z2837 120)⟩,⟨⟨Z465,Z3939,Z465,Z465⟩,(R u120 Z1224 120),Z2117,Z2998⟩,⟨⟨Z560,Z4039,Z560,Z560⟩,(R Z1415 u20 20),(R u101 Z2320 101),Z3227⟩,⟨⟨Z746,Z4145,Z746,Z746⟩,Z1585,Z2565,Z3561⟩⟩,⟨⟨⟨Z184,Z3859,Z184,Z184⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1882 37),(R u57 Z2916 57)⟩,⟨⟨Z495,Z3960,Z495,Z495⟩,(R u121 Z1277 121),Z2170,(R u121 Z3037 121)⟩,⟨⟨Z600,Z4062,Z600,Z600⟩,Z1500,(R u112 Z2368 112),Z3317⟩,⟨Z782,Z1609,Z2627,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3668,(R u1 Z37 1),(R u1 Z37 1)⟩,Z923,(R u101 (R u65 Z1698 65) 101),(R u120 Z2686 120)⟩,⟨⟨Z343,Z3897,Z343,Z343⟩,(R u21 Z1133 21),(R u101 Z1940 101),(R u121 Z2938 121)⟩,⟨⟨Z518,Z3989,Z518,Z518⟩,Z1341,Z2239,(R u121 Z3132 121)⟩,⟨⟨Z656,Z4089,Z656,Z656⟩,Z1537,(R u112 Z2415 112),Z3408⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3742,(R u1 Z90 1),(R u1 Z90 1)⟩,Z969,Z1763,Z2770⟩,⟨⟨(R u65 Z434 65),Z3924,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1204 u20 20) u56 56),(R u57 Z2067 57),(R u57 Z2955 57)⟩,⟨⟨Z545,(R Z4024 u20 20),Z545,Z545⟩,(R Z1392 u92 92),(R u112 Z2268 112),Z3204⟩,⟨⟨Z703,Z4121,Z703,Z703⟩,Z1558,Z2488,Z3488⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3787,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R Z1037 u92 92),(R u100 Z1854 100),(R u120 Z2841 120)⟩,⟨⟨Z471,Z3944,Z471,Z471⟩,(R u120 Z1228 120),Z2140,(R u57 Z3002 57)⟩,⟨⟨Z565,Z4044,Z565,Z565⟩,(R u21 Z1461 21),Z2335,Z3257⟩,⟨⟨Z762,Z4151,Z762,Z762⟩,Z1589,Z2589,Z3568⟩⟩,⟨⟨⟨Z247,Z3864,Z247,Z247⟩,(R u21 Z1083 21),(R u101 Z1891 101),(R u57 Z2921 57)⟩,⟨⟨Z499,Z3965,Z499,Z499⟩,Z1309,Z2193,(R u121 Z3041 121)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4066,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1512,Z2372,Z3322⟩,⟨Z789,(R u64 Z1622 64),Z2642,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,Z927,Z1729,(R u120 Z2691 120)⟩,⟨⟨Z375,Z3905,Z375,Z375⟩,Z1154,(R u37 Z1959 37),(R u121 Z2942 121)⟩,⟨⟨Z522,Z4001,Z522,Z522⟩,Z1363,(R u112 (R u100 Z2254 100) 112),(R u121 Z3144 121)⟩,⟨⟨(R Z666 u69 69),Z4093,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1541,Z2420,Z3434⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3754,(R u1 Z103 1),(R u1 Z103 1)⟩,Z979,(R Z1788 u36 36),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z447 65),Z3929,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1216,(R u57 Z2080 57),(R u121 Z2975 121)⟩,⟨⟨Z550,(R Z4029 u20 20),Z550,Z550⟩,Z1398,(R u37 Z2284 37),(R Z3208 u128 128)⟩,⟨⟨(R Z719 u80 80),Z4126,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1565,(R Z2537 u81 81),Z3505⟩⟩,⟨⟨⟨Z175,Z3794,Z175,Z175⟩,(R Z1041 u92 92),(R (R u100 Z1867 100) u104 104),Z2858⟩,⟨⟨Z475,Z3948,Z475,Z475⟩,(R u57 Z1245 57),Z2160,(R u57 Z3013 57)⟩,⟨⟨Z586,Z4050,Z586,Z586⟩,(R u85 Z1481 85),Z2348,(R Z3261 u128 128)⟩,⟨⟨(R Z771 u80 80),Z4157,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1596,Z2593,Z3574⟩⟩,⟨⟨⟨Z284,Z3874,Z284,Z284⟩,(R u85 Z1104 85),(R u101 Z1898 101),(R u57 Z2926 57)⟩,⟨⟨Z503,Z3970,Z503,Z503⟩,Z1313,Z2214,Z3076⟩,⟨⟨Z618,Z4072,Z618,Z618⟩,Z1517,Z2382,Z3328⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1653 u80 80) u92 92),Z2647,Z3632⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
