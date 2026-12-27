import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2742959 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3391773) (lf 548869) (lf 548869)) (node (lf 88521357598865) (lf 123157516910646) (lf 88521357598865) (lf 88521357598865)) (lf 68723839311901) (lf 123709957996704)) (node (node (lf 110510650499205) (lf 3293515) (lf 110510650499205) (lf 110510650499205)) (node (lf 22542605918217) (lf 15301697636) (lf 22542605918217) (lf 22542605918217)) (lf 56630151028807) (lf 62129453998121)) (node (node (lf 99516339658901) (lf 109960827043856) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622097) (lf 13758931085) (lf 16040911023)) (node (node (lf 828746454143238280) (lf 11275624488) (lf 828746454143238280) (lf 828746454143238280)) (lf 101717107859607) (lf 103367511432038939215151174) (lf 8389615675))) (node (node (node (lf 2483200005) (lf 3457321) (lf 2483200005) (lf 2483200005)) (node (lf 1368227) (lf 1925184) (lf 1368227) (lf 1368227)) (lf 1564735) (lf 130307766132933)) (node (node (lf 112711552966797) (lf 3424613) (lf 112711552966797) (lf 112711552966797)) (node (lf 876603) (lf 136355548954736) (lf 876603) (lf 876603)) (lf 127007486173319) (lf 128108474212521)) (node (node (lf 47830836387863) (lf 10201071640) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833297) (lf 16040845519) (lf 1085498367919587536)) (node (node (lf 981886983818403986) (lf 15033720928) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339772715033) (lf 66526426882073) (lf 139105000063164))) (node (node (node (lf 4764852231) (lf 3506485) (lf 4764852231) (lf 4764852231)) (node (lf 99517145063557) (lf 1597547) (lf 99517145063557) (lf 99517145063557)) (lf 860289795624386718) (lf 108203214782563847118569510)) (node (node (lf 6493974569610265067656) (lf 3457393) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315365933) (lf 99135754527527676485861384) (lf 2056427)) (node (node (lf 118209782161559) (lf 92369446043676) (lf 118209782161559) (lf 118209782161559)) (lf 12550856883) (lf 123709085556937) (lf 811091)) (node (node (lf 86441664369572614550798358) (lf 11274813480) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 101717107875993) (lf 53332690034775) (lf 8389402689))) (node (node (node (lf 40133315338247) (lf 3522881) (lf 40133315338247) (lf 40133315338247)) (node (lf 88858040197222780681601030) (lf 123159664394326) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55530505183301) (lf 57731273498697)) (node (node (lf 14161240211) (lf 3441021) (lf 14161240211) (lf 14161240211)) (lf 7449468967) (lf 1679555) (lf 139104127393965)) (node (node (lf 48930482233353) (lf 92369580261406) (lf 48930482233353) (lf 48930482233353)) (lf 846777897163571348) (lf 1794259) (lf 7852564533)) (node (node (lf 18144022437905) (lf 13087703092) (lf 18144022437905) (lf 18144022437905)) (lf 12819341499) (lf 122610245099679) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 1335429) (lf 1335429)) (node (lf 123705863938201) (lf 15772074038) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 8634112179769926238370)) (node (node (lf 92919001391241) (lf 3408215) (lf 92919001391241) (lf 92919001391241)) (node (lf 89464347826477860678582280) (lf 138553766936676) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56630687948871) (lf 128108608659657)) (node (node (lf 12147957909) (lf 126453501706256) (lf 12147957909) (lf 12147957909)) (lf 35737416605713) (lf 5436465223) (lf 7584211053)) (node (node (lf 17044376608787) (lf 12215148598) (lf 17044376608787) (lf 17044376608787)) (lf 855785096552530070) (lf 103367511432038939215052822) (lf 16980598971))) (node (node (node (lf 11074084997) (lf 3195179) (lf 11074084997) (lf 11074084997)) (node (lf 29140078370853) (lf 13422362691) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211743) (lf 1044961022799544484)) (node (node (lf 17043571204103) (lf 3359079) (lf 17043571204103) (lf 17043571204103)) (lf 1532077) (lf 8486466157489704943750) (lf 136904835670185)) (node (node (lf 47832446984211) (lf 117657945423896) (lf 47832446984211) (lf 47832446984211)) (lf 1080961229026328720) (lf 1712209) (lf 1085498367650955440)) (node (node (lf 51129237069845) (lf 15436374118) (lf 51129237069845) (lf 51129237069845)) (lf 35737953542169) (lf 6376087635) (lf 16846151871))) (node (node (node (lf 79187223900077411688054791) (lf 3473719) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 125906229436549) (lf 16644595832) (lf 125906229436549) (lf 125906229436549)) (lf 4362477601) (lf 131407277777095)) (node (node (lf 7674638256168252850312) (lf 3473779) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686285) (lf 128107132035269) (lf 62129722662957)) (node (node (lf 100615985488007) (lf 10469531676) (lf 100615985488007) (lf 100615985488007)) (lf 93089501971846011145191444) (lf 123709085556881) (lf 2056419)) (node (node (lf 122606352326807) (lf 117659019165736) (lf 122606352326807) (lf 122606352326807)) (lf 136901614280873) (lf 52232641437727) (lf 7584096321))) (node (node (node (lf 40133852209157) (lf 3293509) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005338443943) (lf 15772336214) (lf 127005338443943) (lf 127005338443943)) (lf 13758963909) (lf 62129454243881)) (node (node (lf 29138736029715) (lf 3244417) (lf 29138736029715) (lf 29138736029715)) (lf 11879702671) (lf 1925327) (lf 9298226494919463764140)) (node (node (lf 84628054252200188107210760) (lf 10603749406) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1499191) (lf 14698569875) (lf 7986798679)) (node (node (lf 53330676293663) (lf 125356405981236) (lf 53330676293663) (lf 53330676293663)) (lf 12819325107) (lf 14967038111) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3326245) (lf 1597575) (lf 1597575)) (node (lf 1008894837821505688) (lf 548928) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139100905971885) (lf 107598678076773038304280644)) (node (node (lf 7379454317793767399558) (lf 3391835) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104984289445) (lf 136354877866086) (lf 128104984289445) (lf 128104984289445)) (lf 118211393167559) (lf 136904835915977)) (node (node (lf 12147925125) (lf 138548129792016) (lf 12147925125) (lf 12147925125)) (lf 62126769446929) (lf 7449731143) (lf 7583965233)) (node (node (lf 87421711769747) (lf 1597475) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 118211594469526) (lf 2072701))) (node (node (node (lf 13221601413) (lf 3326251) (lf 13221601413) (lf 13221601413)) (node (lf 55528088969221) (lf 15033172035) (lf 55528088969221) (lf 55528088969221)) (lf 11732417495893935505438) (lf 57731273252903)) (node (node (lf 87420906365063) (lf 3539303) (lf 87420906365063) (lf 87420906365063)) (lf 1532067) (lf 57729259986953) (lf 9150666052579047833768)) (node (node (lf 87421443301523) (lf 10201423896) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 62128917192777) (lf 958547)) (node (node (lf 88521223348365) (lf 16107044899) (lf 88521223348365) (lf 88521223348365)) (lf 66524279119897) (lf 14967070875) (lf 16779034814))) (node (node (node (lf 10134610055) (lf 3391803) (lf 10134610055) (lf 10134610055)) (node (lf 1368103) (lf 123158724870216) (lf 1368103) (lf 1368103)) (lf 581699) (lf 1071984270166999238)) (node (node (lf 82814444134824463330082835) (lf 3408249) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906218149) (lf 1044945627757707400) (lf 139104396091621)) (node (node (lf 6715326495144419672198) (lf 123155772080156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 93091568025196665124454420) (lf 132505178546321) (lf 1859763)) (node (node (lf 8191210140627843104910) (lf 11275165736) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1116994424628740248) (lf 123710025195679) (lf 3162371))) (node (node (node (lf 40134926016521) (lf 3375433) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617059360903) (lf 125359358771296) (lf 100617059360903) (lf 100617059360903)) (lf 13490495621) (lf 66528037642341)) (node (node (lf 29138736029701) (lf 9663963152) (lf 29138736029701) (lf 29138736029701)) (lf 16040452263) (lf 5436448837) (lf 13503521126143666798638)) (node (node (lf 88520954929289) (lf 123155906297886) (lf 88520954929289) (lf 88520954929289)) (lf 93694038668630720082395158) (lf 14094467220) (lf 113643491687329514818043960)) (node (node (lf 35736342732817) (lf 131953475846196) (lf 35736342732817) (lf 35736342732817)) (lf 9224227824150620029082) (lf 6510338137) (lf 3358995)))) (node (node (node (node (lf 1089541) (lf 3326247) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 15033172032) (lf 319523) (lf 319523)) (lf 1135011022429913260) (lf 107598678076771388835266596)) (node (node (lf 86321394720901) (lf 3490145) (lf 86321394720901) (lf 86321394720901)) (node (lf 8560118005452542083208) (lf 16643981419) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118210990497927) (lf 132506789388489)) (node (node (lf 30238247673875) (lf 10939990040) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849705) (lf 14966989007) (lf 132507192107185)) (node (node (lf 120409073885339) (lf 13423108168) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136309) (lf 66526963769431) (lf 114852565098911132447113276))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 15435874371) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015642808479) (lf 61029808136231)) (node (node (lf 113810124955783) (lf 3244399) (lf 113810124955783) (lf 113810124955783)) (lf 4094042157) (lf 99135164195684672269221896) (lf 1007723)) (node (node (lf 100615985504407) (lf 138548666662936) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 132505178595529) (lf 974931)) (node (node (lf 846764701413228684) (lf 16912449571) (lf 846764701413228684) (lf 846764701413228684)) (lf 66524279021593) (lf 68725718605853) (lf 8389599329))) (node (node (node (lf 13356032135) (lf 3408193) (lf 13356032135) (lf 13356032135)) (node (lf 56628540153895) (lf 15772221512) (lf 56628540153895) (lf 56628540153895)) (lf 1630403) (lf 1071983720075411622)) (node (node (lf 14161191059) (lf 3539321) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 876623) (lf 139104396091565)) (node (node (lf 7896026205551422750854) (lf 136349911810076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916265447573) (lf 6107619411) (lf 8121131109)) (node (node (lf 18144022470681) (lf 138549740404776) (lf 18144022470681) (lf 18144022470681)) (lf 4228358203) (lf 15101321423) (lf 3252619))) (node (node (node (lf 92919001325703) (lf 3539273) (lf 92919001325703) (lf 92919001325703)) (node (lf 6715398561535624495238) (lf 131956428636256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15369543813) (lf 66527500738601)) (node (node (lf 10268876947) (lf 100065222246416) (lf 10268876947) (lf 10268876947)) (lf 8781505959783715618958) (lf 14027432133) (lf 16175194319)) (node (node (lf 101715094446217) (lf 131951999451166) (lf 101715094446217) (lf 101715094446217)) (lf 93696104730989123407757334) (lf 48934106587207) (lf 16712007864)) (node (node (lf 53330676293657) (lf 12214362166) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860085) (lf 15101313232) (lf 3473689))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490077) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863954585) (lf 125356540198966) (lf 123705863954585) (lf 123705863954585)) (lf 33538661785629) (lf 15101198496)) (node (node (lf 92919001325701) (lf 3342667) (lf 92919001325701) (lf 92919001325701)) (node (lf 26940786647049) (lf 15772450916) (lf 26940786647049) (lf 26940786647049)) (lf 56630687899719) (lf 66527500509225)) (node (node (lf 10537345173) (lf 117657408552976) (lf 10537345173) (lf 10537345173)) (lf 35737416605737) (lf 15906480269) (lf 16040714415)) (node (node (lf 828750302635278472) (lf 12080021539) (lf 828750302635278472) (lf 828750302635278472)) (lf 105015642841239) (lf 103366625961301253300994070) (lf 8255135803))) (node (node (node (lf 4630683653) (lf 3506473) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 16107044928) (lf 1466531) (lf 1466531)) (lf 35738356244535) (lf 130307497435301)) (node (node (lf 774704907479523460) (lf 3457381) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 10994736881380318609442) (lf 138554572243056) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 127008023044231) (lf 136905372803273)) (node (node (lf 30238247673863) (lf 10201096216) (lf 30238247673863) (lf 30238247673863)) (lf 132503030800529) (lf 14966972559) (lf 1085498367919587504)) (node (node (lf 981886983952621714) (lf 15301640227) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279136297) (lf 53332287234073) (lf 16980476092))) (node (node (node (lf 2617434119) (lf 3522869) (lf 2617434119) (lf 2617434119)) (node (lf 125906229469349) (lf 16107044931) (lf 125906229469349) (lf 125906229469349)) (lf 35738356260913) (lf 108203214782563297027211302)) (node (node (lf 7674566190327676371080) (lf 3482023) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 90673421238059478307602444) (lf 128106595147973) (lf 1941613)) (node (node (lf 100615985488019) (lf 98966515908636) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 132505178579145) (lf 811059)) (node (node (lf 86441664369572614550765582) (lf 11274838056) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 136901614297257) (lf 53332690001999) (lf 8121098337))) (node (node (node (lf 22541666164743) (lf 3547567) (lf 22541666164743) (lf 22541666164743)) (node (lf 88859811120685952352403462) (lf 125358687682646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 55530236715013) (lf 57731273498665)) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449600047) (lf 1794253) (lf 9298240007368016167084)) (node (node (lf 84626873552489231146975240) (lf 98966650126366) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 828761849185206420) (lf 1728659) (lf 8121147495)) (node (node (lf 35736342749209) (lf 109963242962996) (lf 35736342749209) (lf 35736342749209)) (lf 12685107379) (lf 14967070879) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 123705863938193) (lf 131953610063926) (lf 123705863938193) (lf 123705863938193)) (lf 139100906021045) (lf 1876069)) (node (node (lf 110512261177481) (lf 3473751) (lf 110512261177481) (lf 110512261177481)) (node (lf 89464347826477860678565896) (lf 15435915366) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56630687883271) (lf 136905372803303)) (node (node (lf 99516339626117) (lf 9664552976) (lf 99516339626117) (lf 99516339626117)) (lf 35737416572945) (lf 6376005711) (lf 7584210993)) (node (node (lf 32437673631771) (lf 524323) (lf 32437673631771) (lf 32437673631771)) (lf 828762948696850582) (lf 103367511432038389123694614) (lf 2056411))) (node (node (node (lf 13221568645) (lf 3244331) (lf 13221568645) (lf 13221568645)) (node (lf 55528357437477) (lf 13423370312) (lf 55528357437477) (lf 55528357437477)) (lf 35738356146207) (lf 1062975421309026468)) (node (node (lf 25840603766799) (lf 3408231) (lf 25840603766799) (lf 25840603766799)) (lf 1925293) (lf 1646665) (lf 9150666052579048063144)) (node (node (lf 47830836371463) (lf 123155503644696) (lf 47830836371463) (lf 47830836371463)) (lf 1080961229026295952) (lf 53331750412361) (lf 1085497268139327664)) (node (node (lf 85837127663781805736230924) (lf 1925155) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 66524816023605) (lf 6376087579) (lf 16040845503))) (node (node (node (lf 10134560903) (lf 3506487) (lf 10134560903) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 16912449603) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 96716463925156082222497824) (lf 131407277777063)) (node (node (lf 7674638256168252833928) (lf 3539315) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906250925) (lf 128106595131529) (lf 68726792429645)) (node (node (lf 118208171532423) (lf 13087506460) (lf 118208171532423) (lf 118208171532423)) (lf 93091568025198314593337380) (lf 132505178579089) (lf 2056403)) (node (node (lf 122606218076311) (lf 123156577386536) (lf 122606218076311) (lf 122606218076311)) (lf 136901614280857) (lf 12913153249393756454942) (lf 1729450434685173856))) (node (node (node (lf 40134925950981) (lf 3342661) (lf 40134925950981) (lf 40134925950981)) (node (lf 100616656707719) (lf 131955757547606) (lf 100616656707719) (lf 100616656707719)) (lf 125907840344261) (lf 66527500755017)) (node (node (lf 29139004465171) (lf 83572547584016) (lf 29139004465171) (lf 29139004465171)) (lf 16040468655) (lf 1794243) (lf 1957999)) (node (node (lf 84628054252200188107194376) (lf 13087522846) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339772698647) (lf 14161584277) (lf 7986798647)) (node (node (lf 18143888220177) (lf 126455917625396) (lf 18143888220177) (lf 18143888220177)) (lf 12819325083) (lf 14966972575) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 1008894837821505680) (lf 1597504) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100905971869) (lf 107598678076773038304280612)) (node (node (lf 7379454317793767399556) (lf 3244383) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 6789194545579406164104) (lf 138553901154406) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007486189767) (lf 136904835915945)) (node (node (lf 6641530511650192507012) (lf 85772107743256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 91882494582086001678942224) (lf 5302181903) (lf 111225344864161882050265136)) (node (node (lf 102815008792731) (lf 1335363) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558581) (lf 122060220711062) (lf 8389615725))) (node (node (node (lf 11074183301) (lf 3391789) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 15033983072) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 61029808365607)) (node (node (lf 96216999387271) (lf 3178861) (lf 96216999387271) (lf 96216999387271)) (lf 1053944579064430754) (lf 48933166948361) (lf 893035)) (node (node (lf 100615582834835) (lf 15771828248) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 53331750363153) (lf 958515)) (node (node (lf 103914654638229) (lf 16107462768) (lf 103914654638229) (lf 103914654638229)) (lf 35737953443865) (lf 14698569883) (lf 15973728446))) (node (node (node (lf 11208351879) (lf 3277119) (lf 11208351879) (lf 11208351879)) (node (lf 30239724216359) (lf 125357748158536) (lf 30239724216359) (lf 30239724216359)) (lf 680003) (lf 1071984270166999206)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 1044949476249747592) (lf 132507057823949)) (node (node (lf 7895918115861830975622) (lf 125354795368476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 93091568025198314593222676) (lf 132506252353681) (lf 1728691)) (node (node (lf 8191210140627843072142) (lf 15771959336) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1116994424628641944) (lf 123710025162959) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 3408201) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 126458870415456) (lf 127005875364007) (lf 127005875364007)) (lf 125907571875973) (lf 62129454227529)) (node (node (lf 29139004465157) (lf 10939924496) (lf 29139004465157) (lf 29139004465157)) (lf 12819226767) (lf 7315497029) (lf 16175194343)) (node (node (lf 101715631349911) (lf 125354929586206) (lf 101715631349911) (lf 101715631349911)) (lf 93696104730989123407855654) (lf 14094467220) (lf 2040040)) (node (node (lf 53330676293661) (lf 136351522422836) (lf 53330676293661) (lf 53330676293661)) (lf 1548349) (lf 6510288929) (lf 3277077)))) (node (node (node (node (lf 1409359877) (lf 3375401) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 15301640256) (lf 417827) (lf 417827)) (lf 1135011022429913244) (lf 107598678076773038304034852)) (node (node (lf 95118293082253) (lf 3514795) (lf 95118293082253) (lf 95118293082253)) (node (lf 8560118009301034123400) (lf 16644923512) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007083520135) (lf 132506789388457)) (node (node (lf 47830433718291) (lf 92369177608216) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849681) (lf 16040730831) (lf 132507192074449)) (node (node (lf 837756402579759250) (lf 14362001443) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558569) (lf 53332287348761) (lf 16980590828))) (node (node (node (lf 1543577607) (lf 3391797) (lf 1543577607) (lf 1543577607)) (node (lf 99517413531813) (lf 15436636262) (lf 99517413531813) (lf 99517413531813)) (lf 12819292335) (lf 108203214782563847118798918)) (node (node (lf 927837190414786694) (lf 3285391) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315267629) (lf 99135754491495030974873608) (lf 1941739)) (node (node (lf 118208171548823) (lf 86871887822876) (lf 118208171548823) (lf 118208171548823)) (lf 12282405043) (lf 132506252353743) (lf 974899)) (node (node (lf 846764701413179532) (lf 16912769148) (lf 846764701413179532) (lf 846764701413179532)) (lf 101717107974313) (lf 53332555702301) (lf 8389599297))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 56627600613383) (lf 131954818023496) (lf 56627600613383) (lf 56627600613383)) (lf 1728707) (lf 1908841)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 876635) (lf 132507057627309)) (node (node (lf 1253401) (lf 138548935098396) (lf 1253401) (lf 1253401)) (lf 101716973625493) (lf 5839151123) (lf 8121131061)) (node (node (lf 18144022470673) (lf 100067638165556) (lf 18144022470673) (lf 18144022470673)) (lf 4094124083) (lf 123710025097375) (lf 3260675))) (node (node (node (lf 110511187370119) (lf 3162443) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486285992611741450374) (lf 136354475212896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8412634141899923931268) (lf 57731139051561)) (node (node (lf 99516339626131) (lf 9664200720) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 15906513101) (lf 16175194287)) (node (node (lf 101715631349897) (lf 136350046027806) (lf 101715631349897) (lf 101715631349897)) (lf 93696104730988573316399126) (lf 52232775721031) (lf 16712007864)) (node (node (lf 53330676293649) (lf 13087719478) (lf 53330676293649) (lf 53330676293649)) (lf 35738221977645) (lf 123709957996704) (lf 3490073))))) (node (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (node (lf 123705863954577) (lf 126456051843126) (lf 123705863954577) (lf 123705863954577)) (lf 68723570810925) (lf 6913040483)) (node (node (lf 110511187370117) (lf 3391821) (lf 110511187370117) (lf 110511187370117)) (node (lf 89464347826477860678582308) (lf 131956697071716) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 47833655336967) (lf 132506789404901)) (node (node (lf 99516071190661) (lf 123154966773776) (lf 99516071190661) (lf 99516071190661)) (lf 26941055115281) (lf 1062963875027648652) (lf 8855513644349823500462)) (node (node (lf 828750302635262088) (lf 12080930868) (lf 828750302635262088) (lf 828750302635262088)) (lf 105015642742935) (lf 103367511432038939215151126) (lf 2072827))) (node (node (node (lf 9463472261) (lf 3522857) (lf 9463472261) (lf 9463472261)) (node (lf 1859747) (lf 16643981376) (lf 1859747) (lf 1859747)) (lf 35738356244511) (lf 1062977070778040516)) (node (node (lf 918828892453707908) (lf 3506533) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1433773) (lf 138555109113976) (lf 1433773) (lf 1433773)) (lf 7896134315035445444742) (lf 136905372803241)) (node (node (lf 47830433718279) (lf 13087473688) (lf 47830433718279) (lf 47830433718279)) (lf 797232803100295312) (lf 16040714383) (lf 8892402629997261095088)) (node (node (lf 1286173) (lf 15302156388) (lf 1286173) (lf 1286173)) (lf 66524279136281) (lf 66526963769369) (lf 16846282975))) (node (node (node (lf 4764917767) (lf 3359031) (lf 4764917767) (lf 4764917767)) (node (lf 99517413499013) (lf 16107724912) (lf 99517413499013) (lf 99517413499013)) (lf 4362592317) (lf 131407277777123)) (node (node (lf 7674638247921714299016) (lf 3359091) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686309) (lf 110514274869385) (lf 68727060930661)) (node (node (lf 118208171532435) (lf 100066027552796) (lf 118208171532435) (lf 118208171532435)) (lf 6863008549520194945170) (lf 114912724066449) (lf 679987)) (node (node (lf 105014166282395) (lf 13087604776) (lf 105014166282395) (lf 105014166282395)) (lf 136901614297241) (lf 53332690001951) (lf 8121098305))) (node (node (node (lf 40133852209159) (lf 3178821) (lf 40133852209159) (lf 40133852209159)) (node (lf 100617059377319) (lf 126458199326806) (lf 100617059377319) (lf 100617059377319)) (lf 11953832472922519257092) (lf 66528037642343)) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 1695939) (lf 8855504637150434525356)) (node (node (lf 84628054252200188107210772) (lf 100066161770526) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 846776247694688404) (lf 14698602707) (lf 8121147479)) (node (node (lf 53328528793625) (lf 117659824472116) (lf 53328528793625) (lf 53328528793625)) (lf 12685107355) (lf 14967038159) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 123705863905425) (lf 136351656640566) (lf 123705863905425) (lf 123705863905425)) (lf 139100906021021) (lf 55531981545509)) (node (node (lf 110512261243017) (lf 3490135) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 15772467302) (lf 97318121824421) (lf 97318121824421)) (lf 98530627489893313900199942) (lf 132506789404873)) (node (node (lf 10537312389) (lf 131951059927056) (lf 10537312389) (lf 10537312389)) (lf 62126769446953) (lf 7449747535) (lf 7584194641)) (node (node (lf 50029859676187) (lf 1335360) (lf 50029859676187) (lf 50029859676187)) (lf 855785096552431766) (lf 122060220809414) (lf 2056379))) (node (node (node (lf 10000375941) (lf 3260715) (lf 10000375941) (lf 10000375941)) (node (lf 29139809902597) (lf 14362001475) (lf 29139809902597) (lf 29139809902597)) (lf 34638576148511) (lf 1062977070777794724)) (node (node (lf 43432789811215) (lf 3457383) (lf 43432789811215) (lf 43432789811215)) (lf 1433763) (lf 48933166964805) (lf 8855486620552901755048)) (node (node (lf 47832447049751) (lf 125354526933016) (lf 47832447049751) (lf 47832447049751)) (lf 1080961228892078224) (lf 53331750395977) (lf 974965)) (node (node (lf 88521223397525) (lf 1335403) (lf 88521223397525) (lf 88521223397525)) (lf 31339638497305) (lf 104576584825608357357961242) (lf 16779165918))) (node (node (node (lf 11208302727) (lf 3522871) (lf 11208302727) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 16913031292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1597507) (lf 128108608413863)) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 1044949476249747652) (lf 68726792429613)) (node (node (lf 118209782210711) (lf 109961632350236) (lf 118209782210711) (lf 118209782210711)) (lf 93091568025198314593337364) (lf 132506252353737) (lf 2056371)) (node (node (lf 8191075032088930599054) (lf 125355600674856) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 136901614182553) (lf 123710025195735) (lf 1729450434685173824))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005875314855) (lf 136353804124246) (lf 127005875314855) (lf 127005875314855)) (lf 112713432342661) (lf 66527500754985)) (node (node (lf 15944596496389) (lf 85771570872336) (lf 15944596496389) (lf 15944596496389)) (lf 12819226791) (lf 1053962173398220994) (lf 62129856897103)) (node (node (lf 88520954929301) (lf 109961766567966) (lf 88520954929301) (lf 88520954929301)) (lf 34638307680295) (lf 1720516) (lf 7986667575)) (node (node (lf 35736342732825) (lf 12080472116) (lf 35736342732825) (lf 35736342732825)) (lf 12550824091) (lf 8265145767599913156766) (lf 3457287)))) (node (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 13422362688) (lf 1335331) (lf 1335331)) (lf 139100905906333) (lf 107598382910851810972958756)) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 8560118009301034123428) (lf 16107044971) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 113812943986823) (lf 128108608430249)) (node (node (lf 1237015) (lf 86871619387416) (lf 1237015) (lf 1237015)) (lf 91882494649641645491191824) (lf 7449731087) (lf 132507192107241)) (node (node (lf 120407194837147) (lf 1597603) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813353) (lf 999917328870719638) (lf 8389501021))) (node (node (node (lf 13221666949) (lf 3178801) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275589) (lf 15301640259) (lf 55528894275589) (lf 55528894275589)) (lf 12819325111) (lf 56631493189671)) (node (node (lf 96217938927759) (lf 3342701) (lf 96217938927759) (lf 96217938927759)) (lf 1417261) (lf 57729796874249) (lf 909419)) (node (node (lf 118207768879251) (lf 131951596797976) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 62127843385361) (lf 1007735)) (node (node (lf 6936696433977169445004) (lf 16643981347) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 66524816023593) (lf 16846119067) (lf 137454927200446))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (node (lf 56628003282983) (lf 126457259802696) (lf 56628003282983) (lf 56628003282983)) (lf 811075) (lf 1044962122311188646)) (node (node (lf 10403094675) (lf 3473785) (lf 10403094675) (lf 10403094675)) (lf 15906218125) (lf 1044949476249731208) (lf 132507057823917)) (node (node (lf 7896026205551489900690) (lf 126454307012636) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 101716973740181) (lf 8855378520966094717072) (lf 137454121795762)) (node (node (lf 8191210140077751713934) (lf 131952670539816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1116994424494424216) (lf 15101321431) (lf 3195139))) (node (node (node (lf 92918464454791) (lf 3457353) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005338427527) (lf 15033262176) (lf 127005338427527) (lf 127005338427527)) (lf 15369609413) (lf 62129454227497)) (node (node (lf 10182836931262867980292) (lf 92368640737296) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16040583343) (lf 5167947789) (lf 132507192058063)) (node (node (lf 88520954912905) (lf 126454441230366) (lf 88520954912905) (lf 88520954912905)) (lf 93696104730989123407855638) (lf 1605780) (lf 16712007864)) (node (node (lf 35736342700049) (lf 138550545711156) (lf 35736342700049) (lf 35736342700049)) (lf 35738222026805) (lf 106389051217826615441096736) (lf 3375385)))) (node (node (node (node (lf 4630585349) (lf 3408169) (lf 4630585349) (lf 4630585349)) (node (lf 811043) (lf 15435874368) (lf 811043) (lf 811043)) (lf 1135011022429847708) (lf 130307766132963)) (node (node (lf 112710479126669) (lf 3375461) (lf 112710479126669) (lf 112710479126669)) (node (lf 8560118009301034107016) (lf 16912449643) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023109831) (lf 136904835899593)) (node (node (lf 17044108140551) (lf 98966247473176) (lf 17044108140551) (lf 17044108140551)) (lf 97318390276241) (lf 14966972615) (lf 132507057856721)) (node (node (lf 981871590655615122) (lf 14362632278) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558553) (lf 66526426882121) (lf 139105000063164))) (node (node (node (lf 4764803079) (lf 3424565) (lf 4764803079) (lf 4764803079)) (node (lf 95119098552453) (lf 876611) (lf 95119098552453) (lf 95119098552453)) (lf 12819292319) (lf 108203214782563847118798886)) (node (node (lf 927837191354310790) (lf 3309935) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094009381) (lf 99135754527523827993837576) (lf 1958123)) (node (node (lf 100615582834823) (lf 10469269532) (lf 100615582834823) (lf 100615582834823)) (lf 12550840499) (lf 123709085573265) (lf 1007715)) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (lf 101717107974297) (lf 68725718491165) (lf 8389533793))) (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 136352864600136) (lf 56628540203047) (lf 56628540203047)) (lf 1859779) (lf 62129454243941)) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (lf 4228259887) (lf 12175328519692063703106) (lf 139104127590605)) (node (node (lf 48929945346057) (lf 10603487262) (lf 48929945346057) (lf 48929945346057)) (lf 103915996881045) (lf 6107586579) (lf 8389566565)) (node (node (lf 35736342749213) (lf 12080119860) (lf 35736342749213) (lf 35736342749213)) (lf 8254906427) (lf 15101321375) (lf 3293443))) (node (node (node (lf 110512261111943) (lf 3195211) (lf 110512261111943) (lf 110512261111943)) (node (lf 8486322024707295297670) (lf 138553498501216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1630279) (lf 66528037642313)) (node (node (lf 10537312403) (lf 9664225296) (lf 10537312403) (lf 10537312403)) (lf 35737416622121) (lf 14027432077) (lf 132507191861423)) (node (node (lf 720660063086346376) (lf 138549069316126) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015777091763) (lf 48934106488855) (lf 2056315)) (node (node (lf 88521357631633) (lf 109963377180726) (lf 88521357631633) (lf 88521357631633)) (lf 35738221977629) (lf 15101313184) (lf 3522841))))) (node (node (node (node (node (lf 1204357) (lf 3490079) (lf 1204357) (lf 1204357)) (node (lf 88521223381137) (lf 12214689846) (lf 88521223381137) (lf 88521223381137)) (lf 68723570810909) (lf 15504023779)) (node (node (lf 110512261111941) (lf 3359063) (lf 110512261111941) (lf 110512261111941)) (node (lf 89464347826474012186542088) (lf 136354743648356) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56629748359175) (lf 136904835916005)) (node (node (lf 10268876933) (lf 125353990062096) (lf 10268876933) (lf 10268876933)) (lf 62125695672361) (lf 1695823) (lf 1974385)) (node (node (lf 1269787) (lf 12214255651) (lf 1269787) (lf 1269787)) (lf 855785096552530086) (lf 103367511405016791359471638) (lf 16980599003))) (node (node (node (lf 10000343173) (lf 3162411) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 16912449600) (lf 1351717) (lf 1351717)) (lf 35738356211759) (lf 1062977070778040484)) (node (node (lf 1171471) (lf 3539301) (lf 1171471) (lf 1171471)) (lf 1417379) (lf 8486430125394151096454) (lf 132506789159081)) (node (node (lf 47832447000599) (lf 109961363914776) (lf 47832447000599) (lf 47832447000599)) (lf 1080961229026328744) (lf 8781650092566125265038) (lf 1085498367919390896)) (node (node (lf 33537051025429) (lf 15435874339) (lf 33537051025429) (lf 33537051025429)) (lf 35737953542185) (lf 66526426767385) (lf 16846282943))) (node (node (node (lf 4765048839) (lf 3408183) (lf 4765048839) (lf 4765048839)) (node (lf 125906229502117) (lf 16643981379) (lf 125906229502117) (lf 125906229502117)) (lf 4362592305) (lf 128108608643271)) (node (node (lf 7674638256168252850316) (lf 3391859) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685025453) (lf 128106595147913) (lf 62129722662989)) (node (node (lf 118209782145171) (lf 10469507100) (lf 118209782145171) (lf 118209782145171)) (lf 1482805) (lf 132506252353741) (lf 111830139851395718072385586)) (node (node (lf 105014166282391) (lf 109962437656616) (lf 105014166282391) (lf 105014166282391)) (lf 101716973658265) (lf 52232909938719) (lf 8120967233))) (node (node (node (lf 22541666164741) (lf 3227973) (lf 22541666164741) (lf 22541666164741)) (node (lf 96218610196615) (lf 14362173526) (lf 96218610196615) (lf 96218610196615)) (lf 11953940561512599404548) (lf 62129454243913)) (node (node (lf 15944596496403) (lf 3211649) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 1794255) (lf 9298240007368015970476)) (node (node (lf 84628054252196339615170568) (lf 10603724830) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 846777897163456660) (lf 14430134419) (lf 8121147447)) (node (node (lf 35736342749201) (lf 123157382692916) (lf 35736342749201) (lf 35736342749201)) (lf 16845873339) (lf 122609976598687) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1335431) (lf 1335431)) (node (lf 725166411895472272) (lf 138550679928886) (lf 725166411895472272) (lf 725166411895472272)) (lf 103915996946589) (lf 64328208785445)) (node (node (lf 7379454313395251101828) (lf 3539287) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824393) (lf 131956831289446) (lf 97318121824393) (lf 97318121824393)) (lf 98531217785703672605851654) (lf 132506789404841)) (node (node (lf 12147990677) (lf 136349106503696) (lf 12147990677) (lf 12147990677)) (lf 62125695639569) (lf 6375989319) (lf 7584194609)) (node (node (lf 10404369013426501156891) (lf 548899) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 855784546461073558) (lf 122060220809366) (lf 16846119099))) (node (node (node (lf 11074117765) (lf 3309867) (lf 11074117765) (lf 11074117765)) (node (lf 55528894308389) (lf 14362894422) (lf 55528894308389) (lf 55528894308389)) (lf 34638307647519) (lf 1892455)) (node (node (lf 9961593105863934074886) (lf 3506535) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532079) (lf 40136939708425) (lf 9150634525732254580904)) (node (node (lf 47832446984199) (lf 126454038577176) (lf 47832446984199) (lf 47832446984199)) (lf 1466419) (lf 44535388905489) (lf 958563)) (node (node (lf 103914654638235) (lf 1925283) (lf 103914654638235) (lf 103914654638235)) (lf 66524279119913) (lf 14967070931) (lf 16779165886))) (node (node (node (lf 13355786375) (lf 3359035) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 117661166649416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 565315) (lf 131407143297191)) (node (node (lf 1812111379) (lf 3375481) (lf 1812111379) (lf 1812111379)) (lf 11611185293) (lf 936859236700815496) (lf 110016824881924623630434348)) (node (node (lf 118209782145159) (lf 117658213859356) (lf 118209782145159) (lf 118209782145159)) (lf 93091568007182266614972436) (lf 123709085524113) (lf 1859795)) (node (node (lf 8191210140627843104918) (lf 126455112319016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 833265998702641304) (lf 15101321435) (lf 14167657960940944228416))) (node (node (node (lf 40133852274697) (lf 3342663) (lf 40133852274697) (lf 40133852274697)) (node (lf 127004935774343) (lf 138552827412566) (lf 127004935774343) (lf 127004935774343)) (lf 15369576645) (lf 57731273269289)) (node (node (lf 29139004497941) (lf 86871082516496) (lf 29139004497941) (lf 29139004497941)) (lf 11745419407) (lf 1679437) (lf 62129856897071)) (node (node (lf 101715094462613) (lf 117658348077086) (lf 101715094462613) (lf 101715094462613)) (lf 34638307581975) (lf 1720468) (lf 2039929)) (node (node (lf 53328528777241) (lf 15772057652) (lf 53328528777241) (lf 53328528777241)) (lf 16845856923) (lf 1843297) (lf 3293455)))) (node (node (node (node (lf 873787397950718084) (lf 3309863) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 303139) (lf 14362001472) (lf 303139) (lf 303139)) (lf 851282596235411612) (lf 107598678058756990325784612)) (node (node (lf 42333143965709) (lf 3375457) (lf 42333143965709) (lf 42333143965709)) (node (lf 8560081976655523119240) (lf 16108052592) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023060679) (lf 136905372803301)) (node (node (lf 17044108140563) (lf 10200834072) (lf 17044108140563) (lf 17044108140563)) (lf 97318524493969) (lf 14027448519) (lf 132507192107217)) (node (node (lf 120407060603027) (lf 13422362659) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813337) (lf 53332287348809) (lf 8389500989))) (node (node (node (lf 13221798021) (lf 3309873) (lf 13221798021) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 15302418532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819325087) (lf 65428391780391)) (node (node (lf 113810124972175) (lf 3211631) (lf 113810124972175) (lf 113810124972175)) (lf 3288703013) (lf 99135754527527676485877828) (lf 876643)) (node (node (lf 87421443301511) (lf 136349643374616) (lf 87421443301511) (lf 87421443301511)) (lf 3959873587) (lf 123709085573321) (lf 974947)) (node (node (lf 720662262378037388) (lf 16644333688) (lf 720662262378037388) (lf 720662262378037388)) (lf 66524816023577) (lf 1126021967331868826) (lf 8389599345))) (node (node (node (lf 13355901063) (lf 3375425) (lf 13355901063) (lf 13355901063)) (node (lf 30239321546759) (lf 13422649416) (lf 30239321546759) (lf 30239321546759)) (lf 1614019) (lf 1071984270166769830)) (node (node (lf 12013707411) (lf 3506553) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488437388) (lf 630851) (lf 139104396091597)) (node (node (lf 7896026205551489900678) (lf 131951865233436) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103916265447589) (lf 1728595) (lf 8389599349)) (node (node (lf 1318945) (lf 136350717116456) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 123710025162911) (lf 3227907))) (node (node (node (lf 110510650499207) (lf 3490121) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005875298439) (lf 15772418144) (lf 127005875298439) (lf 127005875298439)) (lf 13758931077) (lf 66527500738633)) (node (node (lf 99516071190675) (lf 98965710602256) (lf 99516071190675) (lf 99516071190675)) (lf 16040452239) (lf 100344827939109294114897932) (lf 132507192058031)) (node (node (lf 101715631349909) (lf 15771877406) (lf 101715631349909) (lf 101715631349909)) (lf 93696104703966975552176150) (lf 1761367) (lf 2039992)) (node (node (lf 53328528744465) (lf 12214337590) (lf 53328528744465) (lf 53328528744465)) (lf 33539064504349) (lf 123710025113761) (lf 3408153)))) (node (node (node (node (lf 4630618117) (lf 3424553) (lf 4630618117) (lf 4630618117)) (node (lf 1351843) (lf 876608) (lf 1351843) (lf 1351843)) (lf 1135011022027194524) (lf 130307497681093)) (node (node (lf 112711552868493) (lf 3391845) (lf 112711552868493) (lf 112711552868493)) (node (lf 876591) (lf 16913358972) (lf 876591) (lf 876591)) (lf 118211393151111) (lf 136904835899561)) (node (node (lf 30238650343447) (lf 100065759117336) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833321) (lf 16040714439) (lf 132507057856689)) (node (node (lf 981886983952629915) (lf 15033172003) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524816023607) (lf 48934106505241) (lf 16980590780))) (node (node (node (lf 2617368583) (lf 3473717) (lf 2617368583) (lf 2617368583)) (node (lf 125905692598437) (lf 1925187) (lf 125905692598437) (lf 125905692598437)) (lf 12819226783) (lf 108203214755541699262988326)) (node (node (lf 114910844559501) (lf 3342703) (lf 114910844559501) (lf 114910844559501)) (lf 7315234853) (lf 99135754527527676485877768) (lf 1925347)) (node (node (lf 118207768879239) (lf 10940022812) (lf 118207768879239) (lf 118207768879239)) (lf 12148170899) (lf 132505178595473) (lf 1007667)) (node (node (lf 52231030431771) (lf 100066832859176) (lf 52231030431771) (lf 52231030431771)) (lf 136901614297269) (lf 1826911) (lf 8389533761))) (node (node (node (lf 22541129293831) (lf 3506497) (lf 22541129293831) (lf 22541129293831)) (node (lf 56628540137479) (lf 138551887888456) (lf 56628540137479) (lf 56628540137479)) (lf 1613893) (lf 66527500755045)) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 1695949) (lf 139104127590573)) (node (node (lf 48929945329673) (lf 10940039198) (lf 48929945329673) (lf 48929945329673)) (lf 846777897163571364) (lf 1761491) (lf 8389566517)) (node (node (lf 53328528793629) (lf 12080144436) (lf 53328528793629) (lf 53328528793629)) (lf 94905178124558541550665754) (lf 14967070935) (lf 3326211))) (node (node (node (lf 84122371432581) (lf 3244363) (lf 84122371432581) (lf 84122371432581)) (node (lf 1384489) (lf 126459138850916) (lf 1384489) (lf 1384489)) (lf 47834058006599) (lf 66528037642281)) (node (node (lf 12147925139) (lf 13087408144) (lf 12147925139) (lf 12147925139)) (lf 62125695688745) (lf 15906480325) (lf 16040911055)) (node (node (lf 828750302635278484) (lf 11274616867) (lf 828750302635278484) (lf 828750302635278484)) (lf 105015777091735) (lf 52232641470535) (lf 8389615707)) (node (node (lf 123705863954589) (lf 117659958689846) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311925) (lf 123709957996704) (lf 3293467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a9e1da839f137d 0x2aa624185970b01 0x42c122840f06cd 0x2ab619d83889557) (w 0x2abe085824106cd 0x2ac616682cf0369 0x160a44fc8df113d 0x221c2c1c5890e72)) (q (w 0x5a42c4c7f50fd6 0x2ace2e2859b0e73 0x221a55ac5e50b19 0x2ae64388ab791ca) (w 0x1d0c1bb4abb8b06 0x22b44258abd8c7e 0x222c44687e50fce 0x120c33782590b06))) (q (q (w 0x239442247e58eda 0x1eb2560c7f5157f 0xd423d4ac38e96 0x1e6c2b6856f0da2) (w 0x66a562c5610f0e 0x68a0d6c1ad01aa 0x2b1e0db81bb07ca 0x2b262c28ab70fe9)) (q (w 0x1bc2cf8acb82d2 0x1cec3a28584959b 0x17642e784ec959f 0x2b4e3a5856e95a3) (w 0xcc41ba4ad58f36 0x1e143cd4ad7825a 0x2b6e09d858e95b3 0x2b7607b8105002d)))) (q (q (q (w 0x2b7e0c880fb0369 0x2b860988137002d 0x164a571c12d0b0d 0x15c2572c5d30922) (w 0xd32573c11108e2 0xea41fe8ae981de 0x2702575c7450e62 0x27d2576ca25079a)) (q (w 0x80c0c14aef95b2 0x2bce1e389c095e3 0x200257ac6050c75 0x1e143cf480191be) (w 0x2be6084856e95ef 0x2b6257dc8df10b1 0x288c50d8afd8da2 0x15342fc4aff944e))) (q (q (w 0x1fac46287469603 0x2c0e2ee85fc918b 0x2c161e383cb13ad 0x1dca583c43f0565) (w 0x294453d8b098d22 0x234c41e4b0b94e6 0x22b4461888a907b 0x2c3e55f8838961b)) (q (w 0x1bcc3d74b1186e6 0x2c56354877a9627 0x286a58bc43d0711 0x2c664e08a250d3e) (w 0x189258dc46f09a1 0xf044fb4b1d8d42 0xe641a74b1f9382 0x226644d88989643))))) (q (q (q (q (w 0x2bee2258afb1075 0x20ec1a74b238692 0x125c2c847e38fc6 0x2bb65768920964b) (w 0x27ca593c4690ad9 0x2c1658289bd079a 0x164a594c7850f39 0x2cb62f48b2b8932)) (q (w 0x29c2597c3c91629 0x2afc42b4b318cbe 0x216c41e83529667 0x20f6591844b0e66) (w 0x250a591c6a30ef5 0x1b5c56c49438212 0x2cde2348574966b 0x180a59cc84506e5))) (q (q (w 0xcc45904b3b8a9a 0xd4c39983489643 0xd4e08489bc8693 0x60259ec10913e5) (w 0x1f9c4014b3f8212 0x200e16882b28fcf 0x27725a0c10913e9 0x90c14e4af395e6)) (q (w 0x2d1608489f09687 0x137441788951101 0xcfc1b048818546 0x3fc00b4b4781fe) (w 0x2d2e24c80169693 0x20c25a6c23b06cd 0x2c82418c2a30fc2 0x1642588c3991622)))) (q (q (q (w 0x237c4684b4f8932 0x157c2b74b519076 0xcc43b38b1096a7 0x2d563a186169623) (w 0x2b6a5abc4130f3d 0x40c4a14adb8bd2 0x134427c84d29287 0x2d6e16282b296b3)) (q (w 0x5a5aec8df1075 0x281a5afc9b71492 0x29725b0c9d10782 0x21025b1c9c7079a) (w 0x3f42ba4b659136 0x1e145ab4b6788d2 0x2dae21a82b296d3 0x2d2a5b6c3c90ee9))) (q (q (w 0x82450c4b4b88b2 0x87c110829896df 0x2dce36187a296e3 0x22a25bac2030bf9) (w 0x2de644e8b7791ca 0x18fa5bdc7530715 0x1e1c2db4b7d96f2 0x20be41782a296ff)) (q (w 0x2e0610185dd0c01 0x2e0e4e583cd14f5 0x16da5c2c4ff0e41 0x24d20cbc569032e) (w 0x25ac00b45698f8a 0x4fc09a896b92be 0x2b844b74b878276 0x2b865c3899d145e)))))) (q (q (q (q (q (w 0x884111838b1311 0x4f40998016970f 0x2d260888b489713 0x1d525c5c55f0b1d) (w 0xefc48f4b8d86aa 0xf2c4ed4b8f923a 0x1dca5c7cb8f078a 0x237c40e464d8c9a)) (q (w 0xd2c1428b919076 0x2e4e117830d0cea 0x2e5640f88d310b5 0x21342c587e9111d) (w 0x2e662378628972f 0x24523c7c78f0ea9 0x1e143d64b9b83d2 0x2e7e03888ea973b))) (q (q (w 0xc41588cd0fad 0x18a416886e69743 0x10441594ba38c4a 0x207e469881e974b) (w 0xd8a5d2c40b1749 0xcc41a54ba7848a 0x2eae19d83629753 0xe4c5d6c33106e5)) (q (w 0x2ec604e80c2975f 0x2ece20684150565 0x1f7a5dac22f0c2d 0xcfc07147df8fc2) (w 0x2ede1a087548fc3 0x212c5dcc89b1119 0x2ef611782849777 0xd041594bbf8cea)))) (q (q (q (w 0x24745c78aac9783 0x1e1c3aa4bc3923e 0x8bc33d8616978b 0x145c36d84ec978f) (w 0x2f2622c87290e46 0x2f2e39482cb0e41 0x2b5a5e6cbbb0b05 0xfa43aa4ad78eda)) (q (w 0x1c845e586e887d3 0x2f463c682b2979f 0x2aca5e9cbbb06ed 0x226c43b4ab38242) (w 0x1ff63f487fc90ef 0x1f5e3ec87d70005 0x12f23ecc7eb1671 0x64c0e74b398cf6))) (q (q (w 0x1e3e2b2878e97ab 0x22fa59cc0731671 0x1cc4a64bd79062 0xcec1af4bd99282) (w 0x20963f4882497b7 0xaca426c7e91099 0x1fa44214bdd84d2 0x2e865d082a28fd3)) (q (w 0xa8a5efc3bf1755 0x1cc25e482b9056 0x2f8e33d8a8497c3 0xaca43fc87f09b9) (w 0x23025f2c40f0812 0x6542db48c19186 0x2fa63c585e317cf 0x20ee41d88df0fed))))) (q (q (q (q (w 0x227c4394beb82d6 0x2fbe1868bbe97db 0xd825f8c89f1039 0xb341b04bf38066) (w 0xea41ce89da97eb 0x27dc1cb89dc97ef 0x230c43a4bf797ee 0xd125fcc7f910eb)) (q (w 0xefc5ed40df81be 0x1cc03788f497f7 0x2ffe1df8aac97fb 0x251a600c6df0c4d) (w 0xa601c1f903de 0x20823e8c7d30fa2 0x20863fc87d39186 0x160a5e9cbd30b0d))) (q (q (w 0x1b045e84c05822a 0x27dc1d989be97a3 0xe741d089c0980f 0x7945594c07980e) (w 0x302607281649567 0x302e3b6842906f1 0xdc2606c7850f5d 0x25921b8c3790e76)) (q (w 0xb4c20b43798242 0x304641d834e981f 0xdda609c0ef12ad 0x117c25c4c158662) (w 0x11645a984a4982f 0x306e23c86289833 0x1dd260ec7450b0d 0x1cc42c34c1f877e)))) (q (q (q (w 0x308e078816a9843 0x3096117867b050d 0x1fae3f5884506ed 0x21163fd8b650699) (w 0x1cc39c4b658e5a 0x2fe65fc8168984f 0x31a614c12112d9 0x11e42ba4c2b8642)) (q (w 0x25b40398960985b 0x30c60728572985f 0x1d52619c0731849 0x38a61ac5630686) (w 0x1ed2071c0fd0322 0x23944384c37886e 0x30ee03f80c29873 0x244261ec8e51035))) (q (q (w 0x1db45e94c3f8616 0x31062148bae97a7 0x310e1f783ed0ea9 0x106261dc0991875) (w 0x1e3461b441987ca 0x2ee17780ba986f 0x251a622c08d0309 0x2eec2c34c47880e)) (q (w 0x1de21bdc76d06f6 0xb3420e4c498796 0x106c154841e9897 0x107e3df8a188837) (w 0x29e2626cb0f0699 0x117c2ba4c4f8f7e 0xa12629c61118a3 0x157c2b84c55904a))))))) (q (q (q (q (q (q (w 0x3166472889c98af 0xd3c62dc7430c25 0x234c42188a118bb 0x210e47188e110c6) (w 0x228639484fb0e45 0x5aa469c2ef0179 0x1cc34082891042 0x238e039828891c3)) (q (w 0xe443bb4c5f8d02 0x4c007815298c3 0x161c3a0863a98c7 0x319e34b877a98cb) (w 0x2202634c54f099d 0x1dd2635c18b031a 0x181c32a4c6d8d16 0x140a94c6f8d0e))) (q (q (w 0x26c0dd4c71800e 0x31d638082b298e7 0x2fea63bc5d30b19 0x16325f9c33b17e6) (w 0x164263cc5650b9a 0x164263dc1470ace 0x192c3954c7d8abe 0x1b4480464b8e4e)) (q (w 0x17743d84c7f80e6 0x320e34e87789903 0xaa419e824d06bd 0xe443bb8a0c990b) (w 0x15c02c838a990f 0x34c0198b5e9913 0x322e19d836117b6 0x2d22646c7410c7d)))) (q (q (q (w 0xdc1264b4988b2 0x324655c84bc991f 0x2892649c6070ca5 0x32561c883b90eee) (w 0xd8a64bc04d0305 0x326608281850052 0x1d0c44d88af0c7d 0x1da42c3837b111a)) (q (w 0x2236084836286f7 0x2a5a64dc5410c05 0x229264eca590d46 0x1b0c3ce48a59136) (w 0x32864458580993f 0x1802456c8c31159 0x174c3004ca38a76 0x30f44544ca58a76))) (q (q (w 0xb9409e827a987b 0x329e1c383890442 0x2e82654c0ab18d5 0x62c0c480a90156) (w 0x2ae0ed81c10386 0x1eb2655c47d0cb1 0x230c4514cad8dd6 0x32be34387789147)) (q (w 0xd8c1b083e11895 0x32c608483609897 0xe1a17cc0b505f1 0x32342c34cb384e6) (w 0x160c55b88ce996b 0x64e0c983f0996f 0x248265cc45f0c2d 0x15464b4c95992a))))) (q (q (q (q (w 0x32ee64c8b88992f 0x2a7a65ec6d10f39 0x32fe36086bb0f3a 0x3306535848314b5) (w 0x2d6a443cc59110d 0x13c32a4b5b85ce 0x330e084857098b3 0x1eba662cb3d02fd)) (q (w 0x332632c8cc78e92 0xd8a665c75106bd 0x13ec30147518ea2 0x1f7e3ef8002999b) (w 0x2a12667c5d50b25 0xe2a668c67f0cf2 0x120c1bd4cd384ee 0x1bec379827a86f7))) (q (q (w 0x10d41f387af070e 0x33545d3841c99ab 0x9fc0b6813d1712 0x8243c8833b1492) (w 0xe44512839b141a 0xd8a59fc391167e 0x2ab41f0841d059a 0xe4459f817102ea)) (q (w 0x1e441cd8a0d0676 0x2daa59fca250412 0x4f46454b6b8876 0x9ec2a6864a9917) (w 0x914168804d011e 0xacc08483670302 0x2ab41c5843b086a 0xe4413f8b3f1916)))) (q (q (q (w 0xe6c506833b1536 0x1072325c20d144a 0xb1c1928b3f855e 0x2d6c59e836699af) (w 0x335c6458aad086a 0xd1c1c8827f0c96 0x1e441cd8a0d1536 0x192e5128209041a)) (q (w 0xd8a645c7bf1449 0x322c5504cd78492 0x32ea325c64b1917 0xd1c662833b1492) (w 0xe6c50683910c96 0xbc41c3464b944a 0x32ee3c2843b0f5e 0xcec55682ed0715))) (q (q (w 0x102c65d82b299b3 0xe4466ec41119b7 0xe6c506833b1536 0x337e3258aa5144a) (w 0x2ab43ce84351005 0xd7c0b687851976 0x2a6c1c88cdf06c2 0x28941cd8a0d0676)) (q (w 0x3312325c64b154a 0xe443258c991712 0x283419d8a49068e 0x1c9a325ca250736) (w 0x141456848038d86 0x33543d886e30bee 0x336c20e843507ce 0xd8c5d3802f006e)))))) (q (q (q (q (q (w 0x335c5108a1304fe 0xed41d189f70676 0x27dc19d83610722 0xf9e1da83910746) (w 0xf9a371c6050c79 0x4f456e8b890412 0xed41d189f71426 0xe445c48c990c96)) (q (w 0xe8c4fb833b1426 0x134a1f3c64b076a 0x2fd41b14a498936 0x2dac19d810915a3) (w 0x163a56eca21155a 0xe4456e4b898baa 0x192c1da83a313ee 0x140ac43e787ce))) (q (q (w 0x1ddc1f34159800e 0xc2c48643e78722 0xe8c4fb464b861a 0xe6c5064add944a) (w 0x218256ecadd076a 0x2dac556486190c6 0x2fd6302863e974f 0x3252662c7690906)) (q (w 0xcec66e4c9587ce 0x24441878aa299ab 0x153434684d299b7 0x229645287fa99bb) (w 0x337e02680530181 0x552670c59f14b9 0x12f20aac157001a 0x24da0abc8a91872)))) (q (q (q (w 0xecc1f383b518c2 0x1541c343e7992a 0x87c111888c9153 0x26da61cc3e70722) (w 0x30e448c83b90eee 0x27721dcc3e70722 0xf9e1d783b9076a 0x289261cc6070ca1)) (q (w 0xf9c1dc89f3074e 0xf9e24185808773 0x23ec64ac30f1445 0xee663083b899c7) (w 0x1e6a404c8631011 0x126c66e48638c42 0x1eec3418a5e99bb 0x10044a24ce58ee2))) (q (q (w 0x1bec5e84ce7941e 0x2552674c7b30f62 0x2532675ca930802 0x1ec2676ca5f0802) (w 0x1cfc3be83750842 0x1eec3e28aa28e7f 0x1b44647836299df 0x15d456a87530db2)) (q (w 0x1b92647c10915f2 0x13fc1b18ad10c46 0x2be42ba8ad50ea6 0x1aec56a4cf18212) (w 0x323e647810919e2 0x33c6341867f14b5 0x33ce19d8139162d 0x30dc583cb0719d1))))) (q (q (q (q (w 0x4b45074cf58de6 0x1d243154cf792fa 0xacc21b87b099f3 0xb3c1264cfb97a2) (w 0x14c4694cfd805e 0x2ee02980ba91a7 0xd1267ec21f19f9 0x116425443458446)) (q (w 0x1c1635e87048953 0x1822253c459094d 0x1164252460988ba 0x11ee22b847a894b) (w 0x9f213cc22104f1 0x88413d427d8442 0x1b9635d86e484f7 0x1ba2373c6bb0dcd))) (q (q (w 0x87c12646e98d76 0x92e10f824a849b 0x37a127c21f049d 0xef467940df87da) (w 0x2d6e10f8b5a87db 0x982367c6b30d9d 0x86413142618432 0x119e227846684c7)) (q (w 0x123a246c4510919 0x85c11b448f88a2 0x1bc635a86f0846f 0x8e2232c44f08c9) (w 0x1d6c5904239842e 0x2cb60a58b2c9643 0x30ea5f9c3bf17e5 0x19846624207840e)))) (q (q (q (w 0x2aa63b48aa89877 0x2fba588c75b1621 0x1d845e34bef874e 0x302e0968c0a978f) (w 0x210a155c2ab1791 0xac464248438ec2 0x2b162758ac49793 0x33925c9c3a71725)) (q (w 0x1cd439f4c85876a 0x1f763ee80028e7f 0xa3eac7d50005 0x1fb402440038fb6) (w 0x3463f880d08093 0xa8a3edc8270545 0x20b415147ed9052 0xb0e41982c28547))) (q (q (w 0xf7a3f8c84f07bd 0x21ec26e43df90a2 0x20a643e84dc904f 0x13da26ec88309b9) (w 0x22442d644f7910a 0x20b646387468b5b 0x1d1a419c8cb0e8d 0x239440247479192)) (q (w 0x34647280d0900b 0xb0a3f8c8e50fe1 0x237c1ef42c391be 0x13de46f84f687bf) (w 0x20b22d6c8df0b59 0x230c024482d91be 0x1fee44d87fa8093 0x1f6a403c89b100d)))))))) (q (q (q (q (q (q (q (w 0x236c41347db91b6 0x1f5646e87d4904f 0x20a23f6c8dd0fd9 0x2334406482991ba) (w 0x20564668814901b 0xa427c8cd10cd 0x22ec15140039176 0x1fbe44a87ee8547)) (q (w 0x21a23ffc8950ffd 0x22543ee4851912a 0x204642a88108fbb 0x5a40cc8551031) (w 0x116c00b44e589ca 0x115e22b801688b7 0x5a42ac991002d 0x113400b48679482))) (q (q (w 0x116622c8016889b 0x5a22ec45d002d 0x13ac00b44e189c2 0x21a64e2801689d7) (w 0x5a43dca37002d 0x284c00b487d9456 0x221652680169107 0x5a448ca45002d)) (q (w 0x27ec00b4895945e 0x22ee51d80169137 0x5a461c925002d 0x278400b48c79466) (w 0x232e47f80169193 0x13b200bc94b002d 0x26542764015802a 0x2e00584ec919b)))) (q (q (q (w 0x2332008c01109d9 0x89430444ed935e 0x37e11180de8c13 0x219a42ac21510a9) (w 0x264c2264867935a 0x1176112845c889b 0x21ea434c98110d1 0x266443e487b934a)) (q (w 0x220e4c6888290fb 0x2242442c9bb1109 0x267444a48919366 0x226e4c4889a912b) (w 0x230a45dc9a91175 0x268446348c39232 0x23264c288c8918f 0x5a465c8f31195))) (q (q (w 0x138c5624017927e 0x236e3b08b92919b 0x116a46ec22f18b9 0x1be446fc0110016) (w 0x220a472c5631586 0x112a479c13d0266 0x23fe2148ad71666 0xd2a492c22f0c35)) (q (w 0x237a4a5c22f16aa 0x1aec36b88e50bb2 0x15bc56a85630ac2 0x239603d8cdc91bf) (w 0x26462b1847108b5 0x256a4cac56f0aea 0x2e824d7c3fd07fe 0x13524e2c3350666))))) (q (q (q (q (w 0x27862a6869908de 0xd8c56880290499 0x2d7444f894a93f7 0x545af494b8ec2) (w 0x284e54d800b0022 0x1352515c89f0c25 0x28be34c854d08e6 0x28ce09e813308ad)) (q (w 0x28de09e813316bd 0x28ee214812d06e9 0x1072520c84d06e9 0xd8c313833d0daa) (w 0x1a6c121875106ce 0x1b4c2a38720948b 0x173c2ec8010949b 0x2cce169879e958b))) (q (q (w 0x13fc3a58b938dca 0x317656a856f0aea 0x1e34568841d06c1 0x2d441a64cc58e9a) (w 0x33965b5838896a3 0x33ce2a686a709a5 0x33fe4f1848313d5 0x340634786f30e45)) (q (w 0x2e743d882f50881 0xeac4fa4d038f0a 0x1f5a682c7710f76 0x16142c1855b090a) (w 0x25c29784f69a0f 0x25e36585bd08c2 0x282c27bc3311475 0x342612083628a5f)))) (q (q (q (w 0x19f45294d0b8676 0x2e4c3cd4d0d8ce2 0x1d5c3ac8a889727 0x344629d85f89a1f) (w 0x158c22b4d138bb2 0x345e2ba8af91a2b 0x34664b6842913f9 0x346e3ac875b13d1)) (q (w 0x34762b684ff1725 0x27a268fcad90f0a 0x297a690c9e30cee 0x1842691ca890cee) (w 0x32a40e14d2588be 0x2b60e180ad0382 0x23fe1fe839311fd 0x32a61988c4d15ad))) (q (q (w 0x21a2693c4290726 0x194a694c13d0266 0xe2a695c6f304da 0x4542c84d2d99be) (w 0x34c6019835e9a5f 0x11925e4cbc9067a 0x96c5d04d3390ca 0x1e143d84d3584aa)) (q (w 0xcf45e483609a6f 0x34e608c87d69793 0x64a69dc2590dc5 0xdbc1444193867a) (w 0x16fc3d64d3d82d2 0x85c1424d3f8dd6 0x1ff469e4d418432 0xce41ba4d3d904a)))))) (q (q (q (q (q (w 0x2a1a6a2c1191a87 0x34da6a3c67f0cea 0x177c5094d498bd2 0x35363a283749a97) (w 0x1fca6a7c7890f3d 0x140405240038006 0x23ec0fe89468fe7 0x354e087856e9aa3)) (q (w 0x46608c80e702c9 0x18146aac2590c7d 0x3fc088844c9aaf 0x356e2488ab49ab3) (w 0x1f726aec1110add 0x8ac3094d5f81ce 0x358e3e48a249ac3 0x544414d658f86))) (q (q (w 0xdda6b3c00b0022 0x184c4d14d6984ae 0x35b610b821d1ad7 0x5a2091c1231a71) (w 0x5344b34d3980e6 0x2cae0a58b2a9adf 0x18426b8c8090381 0x115451a8a4b0d8a)) (q (w 0xa8c4294d73889e 0x15ba151c3d90862 0xc423d443181ca 0x43c0dd85730a02) (w 0x2d3e0a58b4e90a7 0x35d60a2814b16bd 0x34da6bbc6d91651 0x22cc3674d79887a)))) (q (q (q (w 0x20d2459c6b3104e 0x1b3a18ac3150fb6 0x1f7c43548358576 0x113c0118d7b88ca) (w 0xbe621c82f89afb 0x2e2a6bfc6f31739 0x1adc3094d81829a 0x36163a1863e9b07)) (q (w 0x3d26c3c2dd06e5 0x17a44b340038006 0x116022863e81eb 0xb7e16f82db0dc5) (w 0x1dc430988a311a9 0x36263ac87630c0a 0x2362022c0430089 0x1dc40b48d8b8ffa))) (q (q (w 0x363e3798c0c9b1b 0x18426c8c6f30e51 0x1cc1434d938c0a 0x20d441888b49b2b) (w 0x10f44be48358d66 0x2fd63b18bf49b2f 0x360a6ccc073097d 0x157c6a946b38d66)) (q (w 0x366e29584be9b07 0xe3a6cec03708ad 0x841434d9f84e6 0x54008887a9b43) (w 0x19c1454da38016 0x4444424da58462 0x36a63e982889b4f 0x20841454dab8ff2))))) (q (q (q (q (w 0x235a6d7c16b1b5b 0x1bcc32b4db190ee 0x367610f8d9c9b67 0x36d63dc8af7144d) (w 0x2cd46b3ca211acd 0x1bec5ce85e50bbe 0x36d43dc8a27174a 0x1f1c511898d1442)) (q (w 0x1ee45134db59aca 0x47c1bb4db78f8e 0x36ee37c8b9c9b73 0x22b446a4dbd8bca) (w 0x10446bb48d58ee2 0x37065e482b29b7f 0x285a6e1c01508b1 0x15ca6dacdb50f8e))) (q (q (w 0x1bec5d24d259a4a 0xbf4181882e9b8b 0x2c00888949b8f 0x3126e4ca69002a) (w 0x53c2c84dcb817a 0x1f045124dcd8932 0x1ec26e8cdb51b9f 0x374e3c28dbf16d6)) (q (w 0x2dac6068dc515ed 0x371654d89b71b7e 0x2e946e04dd5954a 0x284c36b879a9b83) (w 0x1bec5ce85df0bca 0x26dc3c28dbf1b82 0x37541e98aa51536 0x29b413f815b1ba2)))) (q (q (q (w 0x35966b28db51542 0xa226dac76b1a75 0x21d42604dc1987a 0x1d2c2b64dd18ff2) (w 0x375e23184bc9bab 0x18fa6ecc259050d 0x18143318d3b0a22 0x2e82288c2590ed6)) (q (w 0xdc419b8339085e 0x184a6edc11f1b72 0x1ccc11582850576 0x209444f8db91bb6) (w 0x376e45888ab109a 0x10bc378822b17ad 0xdc469d8287066e 0x2afc5bb87d31b72))) (q (q (w 0x1dac08f87f50ff2 0x125c269442f84b2 0x150c5094bd78d1a 0x6243ea4d3b8a72) (w 0x377e1df87769bbb 0x1e726f0c0ff0add 0xacc5d28de38f12 0x314190831b0e3e)) (q (w 0x30643b980b70a7e 0x15c401887c114be 0x37840a8887d0222 0x157c2c7858d00ae) (w 0x33ea52cca591332 0x36fc69b8b9d05ea 0x35940ad8a589833 0x37960398c7f00ba))))))) (q (q (q (q (q (q (w 0x1fec43681190fa9 0x18fc288884b091a 0x1dac12c8ddb06e2 0x196c3458a550c0a) (w 0x157c6a9877317b2 0x265c031806704fe 0x47c0398a2914ae 0x27f413f8c2f1a32)) (q (w 0x377c6f285e900e6 0x1cc50a8a531aca 0x21b46ee81c08233 0x1444425848d100e) (w 0x9646ed83710c7e 0x1a2c52a86050ed6 0x354c3b98bd90cb6 0x19c13f8c2f1a32))) (q (q (w 0x28a452b899700c6 0x17a403989fd0abe 0x5746ef8a590b7e 0x31fc5298a150232) (w 0x35940ad805d00e6 0x5766ef89fc8233 0x932246c8a502d5 0x21b61df8bdb17e6)) (q (w 0xacc5d286d90f39 0x163402b815097b3 0x2fce2af8de10b1e 0x30be6b28ddf02b6) (w 0x21d42b8845f0979 0x5a422c87f90222 0x163408a814b08fa 0x376e2af8de10b1e)))) (q (q (q (w 0x280c4c4867b185e 0x359408c815d1bbe 0x1ea63d4875482bb 0x1e14617c7c1141d) (w 0xd562b883550eaa 0x283a6eec00b08f5 0x15bc1ac87c11652 0x18241aa8ddd09fe)) (q (w 0x17943bb87730d16 0x27dc2af8a090bbe 0x5766b2815d1bbe 0x96452a89a91bb5) (w 0x1be43d9842106e2 0x1dcc32d868b094e 0xda45f9814b0b1a 0x5a43fa8abf02b6))) (q (q (w 0xd562af858f022a 0x1eb46edc7490ca5 0x19426f2c68b0de6 0x19346f3c7ad0e92) (w 0x37963458de50de6 0xdc26f4c84d1161 0x35926f5c1691582 0xd560ae811906aa)) (q (w 0x112a3ecc7d91035 0x37b61448b95972a 0x15b26f7c11f1bd5 0x37ce22f8df18abe) (w 0x34626fac65b0ee5 0x11f46974df78bd2 0x21e43fd8b3902d2 0x157c1448d3d1046))))) (q (q (q (q (w 0xda42238df70cf6 0x34f62f4896c9a5f 0x5ac6fcc0e516a5 0x34f459c88790ffa) (w 0x47c2af859108fa 0x37cc6978deb022a 0x37ce2f489729a5f 0x47c6f94dfb8852)) (q (w 0x34be6978dfb1bd6 0x29546f9c68b0ee5 0x37f63e08a5e9bf7 0x18243c28b8d0add) (w 0x1dcc3458a8d1526 0x9643e0855f0eee 0x10ba5c6cd651a5e 0x1fd450e8b770a22))) (q (q (w 0x47c3b981690d16 0x287c4c5870701ea 0x2e3450d8a150cf6 0xd540ae81191aca) (w 0x5762148dee81eb 0x18fa1aac5e912d1 0x18143b582591b82 0xc2c6fd842f8cc6)) (q (w 0x15c40158a591202 0x52c23e887d0222 0x294c2c7858d17e6 0x377c4fe855f1bc2) (w 0x212c3fd816294b3 0x15bc1b880e5171b 0x34f46fd811f04b2 0x29644fe855f1bee)))) (q (q (q (w 0x3d42d18a151bbe 0x3d66b2815b0232 0x5a208cc68117c5 0x296614488219042) (w 0x27da5f1c7c914b5 0x2f8c50a4bf39bbe 0x1f246ef8a0a97c7 0xd643cf4d2f97e6)) (q (w 0x2a8c69ec7850ade 0x35942af87c10eee 0x289a07ac0f51446 0x157c3de87771a7a) (w 0x3d66b280f50f92 0x1eb269ec51f0f69 0x87c1af4def8d82 0x1af46f74df78446))) (q (q (w 0x37fe38087b29bdf 0x5a700cd831805 0x3d2701c10f0222 0x12646e140f59c02) (w 0x1dac6aa4dc38922 0xd9467e81b49c03 0x5400888909c0b 0x157c5734e07952e)) (q (w 0x382e03b84d29c13 0x13b2701c0ff1c05 0x117422c8223178a 0x194417882789c1b) (w 0x1afc3044e0f8caa 0x32561858c948d7f 0xd82708c0ff0ae1 0x2c9c5c94d319a62)))))) (q (q (q (q (q (w 0x384e3b986a30f0a 0x38563e487c11545 0x289c70bc7bd1445 0x157c7098e199c2a) (w 0x1c12709c7730d46 0x34dc5ce8e1b85ea 0x387e08a83709c3b 0x3d607a8e131ac9)) (q (w 0x282a64fc3f3193d 0x164a709c9f70f92 0x116a710c499029e 0x1be45e74e238ace) (w 0x389e04e81ba9c4b 0x29ba714c6fb0f5d 0x1f245354e2b8f82 0x38be3b98d649c5b))) (q (q (w 0x38c618d80b5018d 0x38ce37d843f0f5d 0x38d607a8e2b142d 0x21b61df8cd510d9) (w 0x10dc59487150f5d 0x25bc7198bd9174a 0x21b44ff825902ba 0x299471a87851b7e)) (q (w 0x2674534827f0d16 0x38bc03985a303f2 0x359407a8a17149e 0x2f6607a8a171c5a) (w 0x38d60878be506c1 0x21b43ce82d117f5 0x21b61df878519aa 0xd9271bc6a31c59)))) (q (q (q (w 0x38ba71cccfd0ea6 0x359450b8bd91c6e 0x47c4b740f581ea 0x1184365861097b3) (w 0x10a41ba4d658eba 0x13fc23d4e2f823e 0x38ee11382969c6f 0x70a71ec6f10c75)) (q (w 0xdca71fc11f0852 0x39063b5842704ba 0x1f74091825f06ed 0x18ea721c82f1056) (w 0x1bc2286c50d0a12 0x12dc5144e45916e 0x1632723c451089e 0x1a3c6954e498bbe))) (q (q (w 0x47c21483709a57 0x390e3b58e429c97 0x1936328864d0ca5 0x1924726c51f094d) (w 0x394606d81a29c9f 0x31c06480250149 0x394e0838184804b 0x39562ed85370c01)) (q (w 0x1eba72bc7050f5d 0x14742544e5985e2 0x39763bb89d69cb7 0x5fa72fc981191d) (w 0xe4472f4e6186a6 0x398e368879a9cbf 0x1ddc4eb83ab1381 0x397e1c88e5f137a))))) (q (q (q (q (w 0x312c66b8d291559 0xdc2ba4e658676 0x2b441b18e65049a 0x2a9c4de83530676) (w 0x8244e083910756 0x399e1c88e5d1cbe 0x26f41a989fb0309 0x3982734c9bd0676)) (q (w 0xcec0808cd71a52 0xd4c7324d29937a 0x2a9c4de8e691a52 0x399c72f83910756) (w 0xac3a98cc286a7 0xd4c72e4aa79932 0x393c3d643538722 0x31660268c589933))) (q (q (w 0x18fa1a9c3531381 0x16042c1874106d6 0x6021b5cab716ee 0x2752694c38b009a) (w 0x6aa72ec9cd0ce2 0x193c13d44f589ea 0x61272fc05905e2 0x1ec22d4e6180fe)) (q (w 0x163c28e84a69ccb 0x2702733c5670b22 0xd4c734c9cb0f8e 0xd4e1c8877713ae) (w 0x39ae0bf804b0309 0x39b61b18ad10499 0x189a646cc8d1551 0x2752737c6d5048e)))) (q (q (q (w 0x181c3134e718cfa 0x39d63e089d89ce7 0x39de34386070c49 0x39e605a82e50181) (w 0x22a619d88a917fd 0x39ee3c28cd50f3d 0x9ea73ecc6113ad 0x181c3264e7f80aa)) (q (w 0xafc4594e818d0e 0x46c09287de9167 0x3a0e43f84dd1a0e 0x3a162c18b0d0c75) (w 0x18fa743c74d0f35 0x117c2b64e89961a 0x3a36237856c9d17 0x319655b8b7718c9))) (q (q (w 0x9ea747c2eb0f65 0x21c425f4e9185ca 0x3a562a6872a9d27 0x246c4e083b71cf9) (w 0x42c66b435386a6 0x3a5e0a78c7c9cfb 0x3a66302865d0c25 0x7260e481cb036d)) (q (w 0xdca74dc5370bf1 0x161a74ec2190436 0x1bc47e4e9f824e 0x114429485530972) (w 0x2afc4674ea1889e 0x3a9630387549d47 0x15ba753c4710ad9 0x393a754c56d006a))))))))) (q (q (q (q (q (q (q (q (w 0xcfc6ce4eab8d46 0x25a2756c36706c2 0x3bc51d8949032a 0x3abe1ce876d0662) (w 0x592758c0ef02c9 0x270a759c39d03f2 0xe441e4816900e6 0x3ade06a844c9d6b)) (q (w 0x3ae62d98ea90ade 0x1a9451c8d551385 0x12dc2988a430d16 0x115422784510cb6) (w 0x17f275dc8ad10ea 0x1bec3d94ebd82ee 0x3ade0838eb69d7f 0x3b0608684710ae9))) (q (q (w 0x1d6c1a683fd1291 0x11344ef810d0662 0xe7c07280d51ab2 0x1d6433b86109d87) (w 0x113c36186d1146a 0x15344664ec588aa 0x3b262d88ec78bf2 0x3b2676487c51485)) (q (w 0x28a2765c5530bfd 0x1eec5234ecd8a9a 0x114c2288ae29d9f 0x3b4637987ac95c7) (w 0x223a769c7c71421 0x1f1c5184d719ae2 0x157c56d4ed59422 0x824101819c9daf)))) (q (q (q (w 0x11446b8858a9db3 0x3b3c5254d7188a6 0x292c46f8a429d9f 0x264c75b87bb0f8a) (w 0x1eca75bca111daa 0x3b7637c8edb8bb2 0x3b7e00a800b0899 0x1b445944ee18a76)) (q (w 0x114434184bc9dc7 0xb441254ee5889e 0x3ba637f86589dcf 0x355622a84511aa9) (w 0x15c2770c5471dc1 0x17743d94eeb88de 0x1be42f587b29ddb 0x3bc655b8e9e9ddf))) (q (q (w 0x2842762cec51451 0x3a847664ef38f76 0x3b367798a4a9d43 0x223a77ac3e515ed) (w 0x181c5cc4a419482 0x3542b74ef78486 0x157c75340e181c2 0x169c2d08a29145a)) (q (w 0x2b547628a429df3 0x227c76187c5132a 0x3a7c44788890fd2 0x1144754855f145a) (w 0x3be43b384531326 0x27e475b8923089a 0x3ade0708ecd1422 0x1e140d083e50f3d))))) (q (q (q (q (w 0x32043e48a309d87 0x68c21f8e331486 0x3b0c3cf83e51766 0x3b0e51f89930f0a) (w 0x2ed2762c3cd1629 0x229a5dac455089e 0x1e147194c5598aa 0x1e1421f8c809df3)) (q (w 0x284475c8ec29df7 0x3bf63f488a69d87 0x14742c84eff869e 0xf2c1b04f018b1e) (w 0x3c1635187729e07 0x3c1e46288390699 0xcc408f839706e9 0x3860708ec29e13))) (q (q (w 0x3b0e52587c11421 0x292a785cebb0e8d 0x284451880e10f82 0x1dac3378d549e1b) (w 0x3c460fc8a109e1f 0x2c1e51f8993160d 0x319a789cd731485 0x270c51a8a43079a)) (q (w 0x3c5678786610cce 0x3b8278bc6eb0c75 0xfac6744ee1947e 0x2e04104819f0552) (w 0x3c664c98ee10c02 0x3c6e1f783eb0f61 0x3c6678c87bf1485 0x4b456b876d172d)))) (q (q (q (w 0x17544b48a2d0852 0x16fc22984510bba 0xf2c4ef8f19172f 0x1d746b94f198722) (w 0x3c643bb4f1d946a 0x3845258eb913f2 0x284475b8a471e1a 0x3c6634387729d73)) (q (w 0x162a78fc4971459 0x3c862298451024e 0x3adc791c773148d 0x1bcc3438f129e4b) (w 0x1ebc375863b1472 0x22b41ba877d0842 0x222c426889f105a 0x114c228888f1112))) (q (q (w 0x3552789c65b08aa 0x270c793cd7316f2 0x1a443548a431472 0x167c51486a30d3a) (w 0x1db40938f131d3e 0x3c4e32d845308a2 0x231431d877d1959 0x1154229845116ee)) (q (w 0x1a7c1e78776995b 0x1dac656889d1ae6 0x3c4c51685d50cb6 0xcc4525875f072e) (w 0x3ca64fc892313be 0x2e2406d8ea90899 0x3ca451c4f2b8abe 0x1a5c3438f2d9486)))))) (q (q (q (q (q (w 0x2ed41178efe9e5f 0x1a4c3528f2c9dff 0x3cbc51a8eff1386 0x196c7898a2d1bf2) (w 0xcc43af83971e4a 0x38452589f913be 0x291c7868eb91246 0x1a8c5144eff9d6e)) (q (w 0x35cc74f8a430b3e 0x22ac457889f1772 0x1d74305845308a2 0x3c4e3b6865b1496) (w 0x35cc2cf8ef11139 0x1a2c3488a431452 0x1d74305845308a2 0x3bc63b6865b1496))) (q (q (w 0x270c792c3c90eed 0x3c4c7788a391aaa 0x196c7958a2d0eda 0x1cc6e04ef18ee6) (w 0xc343b58d5504b2 0x270c5218a391452 0x1a5c343869d1422 0x1dcc1c883c90cb6)) (q (w 0x3bfc7788a350eee 0x3847868eb91246 0x3864fc8eb7148e 0xc346aa82591b81) (w 0x1a5c3438a431472 0x8143004dc18cb6 0x392c2a989691d6f 0x22c4185884d11fa)))) (q (q (q (w 0x355412c842f0d5a 0x9fc32d84510c5e 0x163275cca350742 0x28e42518ef18abe) (w 0x12ac0398dc11d72 0x68a77fc5d50742 0x1264596858d0aca 0x3bfc5084b2d801a)) (q (w 0x175478d8b2d1452 0x163a596c0e113f2 0x68a77fc58d00ae 0x1a445a786091886) (w 0x3bfc2d8800d0d3a 0x1a1c78e8a42969f 0x2ddc6aa8a390d16 0x12f44398871113e))) (q (q (w 0x2d3c51485a300e6 0x11445968a310abe 0x3844fc844f147e 0x68a596ca4b0cb6) (w 0x3bfc62185b10bd2 0x1824786c00d0abe 0x2cb44e1869f0d26 0xd52596c0e1147e)) (q (w 0x15bc081819d037a 0x248c2af8eff0b62 0xd56070800d165a 0x68423a86091885) (w 0x445a981030ada 0x4fc2c884a3093e 0x157c77f85b1001a 0x168c3be8f0a893f))))) (q (q (q (q (w 0x28c419887610eaa 0x354c2eb89df01be 0x182462181a10346 0x27e422a8453146a) (w 0x28a477f85b1001a 0x127c491855f169e 0x284206fca3f01c2 0x270c1d080731b82)) (q (w 0x28a44fc80df0d3e 0x127c491855f169e 0x1b9206fca3f01c2 0x1e842b6849f89fe) (w 0x68c15483e507de 0x1a2c34385910396 0x3bfc2d880df0946 0xd54070800d0abe))) (q (q (w 0x72e3338a4281bf 0x212a1aac55f1dfd 0x38bc21481c1100e 0x1dca304c39d023e) (w 0x146400840df81be 0x14642b28010965b 0x134c5ac85910b26 0x189a5a7c04d00aa)) (q (w 0xfac3d74b598da2 0x3bfc0a585b10346 0x1d243a786450b22 0x1dcc78684a3001a) (w 0x27e406f876b1472 0x7fc2fe40df81c2 0x3c6c00681a10c8b 0x1ec40e285fc9b83)))) (q (q (q (w 0x11026e0cdc10b6a 0x16d43d687b10e02 0x3478d8dc10346 0x10a45084dc181c2) (w 0x4b43b681d71ae2 0x10a40f381c09ae3 0x180c2a488fd1422 0x162c44788091ae2)) (q (w 0x17745628969025a 0x114c51f84510b7e 0x27e46e0876d030e 0x370606f8a2d01c2) (w 0x290c785c7c91421 0x3c366e08a311bca 0x28a42cb8ebb1941 0x1db422984510d22))) (q (q (w 0x28c478685bf0ee6 0x37c51689f91b82 0x12f455c8e9e9943 0x248c34080730b3e) (w 0x11441e483cb1386 0x2ae63b6844f08a6 0x35ca6e0cf111d69 0x16fc2fc4d739146)) (q (w 0x1dca788c5291e1b 0x3c4e56a85750c42 0x3cae36886d708f5 0x16c428c85470021) (w 0x5a2796c5fd0c06 0x23f41ce8f2f80de 0x3cc60eb82051422 0x14a40e5c1cb096d))))))) (q (q (q (q (q (q (w 0x21d479886031e5a 0x3a7c447888b0ffa 0x28fc22881270b3e 0x3cc63b6844f08a6) (w 0x248c581c2031605 0xfac72b4f319e62 0x14640d182af07de 0x17f43018f2d0b62)) (q (w 0x33a42aa41a3801a 0x66c2fc82a907d6 0x83427384e30b62 0xfbe4c98ed90412) (w 0x25a40c385bf1ae1 0x14a475081ca830f 0x222c43a81870bf2 0xfbc491859f1d3e))) (q (q (w 0x11442558f310346 0x342278453147e 0x28b451c8a310eda 0x1eb470d87b08397) (w 0x153400885b507df 0x61c2fc85410a6e 0x28a45188a3f0346 0xfba0c3ca2d0396)) (q (w 0x1dcc0e286a31caa 0x68e2ee87851a6e 0x290c4e1875d1e4d 0x1a7435186a9146a) (w 0x68c3b98a4b0cb6 0x28c40e58a29030e 0x37c516876d01c2 0x61e6508a3913f2)))) (q (q (q (w 0x114c228859b1d3d 0x2fbc4ef41a38eda 0x9641e581c59422 0x60408481c48397) (w 0x248c03d81370396 0x22bc4128bb90346 0x270c12c8d551162 0x1a8c3548a351486)) (q (w 0x3843b9865b0d3a 0x27e406f8a2d0eda 0x1ee0c38ca11472 0x1dec1c88c0b1421) (w 0x213412c8d550cb6 0x162c44588ad111e 0x4b422884530b8a 0x13dc4ef41c58eda))) (q (q (w 0x2c541e483911422 0x223c42681c51386 0x25a409685c50b16 0x1db4229845100f6) (w 0x28e44fc80df145a 0x2c1a03dc1871942 0x30c0648f1b0592 0x23f452180b10402)) (q (w 0x1742df89691246 0x68c29485330a62 0x12dc25e8aa915c6 0x3c3c45788771772) (w 0x113c22984510cde 0x1dda0e2c5970eda 0x68c49181cb879a 0x290c19187288347))))) (q (q (q (q (w 0x14cc29886eb11fa 0x114425b863b0a52 0x5a2100c455089e 0x284449181f9024e) (w 0x94414d8391079a 0x1d439486eb0c86 0x12d429988fd0646 0x1ff422a84510a52)) (q (w 0x8043338a43111e 0x222c43a88ad1d76 0xb263b685970346 0x12d639586d11d85) (w 0x23f40378f151245 0x13de3338a430646 0x3abc4ef8dc11685 0x14fc0088a111d66))) (q (q (w 0x49c03788fd0a96 0x13dc25a8f151246 0x290c16484b900ba 0x8043308667146a) (w 0x1ff443a88ad1d76 0x68c447888b109a 0x28a42cb81c51386 0x113c51f845100f6)) (q (w 0x37c516876d01c2 0x61c6508a3913f2 0x1d7c1c9834c80f7 0xff41a640df8662) (w 0x68e2af8b26830f 0x7163c485b50341 0x157c100c1030add 0x12d629c84d48593)))) (q (q (q (w 0x1dc225cc5b30add 0x1be43d944f78d06 0x2aa67698a468a63 0x3b240d04b0780f6) (w 0x340e2879f07ca 0x28c403d8a4701c2 0x2cb20e2ca11160e 0x1e6c30185fd09fe)) (q (w 0x12e42b785750e96 0x38451f82090206 0x12e65838a31038a 0x2d5c4ef8b970bf1) (w 0x1f1452187851d42 0x3a7c4458875074a 0x16843b3845108a6 0x2cb63a5879e962b))) (q (q (w 0x12e44918b151421 0x27e403d8a47038a 0x6720e2cb071462 0x34da0cec5b10bae) (w 0x340ce81a107d6 0x6742d98b88833b 0x3477a819b0296 0x12e63a58efe833b)) (q (w 0x12e42fe81af0f3d 0x28c40e28a2d033a 0x28c42ea80e1160e 0x3860e28a2d160e) (w 0x290a0cec5d71655 0x14a47508e470cfa 0x38476741c59452 0xcc41a6407b80f6)))))) (q (q (q (q (q (w 0x1dc46d88ee481c3 0x157c5c445b18d06 0x1ee03d8a108b67 0x189c36881091489) (w 0x2c1e10483c70486 0x2b8c34180711921 0x11bc5168a290b3a 0x42457c85750abe)) (q (w 0x25a447e8b071386 0x113c2288203041a 0x2b52583c9f90ece 0x1ff4368816b01ca) (w 0x12f43ab88791496 0x169c34180730b62 0x116a2d8c44f08a2 0xa42668563009e))) (q (q (w 0x27842378e8d1732 0x264c2d88a290a9a 0x16c61d281d70ece 0x90c31386d11d99) (w 0x2c1c49185b11386 0x157c74645b193f2 0x16845148a2d160f 0x17542fe4b158b4e)) (q (w 0x2d0e0088ee09657 0x2adc74f8b2b1459 0x180c2a681c510e2 0x1d9c2298451162a) (w 0x2d0c2d78af8838b 0x180c2fe85470a76 0x7160e28923147e 0x28b42d7c55f15f1)))) (q (q (q (w 0x11bc2ba4b158b3a 0x7125abc1091657 0x2be20e2c9f90b62 0x1e6c76645b18e9e) (w 0x1d243a7856d0c3e 0x83430141c5838a 0x1c4294892311fa 0x28a47728e4700e6)) (q (w 0x169c58a89228c3f 0x3c3c45788770c3e 0x1a6c51c8a291386 0x71432d86850d32) (w 0x2b6452541c593f2 0x18443618a110f76 0x270c6aa88ab113e 0x113c34686a71472))) (q (q (w 0x32863ac876708aa 0x28442ea8c0b1459 0x180c2fc820312d2 0x355412c88b1109a) (w 0x194a6b8c3a30ece 0xc9417282e7198e 0x8343798bcb0e52 0x35c451c8603198f)) (q (w 0x158c22d4d719386 0x23944c88af89b63 0x264658a8a291326 0x11c40c080571a2d) (w 0x23426a84d30212 0x264c6508d71078e 0x15340e28a3513f2 0x1352650cb151452))))) (q (q (q (q (w 0x28e44e1808d1322 0x328432d865f0cf2 0x28d458a8a290a9a 0x17542fc4991838a) (w 0x28b4650c54d162b 0x248c2d385a11452 0x23546aa49919322 0x25a268bc7670746)) (q (w 0x3a7c57189230406 0xa62571c45308a2 0x185c3b882270722 0x222455b889f119e) (w 0x126402c8a2d15c6 0x345c4e186a719e6 0x113c66e8a390cbe 0x37063ac876708aa))) (q (q (w 0x391e254851d0bf1 0x1eec5258ba515ed 0x28fc4c983191422 0x193c71d86189caf) (w 0x113c74a87290d86 0x391c353854d08aa 0x15dc6e08cf31cae 0x180c5718889113e)) (q (w 0x18663ac87670a9a 0x38ee1d186790ee1 0x2adc46786191386 0x180c3ac876715c6) (w 0x546ce46198a9a 0x3a542e6829d09fe 0x1dc472b85f90722 0x12443538767147e)))) (q (q (q (w 0x28e468b89c319e6 0xaca571c54d17ae 0xc7c18c87db07ae 0xb8411b87251016) (w 0x18fc36182bf0dd6 0x2ddc30b86110c76 0x2b8c46888cf113e 0x197c68b89c30d4e)) (q (w 0x18645168bd71472 0x28fc4c984511b82 0x113c0008a3d131e 0x1d641a3876708aa) (w 0x15ba30cc54d0c06 0x11346ac880b8ac6 0x1864015807d131f 0x27e40e28a351322))) (q (q (w 0x2f5e2af8b2495c7 0x5a474f8115145a 0x233c49187fd156e 0x1dc46b88a3911b2) (w 0x270c1d186791a2e 0x186402e84cb15c6 0x1d643b3845308a2 0x180c0eb81c5146a)) (q (w 0x18664fc89910a9a 0x13344918e9f1e3d 0x233c3468cc7156e 0x19e468b87711472) (w 0x114c22889c30746 0x2b8e2a687590ece 0x135403e8087131d 0x180c30c8ae30d4e)))))))) (q (q (q (q (q (q (q (w 0x71451a89f90a9a 0xe7c50846199322 0x1b3a4c7c7670ee2 0x135c40888b51de6) (w 0x135c30f823689af 0x21dc30b8611057e 0x263c46888d7113e 0x264430c8a290cee)) (q (w 0x40e28a350eb2 0xd1c4fc8455089e 0x4476f40018e0e 0x8de3688de2838b) (w 0xafe29d8a3f1685 0x71226bc7671c75 0xb9c39341c5947e 0x187e2b18eea8c33))) (q (q (w 0x1b3e52187c51421 0x174c0e240018002 0x173c2fe48118b9a 0x173c3c585b6916b) (w 0x1ec4c8c561131f 0x17e45cb8a1095c7 0x2b8c68981c50a8e 0x27e400089df0732)) (q (w 0x146428d87b28003 0x600086ce9687 0x1e6a367c5d51459 0x345e2b68cc78e96) (w 0x2dfa6acc4f909f6 0x35c66ac81c50ac2 0x2e5a6cec3cb0eed 0x36744ef8a110726)))) (q (q (q (w 0x49c5204dc18bf2 0xe5c5cb4a419e42 0x28445cbc9f91246 0x291c6e085f91bc7) (w 0x290271dc9f90002 0x28b44b4876d0852 0x16fc50885d50bba 0x1dda520cdc11246)) (q (w 0x15d42348a291d6a 0x28e2723c16501ca 0x1dcc584865b1aaa 0x167c5148b2f1386) (w 0x22b430181d71c8e 0x49c447888b0ffa 0x1b3c6e089231e42 0x31842df8a410e76))) (q (q (w 0x28a47878a388d9f 0x17e2520c6a30d16 0x27e471d89df0d9e 0x3552367c001148e) (w 0x20442fc4b2f8ed6 0x1a445148ab9145a 0x2ddc32d8b2f1472 0x180c10483ce9b83)) (q (w 0x25241fe8a109c77 0x229c3f4834b1c76 0xcc45e38761045e 0x28a451a8dc113be) (w 0x2cbc51c86910d0e 0x27e422a844f04fe 0x2ddc3678001148e 0x32b24a4c3910cb6))))) (q (q (q (q (w 0xcc43b08b970ed6 0x277c5088a39146a 0xf341e486930d3e 0x27e43bb89491386) (w 0x1dcc32d8001148e 0x3c8a4a4c001148e 0x177475b4b2f8002 0x392c47e8969172f)) (q (w 0x22c4144884d00da 0x284412c8d55061a 0xf2c1e489231386 0x25a26e0c3910ed6) (w 0x28441e78c411702 0x22c442689df13f2 0x1dac13f82591aaa 0x2cbc32d87771b82))) (q (q (w 0x452389491036 0x1e145c94d5593f2 0xf3434f8f291c77 0x1ddc6e08d551386) (w 0x206c38386cf13f2 0x291c4a48b2f0cb6 0x5442c74d558002 0xd542af8de1040a)) (q (w 0x180425d853511fa 0x28b4491881100e6 0x277c3bb8ab90796 0x28a451a89c3178e) (w 0x28e434886870d26 0x2274597865b1aaa 0x113c228894910e2 0x452389f908aa)))) (q (q (q (w 0x17640e248118d9e 0x1cc51449498b9e 0x1dac35186971d72 0x270c4918a110ee6) (w 0x2f1a55cc3c90796 0x28d44e18f0f16f2 0x1a8c34b86a51452 0x252455c89df165e)) (q (w 0x37cc51c8455089e 0x291c36788111486 0x291c3bb89f90002 0x3e422646cf8002) (w 0x94432c8a389023 0x20945bb82891e1e 0x1c425d887910e2 0x28a447e8681061e))) (q (q (w 0x14f428d85171486 0x2b8c0e282bf0a6e 0x14a44fc844f08a2 0x3c724a4c3b90d9e) (w 0x3c3c1288a3918de 0x209444f8b770512 0x12ec43c887310e2 0x23f4340830f00e2)) (q (w 0x14f428b8a431452 0x11440e282bf0a6e 0x1e441dc8529089e 0x1d243a785b69573) (w 0x1b3c55c807b1292 0x25264fc8001148e 0x31bc32c87491725 0xa2478782511472)))))) (q (q (q (q (q (w 0x21e4438882516ee 0x23f418780710976 0x146c28b8a431452 0x71415f85370a7a) (w 0xee4294844f08a2 0xafc2738d70857f 0x1ec4fc87730cb6 0x291c4a48a4b0d9e)) (q (w 0x173c0e2407b8002 0x1ee367807b0a32 0x291c15fc6a50ee5 0x139c1f749498002) (w 0x1e1c6b987469573 0x1dac3b08ab90efa 0x1a4c34f8a39146a 0x277c19887730cb6))) (q (q (w 0x290c22a84530792 0x452385cf1292 0x1ddc03d89c313f2 0x1de23a3c001148e) (w 0x32b4438477d8d26 0xcc43b0806f0976 0xf241e689df1246 0x28d432d844f08a2)) (q (w 0x1a4c51c876b0d3e 0x23f44a4c7730eee 0x14dc28c853d1452 0x291c4fc8747038a) (w 0x270c36785290002 0x378c4ef407b80f6 0x291c3bb83c9079a 0x3c7452547478002)))) (q (q (q (w 0x28e473b8d591573 0x21c444f8b771e1e 0x1a0403884bb10e6 0x113c22887471386) (w 0x14a40008a4713f2 0x150451484fb09f2 0x152447e85471486 0x28e23a3c6cf00f6)) (q (w 0x2ddc55c8f0f1cee 0x12ec4398871113e 0x1a04227845100e2 0x1d1c56c89491386) (w 0x14a40008a4713f2 0x150451484fb09f2 0x152447e85471486 0x2ed2000c6cf00f6))) (q (q (w 0x3c2c518407b8ec2 0xffc1a544bb8002 0x1d1e5ae834a8d9f 0x125c7078b4f0ca9) (w 0x41c40849498d22 0x28e630389489023 0x2ae625d8f051485 0x227c5e38d9d13bd)) (q (w 0x28a44fc8a411156 0x1a944e184551572 0x12ec5218697146a 0x32a571c773089e) (w 0x2902597c54b013a 0x1cc3b9865b02ae 0x290c4fc844f08a2 0x2b8c49185a30976))))) (q (q (q (q (w 0x45188ab91452 0x55c15f89c282af 0x1ca20abc4bb1486 0x1bf439144bb8a72) (w 0x1abe13f86ae93f3 0x1ca2520c49309a5 0x129c2c64ab98df2 0x2d3e2af8d5a95c7)) (q (w 0x55c52380011da9 0x55e3c28e288003 0x18925dac5650b1d 0x3b9c3124cad8e9e) (w 0x13526aac74f0c52 0x3e430f4d718a9a 0x34a609e8d288c3f 0x1bc26b9c8d10ee1))) (q (q (w 0x1ddc5234dc185c2 0xf145544de39da6 0x1dda554c0011bc6 0x383e0008de3878a) (w 0x38a67078ef3148d 0x158468986d70389 0x1f14521856d15b2 0x291c5548a311422)) (q (w 0x7167148a4b1c1e 0x263a554c26d0715 0x5042d94e0f8336 0x395e6f18a469c8f) (w 0x1b645628b6b19d1 0x237c3cd881109fe 0x1f145188a430f0a 0x451f89930f8e)))) (q (q (q (w 0x28447148a4b038a 0xd8a0e2c0011cae 0x35ca408c24301ee 0x303251fc3af113e) (w 0x17646dd4d738dd6 0x38a640a82629b77 0xe3a72bc2cf0495 0x1efc5524e77887a)) (q (w 0x3abe5508a251d43 0x389626f853b1c49 0x64a75acacf06ed 0x128c7114193886e) (w 0x6da711c5930b1e 0xcf41af4eb7813a 0xc6414d4eb98486 0x13c2544ebb84d2))) (q (q (w 0x3b0e26684d50a3e 0x251a764c0370495 0xb9414c44138826 0x3b365d2835d053a) (w 0x18ec31f82e104c1 0xefc08783629d9f 0x7e45cd4ed38676 0x1ccc39683749737)) (q (w 0x4400a88c29dab 0x1f8276cc9330016 0x68276fc56301fe 0x1d2c64043eb87d6) (w 0x14dc2a080109dc3 0x19ac33e8a8e9dcb 0x3bce5b58c0c9dcf 0x3bd61d8875b0ee1))))))) (q (q (q (q (q (q (w 0x1db4785cacf06e9 0x3c3e55b8abf024e 0x1e6c16983e10565 0x304c4f84f158f3e) (w 0x2a5c4d98ba51766 0x2a5c0058e069827 0x3ac60ec8eb09c0f 0x39224e2c9c50699)) (q (w 0xfac0e64e498aca 0xfae0a08592839b 0x8e278dc74f164d 0x1f74406812f1ad2) (w 0x1c12406c82f1056 0x1eca6b4c2f70a4a 0x49c375899b0bd2 0xddc371895d0842))) (q (q (w 0x2afc5bb8e4b1d3a 0x269c1868d411036 0x196c35186911362 0x350278ec21b0432) (w 0x120c186863f187a 0x1a1c34b89a71362 0x3c7e10e82190cb6 0x1b3e10b821b0d9d)) (q (w 0x1b3a790c2431345 0x362c3b846cf8ebe 0x2c342c14d8b82ca 0x267a586c4831876) (w 0x120c5594f238f82 0x1efc4d84ab380e6 0x1da4241863e9e4f 0x184a794c21d0432)))) (q (q (q (w 0x2fc46b64f2d8d8a 0xee43ae86c51a82 0x1a1c4bf89a3061a 0x34225f8c65b0d26) (w 0x1eec4c54f318222 0xfaa79ac9b51e67 0x1f1c4c543eb8baa 0x342a79cc9b51e6f)) (q (w 0x35b2685c3bb020a 0x215279dc89f0d86 0xa6279ec0f7020a 0x26e279fc241004e) (w 0xcec7984f418f76 0x16fc2c24f438776 0x324e1398c929e8b 0x26d47a3c7c51315))) (q (q (w 0x3bca7a5cddf1e93 0x26c43dd89b90df6 0x26d44d582151e96 0x3d2e4c582a51bbe) (w 0x3d362a9820d0191 0x1d644dc86d11345 0x3d044c54f4f8eae 0x26d44d58215174a)) (q (w 0x5aa7a0cf4b1bbe 0x2c42a4f4b80da 0x26e27a8cac5002a 0x377c4da87bb15ee) (w 0x35027a0c98b1e82 0x39ca7a9c67f061a 0x268c4d382430da2 0x3d5632d86770cd6))))) (q (q (q (q (w 0x10847abc5d51a6d 0x3d661cf87671d3a 0x3d6e42488ad0c79 0x3d764cb86a31361) (w 0x323a7afc75306c5 0x2bc44ae4f61842a 0xdda578c115025a 0x3d1c4d84ea39d46)) (q (w 0x3ca27a3c777136a 0x16741cf875911aa 0x265c4c589a3134e 0x1db4353869b0d1e) (w 0x323c32d8f41130e 0x16bc4cd82151e8e 0x5fa46ac777136a 0x257403c82031e7a))) (q (q (w 0x261c08a812d15e2 0x18547904af19e82 0x1d4c22f86c3111a 0x4242b7857515aa) (w 0x8641bb8847113e 0x1db410e82170436 0x3d845788f41130e 0x262a578c5af1336)) (q (w 0x3d044c38af1073e 0x3ab2578c777136a 0x1354647cba51e7a 0x15340468ebb11ca) (w 0x19c44cb89a71362 0x26ac10a86770cbe 0x2bc446a8777136a 0x332c0468ecc9e43)))) (q (q (q (w 0x3d5431389970ea2 0x90c4d582150da2 0x9a41378c8e9d9b 0x23430382990c52) (w 0x19f43328997134e 0x268c1218ecd1362 0x26d44d582151e42 0x323e57888d50eee)) (q (w 0x189437b8ba51d59 0x239436887211e7a 0x268c4d8854d0c0e 0x19e433f8997134e) (w 0x323c4bf86830cda 0x26ac10a88d515e2 0x257246ac777136a 0x206c55f8c0b1606))) (q (q (w 0x5442a48e58432 0x180a578c00b0022 0x3ab61068c8f8aa6 0x35044d8830b11e2) (w 0xaca472c8e51ea6 0xd5c12386f7046e 0x181c36886270e42 0x265c4d389a30a9a)) (q (w 0x1a0c33686791362 0x262c472865b0cfe 0xf2c1e389b512fe 0x16bc4cd88d50722) (w 0x3d044c389ab042a 0x19f47aa89b0846f 0x269c77b89a286af 0xddc093899a91ab)))))) (q (q (q (q (q (w 0x1d9c10d82191eb2 0x1f466e48e5874a 0x25fc4d389b110aa 0x19e432f867101fe) (w 0x157c70489a30ade 0x155c2b74855960e 0x594478c58501ca 0x180c2fc81d70b7e)) (q (w 0x19c446a897e9c13 0x15344d8867f0cca 0x266c2d081271c12 0x1fec1d2876710aa) (w 0x245c472884b1772 0x196c7a08987046e 0xd5c341897e90ab 0x2b621abc855132e))) (q (q (w 0x1dc43e289b11e9e 0x15b43ac8cb890ab 0x265c583855f1346 0x21542d085a71336) (w 0x2afc44f88cf06ae 0x87410b88e5108e 0x8dc48b83a50ece 0xd5e4c58f41130e)) (q (w 0x21561ab8df51369 0x23561ab87731369 0x268c3b58f1d1315 0x26d4348869d134e) (w 0x245c1d088d506ae 0x23567a08987046e 0x1b0c36f872d1ad5 0x33ec2108b291d3a)))) (q (q (q (w 0x177477d8d37174a 0x26ac10a8e4b12ba 0x2afc40e889f043a 0x265c03982871036) (w 0x85c10c885511aa 0x261c11b89170742 0x49c1bb42379e82 0x8de11b898a90ab)) (q (w 0x26d411b8f2512fd 0x10846b9423786ae 0x30021abce9d0c7a 0x1c2c31e48d5848e) (w 0x1a4435189a71362 0xa1c6a08073132e 0xddc42487d3115a 0x86c10c83a1024e))) (q (q (w 0x3c944bf821d042e 0x261c3b687730cb6 0x3ca44cb48e59e82 0x2c1e34586a3134e) (w 0x23964728d9d122d 0x3d434b87c91361 0xe441e589171316 0x25fc3b988e50eee)) (q (w 0x35ae11b899f1e4a 0x3a744ae84211a91 0x36e610d82191b72 0x8dc704cf37133d) (w 0x266a11bcd6b136a 0x8641bb81271b72 0x1f044c54d6b8436 0x26c2766c2371372))))) (q (q (q (w 0x1a2c4c58bf197e2 0x269c766899f0ee6 0x26e47a089870ed6 0x1a2c5f84ecd846e) (w 0x262c11b89b90ee6 0x45423e8cce97e3 0x2afc5bb83770c7e 0x3bde10e821b0432)) (q (w 0x3504039830d1eb9 0x196c77b881b050e 0x8645f889a70ee6 0x3b347a08987042e) (w 0x262c1e4897f0722 0x262c79183cb122e 0x1dd25f8c2371372 0x2fc43bb4ecd8d4a))) (q (q (w 0x2fc4472899a97e3 0x28ae515881c91cb 0x1bac3798643134d 0x3bde3dd89b497e3) (w 0x8de11b89b911ca 0x262a472c1eb02d5 0xeac4c54237846e 0x260c63089b51df7)) (w 0xf1d846e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,163423802475829895813851561988),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(18,515044718053547161499015979150),(34,108203214755541699262603271),(36,128450951049373550557331463),(61,13134550210372281212969),(75,126035128835749417312296977),(85,3189150858733221330172583010611119795462086660),(86,26125523834744210752942738446213621525698821931025),(93,113260906021007),(104,124824616366432827151122451),(111,93091900089111838659616788),(112,93091568025198314727579668),(113,7748434239113395355795),(122,68915449876284992429301785),(140,1080989261941514281),(145,119988322814686348131360772),(170,963870386419859607),(171,139104395706543),(172,963870386419851397),(174,1785012994253444884350391602585608),(195,762606125446892033885715275796),(201,9224218816401206665373),(203,1126021967331434643),(206,1013428127148531847),(209,14430085321),(214,837758051981418645),(226,1253443),(228,8227964015537009361036),(229,16711491737),(230,4503234731599910820776388678795406),(256,14094147737),(259,7674552683927042113669),(283,1482787),(284,10773348923201055662084),(293,810742502202318980),(294,1026915284316102788),(295,1026919682631049348),(304,10846928735012546469894),(305,10847144912193109417990),(316,819750800968704134),(317,1035923583082487942),(318,1035927981531652230),(337,262462633466178950501803245598),(341,72846562326915467196104877),(351,16712081577),(353,126034501461787381667758092),(356,14429692057),(367,108203214755541699464142895),(380,71937838568131166416920721),(394,2271892338242268744948661323317264),(418,837769598330101906),(420,11363464596172608667668),(425,11274756136),(426,14899929223),(427,487335862147362360178643208012504920014883),(437,68623788864252174315367489600949264439),(440,11437260579666835849238),(444,6715326459403781218327),(445,17282053251296826546201529867038933014),(476,15099961385),(495,126035017979635242799349786),(499,846786653983331405525146026057),(500,1126024165750988987),(501,1013428126947401881),(502,100617461948569),(503,1126031863674814670),(521,1139514621720789020),(524,1135011022027194523),(525,138551150149788),(527,123153691844704),(535,255046176052530008154142220296),(536,1720341),(550,80273342496835),(555,887298196832829572),(556,896305396087570564),(557,950348591616016516),(558,124804368744580),(562,1459208065542299652),(563,1459221259950268420),(573,1026932878649892996),(582,107899876279781799720288264),(583,12027736546106405347334),(591,1080994217999245484),(594,963883583378350214),(595,1035941177416278150),(596,1035945575865442438),(602,8892375592454497796232),(604,138003609215111),(605,8892402627796560060592),(619,113643491678314068152082473),(622,15053020595190753755202),(624,923326993851793540),(626,932334193106534532),(629,986377388634980484),(630,119860593524899),(634,703177750449056501326776868884),(635,930967483902603376592316465193),(646,108203214755541699263078479),(648,13208332683068297371689),(663,51512453065616208219943843966514274335),(664,132506051010750),(692,1080947481573335064),(705,12617996333166656798742),(708,10367493556174091501590),(726,126035018123768025208995866),(727,14429888665),(728,15235195033),(729,15101255830),(772,2393557085605356697300864461914137),(780,8892402629995650343087),(783,125907571515539),(802,123709957595293),(805,1080943079768596521),(806,1121527164670107874),(855,9150634525732254580777),(857,13134604256868827963428),(863,15436906723),(871,11363757335096391540771),(881,108203214782563847118823462),(882,1080994217999302828),(883,1135039063399170220),(884,1135037413527748780),(888,1648379043718479918),(898,1080995317645164718),(924,1906764406486890619787100750528520),(927,11437981192440921907222),(931,126034796609696959604080676),(936,1022418282630906004),(958,136904701313193),(967,1017933926738911410),(980,1017936125426655410),(1000,14351864145614343290884),(1001,3481897),(1002,14499438098204019703812),(1003,14647012050793696116740),(1004,89767095817241578590060582),(1005,14352044302795457003554),(1006,14942159955973048942596),(1007,15089733908562725355524),(1008,7748447747163028619411),(1009,126034796591680911625715732),(1010,2089320948503085798942478038278166),(1011,3514653),(1012,3547445),(1013,124825944559043676800860182),(1014,14499618255385133416482),(1015,3318031),(1016,124826092160020613624643610),(1017,887303695062114436),(1021,3514649),(1022,3547417),(1023,3318043),(1024,3416349),(1025,1085498366040080493),(1026,3383583),(1027,3514655),(1028,3547423),(1029,1212563),(1030,15567935720982009210482244548329138907371337647330653942988804),(1032,69217792390006045798506643),(1034,3252519),(1036,3350823),(1039,3449129),(1040,89765988985562362099712008),(1042,3547433),(1043,14352044320389790793794),(1044,14499618272979467206722),(1045,14610298719827390726178),(1046,126035018231867610875183154),(1047,14905446625006743552034),(1048,15089914065743839068194),(1049,130568490055422470280331314),(1050,2515296122367639808584604935618594),(1053,2531609),(1054,1318510146938183532983522861252628),(1057,943342954769967026144683524116),(1058,84931318742799567664070676),(1062,3547447),(1063,3252549),(1064,3318085),(1065,68916520251368112685056157),(1066,767558490878600102642631098393),(1072,3547457),(1073,1139548160316448965),(1075,80273342496875),(1076,756685010740740136),(1078,626472924144776577593654968482),(1082,3481929),(1083,3514697),(1085,1026900988382969956),(1086,900800198816596040),(1087,14610298737421724516418),(1088,2150158270771006118241827568320546),(1089,80273342496832),(1090,1134987379439861884),(1091,2924887),(1094,828761849185206425),(1096,1080944183911415920),(1098,963850593599782998),(1100,3514721),(1101,819735405523927094),(1103,3416421),(1104,1085498367650930864),(1105,3481957),(1106,2924825),(1108,9187334333803909259399),(1110,3481959),(1113,307042983687519092713074475045),(1114,15101288608),(1117,1035908187637710950),(1120,3481969),(1121,684627416702812184),(1122,124826092412252981700476978),(1123,1008886589873487968),(1124,810728206269186100),(1125,657604719426961424),(1126,139104395944136),(1129,113260906135695),(1130,9335097462319832539309),(1133,279804976653788186214161260582),(1134,59156893081821415007425470384019152916),(1135,1139543211976704148),(1136,18777130473263230519975806581998821396),(1137,732891938021731965830582026265),(1138,693273020434010430175254290440),(1144,103367511432038939214659605),(1145,824242854582845504),(1151,215421213909605470835264708637),(1170,881448370804924729786653646889),(1185,84122639171612),(1188,616564870247980526487073112232),(1189,1032473428561865710277509947433),(1205,711649014467035166),(1223,123709756686490),(1224,15101288602),(1226,110511791440006),(1239,1134992872366907445),(1250,28135200106132086874089517689335148245979349696516),(1264,1085493419378811016),(1276,8892393620597305114799),(1277,68915560935102388437680265),(1289,1117012568181407864),(1301,89767022237457257977364516),(1303,8892362091551219843205),(1305,7268841412844082880644),(1307,9150409303414520447096),(1308,616564870247994037285955223720),(1309,767558490878640635589368889375),(1311,883925762409758934943249375273),(1312,8560329696078257004680),(1314,623994626029900987564490457236),(1316,8560329696077853819015),(1318,8892402627798036652237),(1324,17281748935912820717348933904443293704),(1363,6789217058628868055173),(1364,8523224525002509721750),(1365,828761848849604741),(1366,855785096552554646),(1367,6936804533563372576901),(1368,6383316631413488566420),(1369,255044967753976253774043537433),(1370,118211594543302),(1371,3383639),(1372,1085495067505451184),(1373,12138380987250208456726),(1374,59489240650537402473281076778280206358),(1375,3383607),(1376,2547993),(1377,15973728467),(1378,1053966022829768839),(1379,65892360838755939798630540),(1380,84931392682915844300881942),(1381,19608019702233996458672799008914849800),(1382,19608019699756604890786126845876289553),(1383,12617996333166656643094),(1384,828761849185280148),(1385,2056340),(1386,16980476052),(1387,93694961032856553415680031),(1388,2072812),(1389,118211594150041),(1390,136351656124457),(1391,56826191963905616159858828),(1392,689133764974657566),(1393,69521425950599287018160262),(1394,1013428127551529110),(1395,115462211281029),(1396,762606125262424593148619759641),(1397,11363568183911840456729),(1398,833231906056503320),(1399,129754452688948),(1400,1053962173398220835),(1401,833250047998459944),(1402,108203214782563847118823494),(1403,2072764),(1404,14094344345),(1405,93391917921215851992055840),(1406,16980517093),(1407,68177237934144),(1408,132506252460233),(1409,15100797081),(1410,833250051756556328),(1411,108208048419553628773867555),(1412,16711999689),(1413,1008872294074548296),(1414,255046176938117856474140295190),(1415,2548021),(1416,36572293687334791633207316),(1417,137455128600766),(1418,15101255888),(1419,828762948696793238),(1420,1049404690586402856),(1421,1044961021121839240),(1422,8707894651363880632489),(1423,833250047998476328),(1424,11363739315200122454036),(1425,136905372541112),(1426,1040449725517078678),(1427,14094541001),(1428,16980476092),(1429,15369576596),(1430,16980271292),(1431,72845344589573134576918664),(1432,8412724170455587283040),(1433,139105000071341),(1434,16980517069),(1435,13758963860),(1436,812119194395110487953636663321),(1437,132506252288160),(1438,1116976830227611700),(1439,1135011021691650204),(1440,1134991228737126452),(1441,14027448510),(1442,1080948033208582196),(1443,103366442524819),(1444,896315842521899142),(1445,7933005284632488460420),(1446,6936804533563641110676),(1447,14430101705),(1448,113945538413550667857018900),(1449,1761428),(1450,107598678058756988312379428),(1451,125907571744921),(1452,9335137996365948010660),(1453,1053947328648847525),(1454,3416373),(1455,1116972980930379896),(1456,833250050884157480),(1457,7379530879535577366568),(1458,84931429423264009921380372),(1459,112713432014995),(1460,16980025501),(1461,1053947328447479970),(1462,136904768397481),(1463,725165861937872960),(1464,1044936279962443912),(1465,16980082797),(1466,123709957595289),(1467,3383655),(1468,2941285),(1469,950360688727212182),(1470,107900983300638041969311782),(1471,1139532766213980314),(1472,123709018071193),(1473,8264974595073636040744),(1474,8892402627796627202245),(1475,101166009729078),(1476,123709488251030),(1477,14899929238),(1478,93996048654502607250948104),(1479,1121498015665127448),(1480,2531625),(1481,1139548160786202828),(1482,89765140462371964467937312),(1483,123709018071185),(1484,1044961022799585444),(1485,711652310518341665),(1486,16980492510),(1487,5608458756888971116553),(1488,2150098843603384418178676142686212),(1489,623994323983129723818510745796),(1490,9335106447525834768546),(1491,70728949673533180990472342),(1492,93091568025198314727579684),(1493,828762948898160788),(1494,93696104730989123407880230),(1495,93696104744503220824875046),(1496,62871706505693199774892168),(1497,9335106447525364908189),(1498,122060489285782),(1499,1126024165750956215),(1500,3514711),(1501,2810167),(1502,732891939054749636707565772838),(1503,732894659137843769623208861734),(1504,8633900483645847994530),(1505,75262642718388286111776792),(1506,1139534965237235890),(1507,107598124629397786098835497),(1508,8412562077158187901096),(1509,1085498367650955437),(1510,11474298200596664598550),(1511,623994626362167588914137268428),(1512,138000387637410),(1513,1785067471473744751977227037753366),(1514,67102393593621030745907350),(1515,127008023060630),(1516,7895918079571503816727),(1517,846777897297813668),(1518,70730683680981960566825122),(1519,1121496924677243028),(1520,812120101089475198925517692953),(1521,131954817900616),(1522,8633927506343123763357),(1523,9224371956382669463709),(1524,120410617405597),(1525,93392766444406249623814152),(1526,2924873),(1527,89464680070542517336350758),(1528,886437914727039204105512075299),(1529,136901344886838),(1530,108203325436006141721624614),(1531,100067638190105),(1532,99437395542479395497361416),(1533,1121499673590669476),(1534,756683907134595081),(1535,1121500773102297238),(1536,9335097462319832473764),(1537,85768416796697),(1538,12618253041644019048518),(1539,100066832883737),(1540,84630304899105563357683734),(1541,93694961046367352297668639),(1542,16980492478),(1543,1067457028019355804),(1544,84931318724783519685705748),(1545,76473413379056670485979157),(1546,93696104703966975753502742),(1547,99139185621925386462478344),(1548,76473450475233194047455391),(1549,1044961022799282309),(1550,103367511405016790554009622),(1551,136904768413877),(1552,103367511535621730644574230),(1553,693273020434118520414937350149),(1554,732891031327367257607480066056),(1555,15620214017941515168277569571899252758),(1556,7379409246058533036055),(1557,72845455256526777146785932),(1558,15369142405),(1559,1135007168165584950),(1560,14094467093),(1561,732891031327367257607480066073),(1562,137454121574547),(1563,130856783405215),(1564,1071984270167023814),(1565,13208332683068834390054),(1566,2941225),(1567,9297807599670038765609),(1568,93696104744499372399837215),(1569,124258908332187),(1570,7416419872882147139732),(1571,702630265642000437),(1572,136904768397465),(1573,76169374120719644240347284),(1574,93998262389909286474366996),(1575,1080987064260624449),(1576,1212485),(1577,107599858704424751959154786),(1578,107900466575600955592851492),(1579,14430011540),(1580,1044962122310688903),(1581,107598678076773038303895588),(1582,139104328908948),(1583,732894658104826098746225115161),(1584,2039865),(1585,963859941059395735),(1586,8376927353406708660923870835425302),(1587,136905372770488),(1588,8301940165559205372040),(1589,17613853160286055090968586459025743899),(1590,136905372786872),(1591,1121523316177813670),(1592,963857191877664901),(1593,6936754982421794029713),(1594,8818597636552047034530),(1595,1013428127752904902),(1596,123709756727494),(1597,118210789040275),(1598,14430027926),(1599,900799093062967305),(1600,137454054523039),(1601,136904567234744),(1602,7626809993203583535348545699192873),(1603,100063611658294),(1604,896317493198864519),(1605,136355548995704),(1606,487341176321185540725606491530273262977062),(1607,132506251952273),(1608,103669226351078687398985736),(1609,8781695141208258961583),(1610,131944684003345),(1611,828754151395762311),(1612,9224421497627167219846),(1613,123708817088672),(1614,1121525515468800072),(1615,139104999022653),(1616,132506252402889),(1617,1085491220154278048),(1618,1085491219684516000),(1619,569509848836932697064733999257),(1620,2352974934330993490893130210467860),(1621,1071983720075149383),(1622,1062977070777917636),(1623,136904701681848),(1624,846777897163571353),(1625,8523251547150365376687),(1626,59489889687644719326815724927050891286),(1627,13909268418326325411862),(1628,107601666485341776270606372),(1629,1139511873076871343),(1630,1139548160853319868),(1631,15772123260),(1632,8855401035659521876039),(1633,115461875736729),(1634,9298289517823301746836),(1635,16980476115),(1636,1071983718196297894),(1637,1022420481855627428),(1638,130307229065376),(1639,123709488152726),(1640,1080989263015518249),(1641,8523224525002509566087),(1642,76473192018133288295506082),(1643,8449437547608159715461),(1644,828762948898250902),(1645,9298239956233342033961),(1646,8892371098750474584199),(1647,6494006103054195196039),(1648,9150485846462082768921),(1649,1080943079701487657),(1650,70728949673531531723030678),(1651,9297978754048064987190),(1652,1085489568739066018),(1653,9298194926832661831741),(1654,9298059818841827450941),(1655,138554572218433),(1656,1080973869852729385),(1657,8892344063958369771656),(1658,72846414748461475103522975),(1659,9297978755151536250903),(1660,1130533264211607716),(1661,8634076121282402074783),(1662,125355601207437),(1663,8486403092793753395252),(1664,1085497268071956649),(1665,1139532763999158430),(1666,7626809987158954437275400899592257),(1667,540425225560827177691266369660657860788228),(1668,6789217068525546537093),(1669,824258248953766021),(1670,1026930674324349033),(1671,138553766912117),(1672,132506252460239),(1673,16175079631),(1674,950367834143244420),(1675,16980476100),(1676,7379517371482253041727),(1677,125356406153333),(1678,9335178533161177743570),(1679,139104328909010),(1680,8412616116501197168692),(1681,9298185943824139755625),(1682,881476782037479246515258826850),(1683,287228385649131817761157406740),(1684,6789226075723727536263),(1685,1085494518957400233),(1686,3732416506929978754610264835981447),(1687,1121528260758085686),(1688,846777897163571333),(1689,1747438441694011396),(1690,17614360195764927671581866039235985412),(1691,16980361406),(1692,693273021061321334668216442902),(1693,9150670547930928717944),(1694,1126021966526472382),(1695,16778125407),(1696,10920940896786848227363),(1697,93696104730989123407626259),(1698,93696104730989123407650835),(1699,1117018059497611305),(1700,139102650876063),(1701,9150589481488167305336),(1702,93696104825568014184669206),(1703,16980082875),(1704,725166955476254736),(1705,14094344349),(1706,70126147096801536703266948),(1707,886400735277397602011667947561),(1708,16980254925),(1709,118211594543305),(1710,14094344325),(1711,1002751380351690879196421210116),(1712,881448370804924729788666847273),(1713,136347495833697),(1714,107599010100150317097787465),(1715,119860593524800),(1716,131957436235919),(1717,93701085604090604119416857),(1718,13135108664975164244003),(1719,968374535332560926),(1720,8892375602350102446216),(1721,16980099183),(1722,9150553421901131186296),(1723,139104395690157),(1724,139103120580767),(1725,188188649182078803550041849860),(1726,22972247214591635890520070),(1727,139104396042462),(1728,122060220588191),(1729,14429888669),(1730,108203214755541697383784486),(1731,767558489734897463724165423142),(1732,299614134341578315137754267684),(1733,20106967047813607907177487843408920596),(1734,20106967047813607907177487843408920584),(1735,139104396042430),(1736,1085495069048963248),(1737,107598678076773038438522948),(1738,732891938021731961982089986073),(1739,1135012121739755550),(1740,812120101089506725772310945817),(1741,812120101421584151194838286344),(1742,16711590041),(1743,8523251546600273993878),(1744,732891937394475107831146151941),(1745,8634103167071704154212),(1746,732891939054749633958316810245),(1747,9297974246605583335548),(1748,128452205509049651562856456),(1749,84930876002923001273434120),(1750,84930876002923001273417736),(1751,17281748935912820717339926705188536328),(1752,116009349464196),(1753,1085495069048881318),(1754,108202919607636520111366185),(1755,16912425057),(1756,767599296847657802973910949913),(1757,139104395993295),(1758,139104395911375),(1759,139104395632813),(1760,1648379043718479911),(1761,579421832775745762476176982148),(1762,9335169526508054552696),(1763,122105418783587037975224354),(1764,981902380337037398),(1765,4219251282054889266484086431613062),(1766,968389382095954055),(1767,136347831435361),(1768,84930876147055783683063816),(1769,76473450475233194181828770),(1770,2056388),(1771,812120101569158100485777981445),(1772,732891939128536614101445804040),(1773,1130534363924848806),(1774,70730573144651400432124101),(1775,16711606453),(1776,14094344339),(1777,16711606425),(1778,136905372786910),(1779,1071984270166966470),(1780,2941239),(1781,1785005566613209172068741805162504),(1782,17281282455350844531259953460212400136),(1783,1925342),(1784,1761476),(1785,16712081639),(1786,2039913),(1787,103366442524835),(1788,1761301),(1789,1121528811789008968),(1790,1135017063770292289),(1791,127008492732591),(1792,108202698242201285109932073),(1793,99515802632220),(1794,4624854909797813294788254985568404),(1795,1080983771162443888),(1796,15033376803),(1797,8560226109437932347527),(1798,626461136084909589234153734276),(1799,68010157973085362794496146),(1800,115461875736723),(1801,131953609941046),(1802,138554572021825),(1803,131949784735808),(1804,16913399905),(1805,1080995317645164735),(1806,1139542662556926158),(1807,11437661403332273954854),(1808,999917328266616967),(1809,8523395679379461947524),(1810,76171219020335037466550479),(1811,7564011834922329342097),(1812,14647174191377277050886),(1813,1135024760351801409),(1814,1080981564823355457),(1815,767558490066943363399410769945),(1816,72845455265533977341075596),(1817,137455128141983),(1818,70728949664524332602507421),(1819,1067478469435760772),(1820,68916557090809215412502669),(1821,139104328909004),(1822,60819442201985711515046592591381970990),(1823,708130114626322906183918362638),(1824,93695551342177711003418671),(1825,231979223474086450316355096171151171724534633090662404),(1826,1765472634030112814),(1827,123709488029849),(1828,14698602694),(1829,93694149349095161534341145),(1830,1076486768202145926),(1831,1076488417469587590),(1832,981886983952621719),(1833,828750302635163781),(1834,1013423729102028959),(1835,810740302977540228),(1836,137451705589927),(1837,1035950524204638342),(1838,8855464068462723014696),(1839,131404995559591),(1840,6789122479188067098757),(1841,139105000104165),(1842,63778253305456582278062212),(1843,8486470657787508711558),(1844,123156577591336),(1845,828750302635262087),(1846,68915560935102388437680260),(1847,8892375604550803300525),(1848,8855193826645483528232),(1849,1062977070912282788),(1850,1134999471584190504),(1851,824256599485046934),(1852,52896666541324006669254792),(1853,9335106444777189974178),(1854,8449437547608159789189),(1855,1035923583082487959),(1856,136905171460325),(1857,255925562459833196645845100537817212301548029609189380),(1858,19608344260406572436277187413438677014),(1859,16980476083),(1860,103669742931986839857840166),(1861,1720389),(1862,15369650377),(1863,122058542817455),(1864,1035925232349929606),(1865,124523196739434889154707464),(1866,8892393620598513279152),(1867,118210789040263),(1868,107598678099293235598630948),(1869,123709957988553),(1870,11437512784544570728483),(1871,846786653429897554816791928857),(1872,1135043453593198657),(1873,113945612182512014228504598),(1874,1126026915805282482),(1875,14094508165),(1876,1720453),(1877,9187564047624830509190),(1878,132506251894929),(1879,138555110064248),(1880,693273020434118519865450110998),(1881,693275741697858329887904022548),(1882,56830784658964547859598665067161501718),(1883,7563885732483294199953),(1884,8449455565305607004329),(1885,72846340961464289745772680),(1886,1013431974365438101),(1887,132506050871471),(1888,13490167941),(1889,72241878047169870420320452),(1890,136902687924377),(1891,1139543211977195739),(1892,887308094182588581),(1893,1085491220153893009),(1894,136905372401833),(1895,59488916131983744046680402108340305926),(1896,137455128600798),(1897,1121496924677243037),(1898,11437508280944943357974),(1899,14429708441),(1900,981897982155882520),(1901,130856984895678),(1902,132506252337342),(1903,99516138307731),(1904,123709219651743),(1905,139104396026044),(1906,8634089656273023344775),(1907,1080990362527146057),(1908,1040455772629680294),(1909,125908175888532),(1910,130856984756383),(1911,132505044238495),(1912,14899929286),(1913,9335124486663490076834),(1914,113643491687322916674248729),(1915,136347830984739),(1916,139104395583647),(1917,66524279119907),(1918,2924853),(1919,122060220809351),(1920,118211594543254),(1921,9187325324955051303060),(1922,16712081609),(1923,20273120547284908781218140492195577876),(1924,93696104730988573517668377),(1925,56830784658964547859598668365763633174),(1926,15101198431),(1927,1022566885453503855081363529753),(1928,15100272721),(1929,139104932896916),(1930,9335178529859555410082),(1931,108207678930658481849253958),(1932,16711999717),(1933,15235391689),(1934,466979),(1935,41376947737255361897784839261374455843),(1938,16711590057),(1939,131949784473635),(1941,9335137999112780685444),(1942,881451091183207301929778298916),(1943,693273021061321329719944331281),(1944,828761849185247365),(1945,8389599267),(1946,16644022307),(1947,8120967203),(1948,16643792931),(1949,15385652035937563901987),(1951,70124486754712069675851909),(1953,100617462030469),(1954,103371385356380809277882390),(1956,16643924003),(1957,693273020434064477219409002513),(1958,72846082459332233862955144),(1960,70730462486711553515683875),(1963,139103322169534),(1965,93998336402091954316001318),(1967,950360688592978068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742959,get4 s2742959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c86329851f0949 0x2d7478e86cf1315 0x26c2791c2371306 0x1a944d18d6d0d8a) (w 0x260c3af865b0d3e 0xea43674f29846e 0x3652367c2371306 0x12ea6cac2170432)) (q (w 0x36544cb44bb8df2 0x26c43b9865b0d46 0x26d41e1897f0f7e 0x3c8c40e898b0f76) (w 0x21544c34f3d8722 0x211c10d82191e7a 0x1eca79ec3911e46 0x2e042ee87730e36))) (q (q (w 0x1eec4cf89b1136a 0x2c1a7a0c7c10f7e 0x262a583c7730cb6 0x108479e89171e82) (w 0xddc096895d1d3a 0xe447918847130e 0x2e02791c21b0432 0xf1479a4f418a9a)) (q (w 0x3c8e79e89171e46 0x1dda79ac4fb0c49 0x3c8e79989b51e46 0x2152583cb071361) (w 0x260c10d8219072e 0x1bcc3264855846e 0x3cce1cc87708c9b 0x2dca79ec3c30ef1)))) (q (q (q (w 0x3c7c4cb4b7387e6 0x3d1e1f9879e9e3f 0x1e847a7c74b0ae5 0x31460728c508f43) (w 0x3c7e3b9869d1e3d 0x2fbc07287e31039 0x86c10c89b118ba 0x260c4d18761042e)) (q (w 0x30f461d47e3846e 0x1a2c4cb89a71b2a 0x3c7c4d187e30d46 0x196c79189b90432) (w 0x1f8e6f189170ee6 0xfcc361845f0f41 0xd2c6b6861701ca 0x22ac3f4889f069e))) (q (q (w 0x269c3b08c3b1162 0x1a7c34989971346 0x85c10d82190d52 0x26e411b8983043a) (w 0x1e863b9865b1e46 0x1e844bf87e31315 0x72c48b47e398c2 0x1e8663087a09ea7)) (q (w 0x35041a584431315 0x213441287e91d3a 0x8dc4c182170436 0x1f8c4c38c610cb6) (w 0x110e3d0897f0ee6 0xfcc4c588db160d 0x86c10c874b0f3a 0x3c8c4dc87a112fe))))) (q (q (q (q (w 0x229c30986c31162 0x196c10b821d0886 0x8dc4c187610ee6 0x229c30b845f0ada) (w 0x196c10e82170886 0x8dc4c187610ee6 0x268c78f898a8887 0x31843d0897f0886)) (q (w 0x1f1c581899e8887 0x4b44ae8443136a 0x262c10d821906ee 0x2cb42b747a1922e) (w 0xd2c07283f30fc7 0x1e844238b5d1642 0x3c8c4dc82170436 0x260c22189b50eb6))) (q (q (w 0x110c79c47a1846e 0x2c1e28c860292bb 0x40c49e83fd1315 0x8dc4c183f30fc6) (w 0x173c4d58f508fc7 0x35b433889b0965b 0x2cb436e86d71346 0x2dac7798d370a42)) (q (w 0x2bdc56c86c305a6 0x260c3ad89ab042a 0x20fc4518b2d846e 0x25744cf87e30696) (w 0x3c8c4dc82170436 0x260c22189b50eb6 0x1e844c38917046e 0x215459689868f43)))) (q (q (q (w 0x20e441f8abf1146 0x86c57b83f30696 0x1d6c79189b9042e 0x8dc4c18443136a) (w 0x25744cf47a18f42 0x110c4da8efb0f42 0x2ca2221c2371306 0xfcc4dc881d1e76)) (q (w 0x25fc46d87bf17de 0x196c34386931346 0x8dc4c1821b0432 0x31b44d8898b0e5a) (w 0x1da44d38765136a 0x1d944da87750886 0x1efc4c547a18886 0x236c78c89a290ab))) (q (q (w 0x8dc4c1821b0432 0xf0c4bf8769134e 0x262c3b689870f42 0x3d1c2218765136a) (w 0x1e8642a89b90f0a 0x269c3d08df31361 0x110c3b289b50ed2 0x1936345864c8887)) (q (w 0xf1431f876b130d 0x365430b8917095e 0x2ddc3e988a3050e 0x85c10c8839107e) (w 0x8dc4c18761043a 0x1e84218834e8f43 0x268c4cb89a70ec2 0x196c34b86a30d16)))))) (q (q (q (q (q (w 0x86c1d387770ee6 0x157c11b8983042e 0x25fa3d0c4431336 0x30c23d0c7a1057e) (w 0x1e844c5485588be 0x110c6fc899a8f43 0x35b63c28f4692bb 0x26e410b895d0692)) (q (w 0x8dc4c183ad0d9e 0xc344c5495d9316 0xeb46a087a11362 0x20fc3e982371306) (w 0xe04637495d92ba 0x269c5eb84971472 0x19a43bc89a3132e 0x257432d86750d02))) (q (q (w 0x110c4cd89ab04fe 0x3ca24aec7a11362 0x1d1a367c6cf1dfa 0x35ac3c288471e8e) (w 0x261c3b586cf1372 0x1ddc1c883c31316 0x1a4c4d382170436 0x1dcc34f89a30ec2)) (q (w 0x8dc4c1895d12fe 0x245a3a3cf530d9f 0x261a4aec6cf1bc6 0x25744d3872d06ae) (w 0x2ddc41f86870696 0x206c3e989a3157e 0xc341fe8d4111b6 0x1d1c4bf898b074e)))) (q (q (q (w 0x86c10c8201127a 0x8dc4c1821d042e 0x266c2af87a11362 0x196c36789170886) (w 0x26e43d08f2686af 0xd5e3b9898b06ae 0xdda367c9ab15e1 0x4540a089870ece)) (q (w 0x110c4cd821b0432 0x3d22396c357136a 0x1f8c1a5474786ae 0x26d43ad82170f43) (w 0x86c11b898306ae 0x25763a389b08fc7 0xd2c1fe82c91279 0x1d9c5d7884716ba))) (q (q (w 0x266c10b821b0432 0xd5c4da875b0886 0x3c524bfc2371306 0x269c3c28d8f0876) (w 0x26d44d582150ec6 0x2ddc5f849a386ae 0x175441c847d0f5a 0x267c3c287e3199e)) (q (w 0x25fc4c389a31e6e 0x110c4cd821d0432 0x257478e8357136a 0x3d5c4cf47e39316) (w 0x26d4221899b0f8e 0x262c3f1842106ae 0x25fe1ab8f388fc7 0x1cb44238b5d0f41))))) (q (q (q (q (w 0x85c10d8f1d0fc6 0x260c1ab89b50eb6 0x3d1c1a5472d846e 0xec43ad82170436) (w 0x8dc4c18357136a 0x1694596899e8f43 0x35da3f1c357136a 0x34dc21d8b6b1766)) (q (w 0x266c4d582150baa 0x1d1c4d88e090886 0x1e824d1c357136a 0x1d9c3c28db9161e) (w 0x110c4cd89a3130e 0x26d439689170762 0x1e8611b898306ae 0x190c31e84b1132d))) (q (q (w 0x1b644d38e950ec6 0xbec3a389b10de6 0xff40f6816b107a 0x261c3f18b6b1316) (w 0x1eb421086eb1622 0x85410c85d51a6e 0x20e45bb821d1356 0x21043fd883f1146)) (q (w 0x1e8449e80ef069e 0x1d6c39689170762 0x260c10d8357136a 0x110c4cd8217046e) (w 0x25fc4cf42158f0a 0x8347654215842a 0x14ec46686ce842f 0x15b42fc84c91ab2)))) (q (q (q (w 0x854221899b0abe 0x8564bf899f12ba 0x8544bf85d5133d 0x856221899b1372) (w 0x262c10a83571ded 0x8663f58838842b 0x22a20e2c1c51245 0x197c5fa421b877e)) (q (w 0x8de1ce8e4a843b 0x3c021abc75909ad 0x1a3c75d44438abe 0x135e1058eb68963) (w 0x28ea321c3c71021 0x1d8449246cf8eda 0x1d1e0ee88fe8e5b 0x36223d0c7851989))) (q (q (w 0xe7471747e38cbe 0x22a60f18e3e9023 0x3a7a47fc00d1ccd 0x13a471249178eda) (w 0x248e1df8e7a89d3 0x1822492c76918c9 0x1d8446e460983c6 0xdae3b5836a91bb)) (q (w 0x24a49ec76d1d69 0xcb2048c091000a 0x190a049c32b054a 0x198c6da432b867e) (w 0x190e2b18de0865b 0x25764eb807d16bd 0x185a280c5010371 0x25fe302822f0ec2))))))) (q (q (q (q (q (q (w 0x260e10a80ed1abd 0x261e63f8b9f124d 0x25fa4c5cd6f13ed 0x265e3b1865f147e) (w 0x1d6c77a83b116a1 0x3340228ba09337 0xd3c1a582dd07b2 0x1fa45d68377050a)) (q (w 0x1dac198884d104a 0xd2a16ec21504b2 0x1fa416e82850572 0xb7612c8331104a) (w 0xb7c17187d90509 0xcb412c876b0cc6 0x11406687dc85bf 0xd3c30b83770046))) (q (q (w 0x206c5ae889f157e 0x41988761103a 0x8bc3b5860506d2 0x11610a82590cc6) (w 0x1fa416e801b069d 0x3361b480010662 0x7425784f308c9 0x33445386170c26)) (q (w 0x20bc4288045050e 0x964331863f0ec2 0xcc416f86050ed6 0x85419686b5045e) (w 0x1e0c2ae8832808b 0x21fc427846485bb 0xb746bd42df89e6 0x13cc15d804505be)))) (q (q (q (w 0x229c30b8613095e 0xda40008761019a 0xa1419686b50a22 0x198c31f8287007a) (w 0x854302876b04b2 0xb7611a834e819b 0xb7e12d8063050d 0x16fc2e28c1912cd)) (q (w 0x1d522aeca21131a 0x13fc3d147838d7e 0x4441ac847b0fb3 0x157c3bb856f0ada) (w 0x14a425f4833942e 0x22bc2df88770bf2 0x9640938c3b0fca 0x213e5f980730906))) (q (q (w 0x157439c812717e5 0x2da44278a191806 0x20cc2418a1b0cb6 0x1cc3458a1d0d2e) (w 0x1a944e086a3142a 0x24842cf892118c2 0x1a8c50a88331b3a 0x24f22aec7730d2e)) (q (w 0x180a419cabf156e 0x46c2c3484f8a9e 0x120c2cf88518ab6 0x1a9479e493d8ed2) (w 0xd3c77e8616933f 0x1da454849a38ec2 0x120c31d49a78eca 0x59a4d8c6051357))))) (q (q (q (q (w 0x2a0c6d149b5824e 0x28e63c287549373 0x28ee3b484830b0d 0x1cc423086c70c21) (w 0x37a41bb4a3f8e82 0x15ba578c76d1876 0xce41bb4b119692 0x4147304b2d8252)) (q (w 0xd5c41988ce96a3 0x2e7e1d185a1024e 0x2a8a5d0c47b0ae5 0x19dc52d4bd78f86) (w 0x2f5a5f8cd0d150a 0x1d9c4ff4bd78f72 0x1db45364bf38eca 0xa4a5f9cbf3141a))) (q (q (w 0x1af463a4bf584ce 0x2c1c2fe4c658cb2 0x31be2a385fe960f 0x220263ac89f11b9) (w 0x185c30984f30d92 0x171c2c244f3842a 0x21bc2474cc58242 0x21be3a78572891f)) (q (w 0x343609081e302d1 0x31aa055c2150155 0x85469a4c6b842a 0x1f4610a87d09a6b) (w 0x1f7a3eac2150fa9 0x8543eb47df842a 0x1f7610a87dc8faf 0x2b2417c215105d)))) (q (q (q (w 0x85441840ad842a 0x20ae10a882a9063 0x1fb23edc2150fb5 0x85468347ed842a) (w 0x220610a88809a0f 0xc526a0c2151b8d 0x8546be4315842a 0xe10a80029abf)) (q (w 0xa8a41ac2151069 0x85409142a3842a 0x35ae10a8e428247 0x27126b7c2151d05) (w 0x85440649c5842a 0x20361d38352842b 0x18fa6bbc7dd105d 0x1f5c45c4487890e))) (q (q (w 0x298c11789c89af7 0x8e43ee880e9afb 0x20ac40a82608473 0x2c00888c684c3) (w 0x1c82407ca77002a 0x137240ac6d70a86 0xebc27b4d898fbe 0xddc3a1863c89ef)) (q (w 0x233c4268d9596ee 0x51c2c74da391b2 0x8bc1a745678ace 0x36e63b38f329b6b) (w 0x371e14d80290529 0x195c5eec22117b9 0x33661de8cd89bc3 0xd2c1a680210471)))))) (q (q (q (q (q (w 0xa9415784168473 0x38961dd8bda9c13 0x17062e185c110fd 0xe341c482651781) (w 0x335a717c3c31783 0x1ed271fc105077a 0x1edc5134e4396d6 0x41c2ba4e4b8f8a)) (q (w 0x4442b94e6188e2 0x32ae1288caa9ccf 0xdd273dc3a101e9 0xcc43b68397024e) (w 0x3a5602784a49d07 0xa2a74ec6850ca5 0x16843b84e9f845e 0x60c06981849d6b))) (q (q (w 0x2eb612c8bac9d6f 0x3aee12c811f06e1 0x184277bc5d51bdd 0x7840b448a5914a) (w 0xd542af8ae29df7 0x3c763a189aa9e03 0x1aee36086bb0f35 0xe225cfc259173d)) (q (w 0x184a73fc3871cfe 0x120c6134c5598aa 0xa2c5c8834a984f 0x3c7e3b0822f0662) (w 0x3012247c7df091d 0x301632c838f08fa 0x3b263138ec90c49 0xd4a791c1290b09)))) (q (q (q (w 0x3e422c4f278772 0xd406a84589e53 0xcec1de888c806b 0xfcc1ff8cbe81ab) (w 0x35366a68916997f 0x2adc46c884d024e 0x157c7544f33919e 0x3ce619d83869e6f)) (q (w 0xaf615e82c10c25 0x1eec79dc6bb153d 0xcd469a4f3d9442 0x120c6464f498666) (w 0x122c0978cb4991b 0x3d4621e8c80996b 0x1ce26c2cd8506e5 0xa2a7a9c1e30242))) (q (q (w 0x20c445f4f5580e6 0x3d6602c84a69063 0x1b8a471c3b311c5 0x1eba7aecbbd187a) (w 0x3d8635e86c10842 0x1af436085dd0f59 0x1b0655b8a3a8d7b 0x205e76787dd102d)) (q (w 0xd2a767c47b0ad9 0x1d841a54f63961e 0x1d847b14f65845e 0x120c7a94f63845e) (w 0x1af453489770b3e 0x2a7c3e08a771dee 0xe446f785bf0d76 0x28843458a8d0eee))))) (q (q (q (q (w 0x1a944e98c9d00e6 0x3d8a35dc773152e 0x1dac5d68cbf0662 0x288450489ef1ec2) (w 0x1aec49983c50796 0x1a5c4e98a8d1506 0xe4454b86a50d16 0x3cb235dc7730eee)) (q (w 0x1af63af8605045e 0x1aec51087bf1e75 0x24ce2108e828d77 0xd2a4bbc3f30699) (w 0x34d431f49d38666 0x8ac181828a93df 0xd0c0a180e29413 0x122c10e40e38ac6))) (q (q (w 0x3cf454d4a2184b6 0xce446246bb8d76 0x29de03984c094d3 0x2a0e41582570fad) (w 0x2a3608d81250fbd 0x2ab254bc0670fad 0x4346164a9b8776 0x131c262862c953f)) (q (w 0x4b456786ce898f 0x1a3c13e4c2d8b8a 0x32d213ec29d0526 0x4940b34c9d84be) (w 0x17746bc4cb580c6 0x78c0908d8a997f 0x122c2c34def8eca 0x9ea77bca8d0fbe)))) (q (q (q (w 0x10f40e9805305de 0x24ea796c1ff1cee 0x33ba79dc9451cee 0x1b8a79ec95716d2) (w 0x177479642818502 0x3cb63e28f3c8dc7 0x29e45058cbf12f1 0x3b2a79ec7c519de)) (q (w 0x10f43d94f538bba 0x3d8e37985dd1ec3 0x28644fb8cbf12cd 0xa2c16d82629ecf) (w 0x1b41454f69850e 0x11e02382869ed7 0x3db611783fd0691 0x3dbe1fd82330691))) (q (q (w 0x24744898b691271 0x3dce1f689709ee3 0x3b627bac54d0999 0x3dcc5004f778b9e) (w 0x3de61de838a9ee7 0x20ba714ce291055 0x9dc32a4d619ac2 0x368600d8da09ef7)) (q (w 0x3df649c83bd141d 0x23127bfc33b1ef1 0x30e27c0c6b90d6e 0x25ca7c1c6850de6) (w 0x3e165018a71197e 0x3bca7c3c2091675 0x2daa7c4c6bb131a 0x20aa7c5c6bb131a)))))))) (q (q (q (q (q (q (q (w 0x274a17fc30705fe 0x10ac415430787f2 0x206413149d3884a 0x98e23f848309ba) (w 0x23120d3c1a70895 0x34da40cc37307ba 0x26cc50586df16d6 0x1aec3c28e630f36)) (q (w 0x3e3e029827a9f1b 0xa1a01ec03d008d 0xf42c380430076 0x18ac0178e568077) (w 0x88c1108386807b 0x181c3798e9c8087 0x395e12c8640808f 0x2a5274ec13d118d))) (q (q (w 0x4f44424dd39ba6 0x26b46e98a069f23 0x3dcc4954dd38d76 0x3e4e3a486249ee7) (w 0x2e947cac7011739 0x3e6634286249f2f 0x28726a1c1291a85 0x1aec57b898d1f2e)) (q (w 0x3e663038f989f2f 0x2eca159c6bb0565 0x1aec5f24bb38d76 0x2e8e35d8ba297cb) (w 0x33d25e7c6bb179d 0x1aec5ad4cf58d76 0x2dae35d8b6a96b7 0x33ea5d2c6bb1749)))) (q (q (q (w 0x1aec66a4cfb8d76 0x2e9e35d8ba699ab 0x2a672c6bb19c9 0x1aec008400b8d76) (w 0x5635d80148023 0x3062562c6bb1589 0x1aec6ee4c198d76 0x38d635d8e349bbb)) (q (w 0x248a436c6bb10d9 0x1aec6e149238d76 0x3c5635d8f149b87 0x3bca4a4c6bb1291) (w 0x1aec7724ef38d76 0x38be35d8e2e9dcb 0x3782721c6bb1c85 0x1aec5ee4de18d76))) (q (q (w 0x1aee35d8bc097bb 0x231240cc3371031 0x1ee454e436d86da 0x2f060998e9c918b) (w 0x26944d980471351 0x4c44424f9b8442 0x3dce7b989e69f3b 0xe327cfc00b1191)) (q (w 0xfb449d4fa18292 0x109c4174fa3928a 0x2c00a889a9f4b 0x23e47658a0a9f4f) (w 0x3eae00a88849f53 0x150429b8ee50016 0x5400888ba9f5b 0x1a3c6d94faf8016))))) (q (q (q (q (w 0x2343538d709f63 0x540088f9e9f67 0x2c00a88689f6b 0x38ce7198cfa9f6f) (w 0x184a7dcc43f1d7d 0xcf46814fbb8c0a 0x3efe7c587b09f7b 0x4dc05c81cd03a5)) (q (w 0x7363798bce8173 0x3eae00580111f55 0x3f061fa83fb105d 0x33ca7e1c4011281) (w 0x1bec5d24fc5811a 0x23b60fa88ec9f8f 0x3f2634d86d10c59 0xd8a7e5cc1914f1))) (q (q (w 0x25c27e6c223043e 0x1eca7e5cfcd1f96 0x1bac3d94fcf887e 0x9045e08ba69fa3) (w 0xe2a5e0c9a10476 0x37ba7e9c22118c6 0x2f945a64def876e 0x23aa5a6c43b16d6)) (q (w 0x9ac7bc4fd583ce 0x3f5e5d98af69ef3 0x3f6618c831f0565 0x3ac27edc6a7052e) (w 0x7646c54eb18242 0x8244a34fdd8242 0x26fc65f89609fbf 0x90c7124fe193b2)))) (q (q (q (w 0x10e421982b29c4b 0x147428f87ac8867 0x14842f64fe38952 0x1aea7f2cd37181a) (w 0x193c25446bb96d6 0x17ac6b3464f80b2 0x4400b4fe78bc6 0x1e7a7f4c00b002a)) (q (w 0x42c4614feb974a 0x16b27f6c91301f6 0xcec7bc45ad8efe 0x2f04208835e8eff) (w 0xf1c4d0833b174e 0x178c2f5880e9ef3 0x29e47e58b351fdf 0x34c74e4fcb92e2))) (q (q (w 0x2f047bc8d0b06c6 0x1ca25e0c3c70676 0x283a685c54d0d4e 0x8cc1a54e9d9f22) (w 0x447db4f7987f6 0x3e9e0088fa69f23 0x184a554c33b1551 0x9ac7d04fb78d86)) (q (w 0x50c0a488c69f43 0x17442ed8fb49fe3 0x10cc5ea82b29fe7 0x120c648858097ab) (w 0x3e4e3688f929923 0x2a727face630d36 0x80c0bf4dd39ba6 0x3c8432a41398272)))))) (q (q (q (q (q (w 0x3fde21d8f149e43 0x3fe62a0846d099d 0x312a7fdca37174d 0x7427fec361174a) (w 0x8fc60041d19ad2 0x4c409b8b5e9fff 0x400e37b8652a003 0x64e1598bd10325)) (q (w 0x245a802cbcb17a1 0x99c14d4e899d12 0x176c50950078632 0x1e6c27d85fea013) (w 0x402e3c285dd1726 0x284a5facbf516bd 0x1a6c313500d8bc6 0x3004159500f8da2))) (q (q (w 0xb945d28eb91996 0x3242600c299053a 0x1e44424ccb8b7e 0x2f941b34eb98106) (w 0x2dc460041018202 0x8ec1594b718486 0x30061b08367067a 0x4046377825d0c79)) (q (w 0x12fa6e8cdd102d1 0x1e422e501390ea 0x1a6c5b8900f0106 0x2e725b8c2430656) (w 0x176450950158dfe 0x17ac80650178b9e 0x40667668e14a01b 0x14a447b806f097d)))) (q (q (q (w 0xdd280dc5ff1d96 0x222c42688ad1e3a 0x1bac3b68a3b111e 0x3c7669b8b9d0842) (w 0x284a7cec1371f39 0x3c1a80ec5370a82 0x20ec0b2501f866a 0x408e6448458a043)) (q (w 0x40960a181491109 0x284a813c4bb0951 0x1f5c4e950298a76 0x10e621c838e93a7) (w 0x284a815c5470c05 0xf34766502d8b9e 0x40be0f181649d9b 0x40c63b4876d1409))) (q (q (w 0x2812322c5dd0c89 0x1f24550503398da 0x205640a900ca06b 0x40de3c28ed10de6) (w 0x30327d2c4231f49 0x1ec281cc701087e 0x26dc3cf8bb3087e 0x1b7c594503b8f0a)) (q (w 0x1e6c36e900ca07b 0x35e281dc7852076 0x40fe2e2897b0b7e 0x220a820c3c30ef9) (w 0x2812821c131026e 0xf0c3bb50459bc6 0x40be090902ea08f 0x41262f185eb1f4d))))) (q (q (q (q (w 0x26ca825cbb30f3d 0x332807c21f201e 0x32bc538504d96ee 0x1a5c53f4caf94e6) (w 0x1a74501504f8d16 0x2094826505193fa 0x8bc30988a7113a 0x2062826c3310c0a)) (q (w 0x148469b4819957e 0xbfa829c7850f5e 0xeb41a950558fae 0x36b66d68166a0af) (w 0x23761a48b7311b9 0x33ea5b9c69d0ee5 0x34dc21f8ba5207a 0x26ae3b489aaa07b))) (q (q (w 0x11ce23982490c51 0x41664e5867914e1 0x269282dc3af06a5 0x8944c0867916b2) (w 0x397282ec65b043e 0x33c44e34cd199a2 0x417e38086529cbb 0x25ea830c08d0535)) (q (w 0x3d6c1bb50638242 0x26ca7adc7330e5e 0x417633f827f20ba 0x54005801110f9) (w 0x419e41d8348a0cb 0x1c8c3c386f51acd 0xb3416287d9197a 0x181c3138ec90c4a)))) (q (q (q (w 0x286c5118a1d0da2 0x9fc33c867f0cda 0x4540ea467f8cb6 0x41a61cc80e09d93) (w 0x2f761598bdd20bd 0xaca82fc6d90565 0x1a3452e506b886e 0xb1c391506d8d16)) (q (w 0x1bec779506f8db2 0x3eea838cbb3082a 0x41ce4518fbb8cc6 0x20f283ac83f0d86) (w 0x3c144f150778842 0x41ee8068d78a0f3 0x254238ac7151de5 0x1b6438a507d83da))) (q (q (w 0xcd419989ee8e2b 0x4116822892e93df 0x39ca219c43303a5 0x2c2452d4e738d0a) (w 0x42066f18a0aa0ff 0x1c045d95083926a 0x1c0477950859de6 0x26cc8428a0aa10f)) (q (w 0x1c146065085882a 0x1e6c6668b92a113 0x422e2ed85f8999b 0x7d46d7508d8a6e) (w 0x222401d508f80da 0x3fbc6bc403b903a 0x3fbe36e879a9af3 0x42462f185eb20c9))))))) (q (q (q (q (q (q (w 0x5a25ddcbbb0b09 0x40e45d9509380c6 0x425e2f18faea12b 0x2e4a84ad0950f3d) (w 0x82c064509989f6 0x42761048602a137 0xf9a844d0532111 0xf8420b43e78ed2)) (q (w 0x426684c879aa13f 0x2ecc15986e10f45 0x10e613984388dc3 0x324a0c7c5ab031d) (w 0x40b42fe45ab8e02 0x4286114834a9927 0x3c543d890532059 0x2bdc3cd8e090dba))) (q (q (w 0x2b0a851c785136e 0xc43f950a58dfe 0x38fe19d8e3e8fe7 0x25fa554c3bb1551) (w 0x19cc51f497f8cc6 0x2cb63b68b2c947f 0x3d4a6dcc75b1b71 0x1db46a14f53840a)) (q (w 0x3cf63e38f3c9a87 0x41a2807c225201d 0x17a460c50698eb6 0x20d615d8834a14f) (w 0x33124cbc759132d 0x1d8416e4cc58ab2 0x26c63b489b085bb 0x3aea27bc75b09ed)))) (q (q (q (w 0x1dac5d64ebb8742 0x123e228848e975b 0x1af272bc76b1cad 0x1d847bc46bd8cba) (w 0x3f4e1118fd29ef3 0x40420c9cbe50325 0xf1c5b850118ed6 0x30066fb8c0096e3)) (q (w 0x1126bcccbf1af1 0x1db47994045872a 0x32763b68c9c9e67 0x3ef26f7c5a11bdd) (w 0x3405c4fbd8676 0x2d361dd8b4c8173 0x3a127adc76b1eb5 0x1da46464e858ed2))) (q (q (w 0x3d763318f5c991b 0x41327fecfcd1ff9 0x8bc066504d8cc6 0x98e2428262819b) (w 0x2b277bc7691ded 0x167c6b740ad83b6 0x13ce35984f29adf 0x26c210ac76d0429)) (q (w 0xe545d649b18cc2 0x2e627380b8975b 0x332826c7612099 0x114413140cd872a) (w 0x34dc7ca8f1484c7 0x26d603989b4a153 0x40f2824d0491c65 0x145c328503d8bba))))) (q (q (q (q (w 0x1a043378a8ea157 0x1e8c3c4905ea15b 0x1ca282fcbb30f3e 0x27c237ec5390dfa) (w 0x20fa857c9eb18da 0x41d41a45073a0e6 0x8bc57b83f30f36 0x2c3c5d650758f0a)) (q (w 0x2ddc3e980cca163 0xddc2be8e56a167 0x42d612c88471156 0x18fa85bc8570895) (w 0x211c45583710afa 0x37a472b50b98ed2 0x1d341c750bb86e2 0x40262e89008a17b))) (q (q (w 0x3bca85fcde90c7d 0x40da7e3caf71f8e 0x177460c50378d1a 0x430e3348284a183) (w 0x1fd2862c1ed02c9 0x6540e747eb8fd6 0x4326116834ea18f 0x244a649cb071925)) (q (w 0x2f4a865c1f303f2 0x49c3b68e890e86 0x4467d896a9d13 0x1bec276800b002a) (w 0x1714866cb9d0df2 0x2e9457b50cf8b7e 0x2f22868c96d1df2 0xbb40234bc98816)))) (q (q (q (w 0x2b447fd50d39b1e 0x26dc1de833b1c7e 0x964337837a9c7f 0x3fee1f0844086f7) (w 0x2e9286ace092112 0x69c0e050d79f2a 0x212c55f880710ae 0x22b46c241a783ba)) (q (w 0x3616447888b109a 0x173c56280151f3d 0x20543d94f9f8bb2 0x300240ac6fb087e) (w 0x19b44ea4c01974a 0x39c472e50d98cca 0x41744c04cf199e2 0x1b64837879c9cbb))) (q (q (w 0x1e146c786f316d6 0x381c2e78f8c9ce3 0x41be2e885fca0bb 0x29ca86dc3c10d75) (w 0xa346804b319662 0xa363688e73008e 0x34065d28d4f0565 0x353e33b865f14a9)) (q (w 0x353c529866b14fd 0x437600a896a9a9f 0x88411286f30ca5 0x12c474a8de0a1bf) (w 0x269237bc2af0dee 0x29e2338c9b30ce2 0x295274ac7c50f8e 0x26da870ca5b0cca)))))) (q (q (q (q (q (w 0x2b22871c68d0ee6 0x2372564d02f0242 0x23761178b5d113e 0xcd408d9021069d) (w 0x16262c48164a043 0x3dbc1a482351389 0x2d7463a50e58ec2 0x356483789b898eb)) (q (w 0x78c3018b0712e6 0x41bc7c850e783ae 0x180c58389611ab2 0x3fca874c1d703c6) (w 0x180c2fe89631ab2 0x4252875c1d703c6 0xecc48e50958f0a 0x271a876c80d06a6))) (q (q (w 0x284a877c9d71612 0x3f440550f18ac2 0x14a42318a76a1e7 0x46c40986030faa) (w 0x5ac0b38f6903ae 0x1fdc40e8873196a 0x167c039822f11ba 0x284450c8a151436)) (q (w 0xce01985749027 0x237253bc4791836 0x2b6265aca871a8e 0xe2a599c7851666) (w 0x31d27b4c2230442 0x4340dd50f58cf2 0x143c24750f78132 0x2dc0e9448f8b0e)))) (q (q (q (w 0x371c168824e8a1f 0xb9c1594dc7852a 0x43ee78a8d8ea1f3 0x1d2c3c38b271425) (w 0x404e80987f8a1fb 0x3aa426a85612039 0x421a80ec471010e 0x3a1a7ebcfd71666)) (q (w 0x3a1e3a687531a3a 0x20ba843cfc121c9 0x2d5287fc3f70806 0x2d5611a82dd08c6) (w 0x341c2ac8a3f10fd 0x13e423d487f8b0a 0x1b5c6638b26947f 0x1e142ee90a8998f))) (q (q (w 0x440e2a784d4a203 0x2bda882c0fd16bd 0x16fc2c2873112ee 0x1d846da49779a6e) (w 0x3a0c21089769b6b 0x1fd45ae8abf156e 0xcc4093876d0fee 0x441e3f48db492ef)) (q (w 0x3b2a670c5a119c1 0xc2c14551098416 0x4400a8456a217 0x443623c847509da) (w 0x377400a845b0ae5 0x443e27680110016 0x44461d883a91449 0x444e03284850e71))))) (q (q (q (q (w 0x12f288ac5570b09 0x494849511789e2 0x1e1c2b08be6a127 0x8bc114821497cf) (w 0x296c33a8a52842b 0x13b422c41198232 0x11c423485630ac2 0x13542b784930936)) (q (w 0x116a249c69109a6 0x158c32a8c590442 0x15d401584c50e9e 0x124e34884930ade) (w 0x3f5a262c1f51e5d 0xcc410a4f2f936e 0x317210ac3690002 0x49c1bc51199656))) (q (q (w 0x25444d0909486f3 0x44762f58b9ca237 0x447e26f84e30bd9 0x341a890c3e5082d) (w 0x3c8a095c7d70256 0x447c6814f238ab6 0x1e6c1a08c0ea247 0x303e85e838f0f3e)) (q (w 0x449607c8107118d 0x2542893c0b10185 0x394081906907fa 0x116c22b856ca253) (w 0x2c00a84ed2257 0x44be2a3912d8022 0x2cec3018b07119a 0x316e62d8f64a263)))) (q (q (q (w 0x21544a55133845e 0x3942ba513591ba 0x252c6288348a26f 0x3ac07987dca273) (w 0x2e465c88348a277 0x3d9287fd13b21fd 0x37cc83f513b8662 0x2a1c1f98f64a0ff)) (q (w 0xcc43c28afd0f3e 0x28947388a0d0726 0x9a478a513d936e 0x89c17d8297227f) (w 0x10843c2834b0896 0x28341c983311b1e 0x1d844db8a251ce2 0x2347a3828d150e))) (q (q (w 0x2d7442b913d13ae 0xe4c1ba8847157e 0x2fcc506812d0662 0x1084738897b144a) (w 0x15dc6c7906d206e 0xa363c28a5d136e 0xa34738cd631541 0x165c2cc859b126e)) (q (w 0x1f2450a50378be6 0x40dc584907f227b 0x202c5af50378b2e 0x89c17d829700aa) (w 0x5f41a5844b02b2 0x2afc0728b5d10ae 0x10a456b8d27108e 0x2343538577037a))))))))) (q (q (q (q (q (q (q (q (w 0x41fe50683930662 0x1b5c1f2900d039d 0x1e7c78a90010566 0x26dc7308b3315b2) (w 0x1a9c40a90018f0a 0x2a1c23e8b1aa283 0x1cc43b08bb90b16 0x4b456b907f1096)) (q (w 0x1a9c8a0897b0852 0x2c6e5068393011a 0x5dc83fc5610add 0x93c36b829d1426) (w 0x2bf47308b3315b2 0x12ee04686a70976 0x1c648a0d00d0f65 0x84c21b8ad90dae))) (q (q (w 0xc8c18c8fd92096 0x84e3c289b70976 0x60c6228107146d 0x2c6a21bc08d0782) (w 0x1e147a383470426 0x8bc8398f648977 0x2b6454386c30ec2 0x12ec4eb871995fa)) (q (w 0x3d1c50683310726 0x84c21b4b1b8f0a 0x3f942b08a388427 0x400478a86bf065e) (w 0x2a444db8afd0e32 0x1c5c26944378f0a 0x39fc0bd8c0f1cbe 0x28dc7798715065e)))) (q (q (q (w 0x2b6438c8f15086e 0x275c4068e611666 0x2bdc8388e090426 0x15dc3c28f471636) (w 0xd1c2f885f30bde 0x29744db859b126e 0x269c2cc8a910b2e 0x1546d8417ba06e)) (q (w 0x6040ac81810ade 0x5ec5124717936e 0x1c2c5de417b8b32 0x20fc5ae87d3216a) (w 0x1c2e12c83310cd2 0x5ee2cc817b1ce1 0x1f2449a8ec513a9 0x317258dc77715da))) (q (q (w 0x397e6da8c4581ca 0x1a741988a1b0e16 0x1ddc3b989f70722 0x28745118de30ed2) (w 0x5ec58d90371242 0x2ef2385c59b0b32 0x2d743e990b9088e 0x181412c83a7107e)) (q (w 0x1a745428e5f1cff 0x2a3c3b983310cb6 0x1c2c3e483a72106 0x40dc2cc859b1636) (w 0x1c2e0bd8f0502f6 0x1a5c5298e7f1ec9 0x1dcc5b18f470cb6 0x28541c987770f0a))))) (q (q (q (q (w 0x27f4198913d14b6 0x1c2c52a89271bc6 0x16642cd903702f6 0x1c5c14d417b8b2e) (w 0x1a9c04688150632 0x26dc58289d71802 0x3baa385c9f31b8a 0x1b442378699195a)) (q (w 0xc2c062890e8e2f 0x15d422580a50996 0x302c55f88571cc2 0x148c4bd842105ce) (w 0x303469d85ed223e 0x2be42b08ac31df2 0x2da42bb8ba50df6 0x26dc512839b1b7e))) (q (q (w 0x2c6e6e28a0d04b2 0x1bc40c583031061 0x2a8458d8af69063 0x704418844a9637) (w 0x201c42b832d0a22 0x21244258abf115a 0x25ec09684291816 0x2a8454c82d9102a)) (q (w 0x2c6c68082590736 0x28945b489591ada 0x28346df8937136e 0x2a8438b8a871b8a) (w 0x1d3c329481594ba 0x41b4680856f05da 0x20545488d8f0de6 0x358c5508dbf0e16)))) (q (q (q (w 0x26dc4f98a5d167a 0x166c2f78577126e 0x17c42f985970b32 0xf2c4ee45f182f6) (w 0x1c2e3e489f08be7 0x20563bb83cb0be6 0x20c649a87c91241 0x36744f14815902a)) (q (w 0x249a59ecf051637 0x205459e8b639e0a 0x166c2cb817b0be2 0xb7607982dc82f7) (w 0x17c651287c31445 0x1d847ae870918a9 0x15b2384c605045e 0x1f1c81a48158ac2))) (q (q (w 0x20ca2f8c5f1167b 0x1fac0b24c0184b2 0x1fae093833104b2 0x22b46da80f30199) (w 0x211c4248b5d0fa6 0x40ba656c3950662 0x212c3fa8bb911e2 0x171421488111e1e)) (q (w 0x2972478c331024e 0x28ec5438fc908de 0xd245758761044e 0x275c5ae8ab7069a) (w 0x43143f587f70fea 0x1fae198812701de 0x1bec21f86d72281 0x1fac4ac905f15b2)))))) (q (q (q (q (q (w 0x3d1c4db88f112f6 0x2baa3f5c1f90f0a 0x3ac456487f716ba 0x41c44bd895901de) (w 0x283457b903f20f6 0x26dc59a91110fd6 0x1fae4d38a91144a 0x275c38b80cd150d)) (q (w 0xd2c25d80e50042 0x120c3988a5d069a 0x22b45dc85830b0a 0x21244258b5d0fa6) (w 0x7a409686cf108e 0x1e147a385ef0b8a 0x12ee1c9833106d2 0x34dc21fc43f1e29))) (q (q (w 0x25ec80689b70f0a 0x269c3f589370976 0x17c459a817b1522 0x146439344bb944a) (w 0x2dac5ce831f0db2 0x23345098fe50df2 0x2cd483d89b70426 0x2b260bb83888427)) (q (w 0x10dc2b78a33065e 0x233440a87191d52 0x2a444db8fe50ac2 0x3c5221bcb3520f6) (w 0x10da38cc9b70f0a 0x84c4eb8719101a 0x283457b90711c12 0x15dc3f589370976)))) (q (q (q (w 0x17c41a3817b0bde 0x1e145128f47136e 0x8bc34789d68427 0xd2c28c8a870e52) (w 0x1cc417d8a131f06 0x161422588cd08fa 0x2ee442b84ab0b06 0x212c55f828d16ba)) (q (w 0x2b5c0968937108e 0x1db4198839311e2 0x363c21086f31e8e 0x40344bd81e90b7e) (w 0xa3659a87851da2 0x283421bc43b0e31 0x28941098d8f051a 0x41a2109c5f102f6))) (q (q (w 0xa361cc81651076 0x36e2119c2331ad5 0x20cc46885830c62 0xe6441c8b5d156e) (w 0x9647518ef48977 0x18c61cc83310cda 0x39455b91150add 0x1d9477a8d8b119e)) (q (w 0x39414647198eb6 0x285465e871707e6 0x1c6432f866b1436 0x4b42e2839903ca) (w 0x185c2dd88b28fd7 0x14a450d85f50c22 0x134c0ef845f08de 0x234353894709a2))))) (q (q (q (q (w 0x155c2ac8a150402 0x11f424484830c6a 0x20cc44c85830b0a 0x233c46b889f156e) (w 0x1c1c3c8877111a2 0x17141b480010eca 0x3948344489825a 0x285465e871707e6)) (q (w 0x16ee32f866b1436 0x12244678c011381 0x1fac49085bb0ee2 0x1d942e2812d0976) (w 0x1ec2244c3990eb6 0x12ee3c28b351fce 0x259c7f38fb91e2a 0x1e144c68a1d0912))) (q (q (w 0x197c57f4489966a 0x1c622ddc7070f22 0x17141d8812103ca 0x3aa451990da8c6b) (w 0x1c5e2b088151666 0x26343c28f151fc9 0x117c4cb89c08e33 0x1e4440a871715fe)) (q (w 0x10ec38c4717931a 0x18d449087171fca 0x17bc2bb89670b76 0x12244fb8a1d0e0e) (w 0x16ec21e84ba8b77 0x1292244c48913ee 0x437c32c868d0a3a 0x12ee0078221044a)))) (q (q (q (w 0x19fc32b913f1381 0x160c6dc847d0cb6 0x212c55f8bb9119e 0xd1c1cc8ad7025a) (w 0x259c2df8d8f0842 0x3b4425d8b351fce 0x12242bb86f30f0a 0x27dc5998f8a8b77)) (q (w 0x1f1c2448d8f0b76 0x84e2f8817b0426 0x1cc42ab84311951 0x2b5c4258bb90b0a) (w 0x1cc41a64489825a 0x2d7455b8585159e 0x16ee0b287f70fea 0x36e22f8c12d1801))) (q (q (w 0x18c231ac12d196e 0xf8c51c4631824e 0x2bf459986bf082e 0x2f34367467f8ac2) (w 0x1c5e1988393025a 0x26dc3c28f151a6d 0x1fae2318d7a8e33 0xe8c1ab85f1119d)) (q (w 0x22ce3ac8d8a9133 0x26340abc1571749 0x213455b8f0a91e3 0x1d943b888d9119e) (w 0x2f3623187d4932f 0x1b0c37887eb0c21 0x70456c85150312 0x223c44e88090386))))))) (q (q (q (q (q (q (w 0x160c742836b04be 0x77c2e28483161a 0x41821b5c605025a 0x24841b58a150d4e) (w 0xbb44cb8391074a 0x270418c88f10842 0x28443ac865f1132 0x4b45b489470b8a)) (q (w 0x27745d282d912ce 0x1e4457f8a23131a 0xe8c33c899686d7 0x2be449045158eb2) (w 0x24823f5c9dd02ca 0xe9425886f7011a 0x17d40d487eb0722 0x1ff440488970382))) (q (q (w 0x14a42c1888f156e 0x1ca423e851d0e9e 0x27043478de10ca6 0xb9c1768a1b0a2a) (w 0x363c76890d30842 0x2e9437d836b143a 0x36fc4c685770816 0x77c2e287851446)) (q (w 0x4b44ee8b69128e 0x27da0d4caf712ce 0x26346df81a91f8e 0x84c0bd89dd1446) (w 0x1dc20d4c7c30f8e 0x30621b5cf5b1b46 0x288c4c68b351fce 0x1f1c3e181a913ba)))) (q (q (q (w 0x1fbc6a041a98426 0x62c2898041015e 0xc2c0e081c30b06 0x212c22588071772) (w 0x9642f88c0b10ae 0x1061cd8429025a 0x2be55f8ab71859 0x144e28e85b118c9)) (q (w 0x284c2d8c56115f1 0x36fc59a89b70a26 0x363c17687851da2 0x1cc2a88a5c8a27) (w 0x24dc1088169004a 0x112c185890f0a26 0x2a446c782e705e6 0x102c5d282d90082))) (q (q (w 0x26dc54c85ef07e6 0x2da44ac81df0b8a 0x10a40968dbf166a 0xe6c05787f510ae) (w 0x37145068a2513ae 0x1064f98af712f6 0x55e4db815713e5 0x144e2c2855715f1)) (q (w 0x297423084631b11 0x141c32d86a70c2a 0x89c01c8079200e 0x22347988b5f1426) (w 0x2be43a985630ac2 0x227c0e08189031a 0x144c44788891012 0x2a645238ad90d86))))) (q (q (q (q (w 0x2fcc59a8b6912b2 0x3714506812d0aee 0x9fc58289b7174a 0x27cc5b88a870c0a) (w 0x243c0378a5c8313 0x1ca401286a70a27 0x15845618a130a32 0x40bc0b480e50ade)) (q (w 0x8441ce8f0f0fea 0x25640ef8189126e 0x4b46df8b3516d2 0x3f646e28a0d0852) (w 0x55c17986fb0816 0x25ec2e28a250082 0x26dc4f98ba50bde 0xd741ac8294804b))) (q (q (w 0x1a3c5ee874f0ade 0x55c17680251522 0x26dc2058ba51fb2 0x2bdc02089f31b7e) (w 0x39c40d4821302f6 0x403460c40258352 0x39c4020c9b7166a 0x9410981a913e6)) (q (w 0x55e2b08754804b 0x626111822509da 0x44681845b07d1 0x6242f680150016) (w 0x25ca0d4cfe50f0a 0x12244ba8961209a 0x23e40388c9083bf 0x40c450289bf13fa)))) (q (q (q (w 0x26f4096837a8423 0x77c83c896313d6 0x38dc00c82070422 0x15d42ab86c308be) (w 0xb9c08182010e4e 0xfcc1f084411c12 0x1a5c35186a50cb6 0x40c43bb83910ee6)) (q (w 0x16fc2108df31bc6 0x120c38b41df973a 0x81e4e08961138e 0x1e7a108c8391ec9) (w 0x2e74291851903be 0x1afc7f281a90df2 0x378c3518697119a 0x17bc2bb87731be6))) (q (q (w 0x15ca0efcb350f0a 0x1c07e82139c6e 0x1d541f18345082e 0x6a42b08b3315b2) (w 0x31b45918c670d7e 0x6a659a8785079e 0xbce6c7867f1fc9 0x6a48388e091e2a)) (q (w 0x6240ef85ef0aee 0x1d520d4c785166a 0x3fec179437b87c6 0xafc0d443e99c12) (w 0x1c9a0d4c7850f3e 0x294a244c6d9058e 0x22b45dc8f65191a 0x211c424884b16ba)))))) (q (q (q (q (q (w 0x81c1ca8259175a 0x2bc10842078662 0x25d44e7904f101a 0x196c1988207143a) (w 0x81e351868b0d4a 0x2e6c4068121184d 0x259448f89bf13fa 0xf3c103903313ee)) (q (w 0xb9c39486a50d46 0x1612103c4210882 0x155c3b48fbb110e 0x22ec0908761045e) (w 0x260425d89a50eaa 0x3c112895f1232 0x41c400982230012 0x2b643618207133e))) (q (q (w 0xf84244841715fa 0x77c3c2857707e6 0x2e7428c85bf20a6 0x943cf81a90df2) (w 0xbca0d4c78502f6 0x303437d879f2096 0x382478a42078f0a 0x42ba108c9850f0a)) (q (w 0xf3c83c89db0fca 0x277487689bd0e0e 0x412c1088b288913 0x1e145b5843b0db2) (w 0x33c3044211930a 0xafc24440cf8672 0x171409082070422 0x6a44c28963123a)))) (q (q (q (w 0x5ec2f7857703be 0xe541a941a9804a 0x1dcc310881483bf 0xf8c07e83448423) (w 0x1a1c3aa857321aa 0xf3c3ba861d0c42 0x12263c2879f15b2 0x38241a08ea52111)) (q (w 0x2b6225dc785082e 0x287228cc0250422 0x25e22a8ca8f0f92 0x2e4a2f6c9670f92) (w 0x1e1469b911f0a32 0x6a42bb85ef1fca 0x17c634f87728a33 0x2e4c2fac6210ae9))) (q (q (w 0x340c20b911f0206 0x2ccc56c879f07c2 0xaa422046098f0a 0x378c3044615854a) (w 0x942f785770ee6 0x4212304c5190352 0xfbc1b48f8b0f92 0x17bc26f911f1a06)) (q (w 0x3a0a30ec3e10f0a 0x384c2ab876d1776 0x48421085c50912 0x2e4c2f686091062) (w 0x2ccc3cf909f0c3a 0x15dc012817b0a32 0x26ca244c7850352 0x3e2c5b585ed8f92))))) (q (q (q (q (w 0x14640d48b330912 0x182684f8af68913 0x304c07787c9128d 0x59439d8b648cff) (w 0xfcc33f85bb8b76 0x381c3e48d668def 0x18742f88b928fd7 0x15dc599879f213e)) (q (w 0x6a401285190f0a 0x1c2c4ee44898912 0x6a60d484890a33 0x44159845b06f5) (w 0x1afc27680150016 0x34dc6c78eef0bc6 0x43321bdcef90f0a 0x3c540c484e70bd6))) (q (q (w 0x2bf4599879f06f6 0x3be459a81bd0f0a 0x122637c911c86f7 0x15ca30ec37b0351) (w 0x2c008845b0226 0x1b7488684ed002a 0x15cc06b83448e17 0x1f244ea40d78eaa)) (q (w 0xbfc3e643459382 0x1f5c14588e70c96 0x1cb423184af0faa 0x228c7918581045e) (w 0x20fc55b8f810fa6 0x1db43b0834d1072 0x1f2450d44af8662 0x12bc5f147cd950a)))) (q (q (q (w 0xc9c1eb8b090196 0x382420b803b2112 0x5dc11788dd0eda 0x155c072810302f2) (w 0xd1432d83911c26 0x7146f1856d0aea 0x1e440ad87730eee 0xfcc3618b330ede)) (q (w 0x140c27f90990f3e 0x1f3456c87851726 0x34dc2df861d02f6 0x300c37b403b804a) (w 0x17b62f6898c895f 0x296a21fc785087d 0x1cc033828520aa 0x1acc03d816b04a2))) (q (q (w 0x1f4c45187fb181e 0x20fc42081191c26 0x2c2408a8127024a 0x12bc1eb90210692) (w 0x105c601867f2112 0x1e7c1f98b331c12 0x8bc3b085bf0f0a 0x178c3f586dd0f9a)) (q (w 0x17b421f90531a6e 0x5ec01281a915b2 0x72473b407b8c3a 0xcb4072832f1c26) (w 0x1fa45bb83490696 0xbc47dd88a7113a 0x1ec84a904b0aa2 0x1d844189057045e)))))))) (q (q (q (q (q (q (q (w 0x1e7c1f986c30076 0x140c60686eb0f0a 0x178c3f586dd0f9a 0x17b421f90531a6e) (w 0x18740d4834515b2 0x384c09384ae8077 0x42243be90410722 0x34dc2df85191c12)) (q (w 0x3a4078823280f7 0xd341a586b907ba 0x21343f4882d1d06 0x155c2c2888f1112) (w 0x2fdc06b8331024e 0x14643b080011c26 0x138206bc6050ed2 0x3e8461a81c9021a))) (q (q (w 0xb6406b83c30d76 0x103482585510d7e 0x72c418807b212a 0x1b7428187cd0076) (w 0x16fc2f187eb09fe 0xfcc21f8d3720a6 0x1e145998ad90f3e 0x940d485190bda)) (q (w 0x15b201dc61d02f6 0x1ee3cd8ea91c6e 0x20943f48da11b69 0x8bc8268fbb114e) (w 0x96419887610cc6 0x49607785ba81af 0xe2412881151619 0x2acc4fe41a9870e)))) (q (q (q (w 0x1a5c3b9423392ca 0xf76809816a87af 0xcc406b8c9f1ec9 0x2eb42228f64895f) (w 0x1116198884d0fd2 0x146661d8c3d1849 0x3bc30ed06702d5 0x2fe425f467f87fa)) (q (w 0x3fd43c3910c8d73 0x1c3c38446bb9cc6 0x42fa37bc25901ae 0x1fbe5e983770e82) (w 0x3c72387c70f18e9 0x19bc3f785bf0e8a 0x120c3b682590fca 0x246c58287769013))) (q (q (w 0xdec48a482d8ede 0x1f946f9892e910f 0xd1c416839b025a 0x221c2e28f05124e) (w 0x377c48f47e59b3a 0x1f962ae8d9d0fca 0x141c19781571f21 0x22f421086f106ea)) (q (w 0xb844c1884d181a 0x1624586888f0dd6 0x1e1488985831d0a 0xda400081270eda) (w 0x198431786bf0906 0x25820abc9cd0c0a 0x26042df85c51c66 0x141c57e81568a0f))))) (q (q (q (q (w 0x1e1438388091282 0x2da46018dbf166a 0xda43f28c07024e 0x7040c58d4082af) (w 0x3acc4038983034e 0x37ac3fa884b00c6 0x171421480af046e 0x295c4a6825921a2)) (q (w 0x3c140ab89c71332 0x49c2ae8b691806 0xda43f28c070002 0x69e6f989ce82af) (w 0x363c829909712e9 0x15843c145079a6e 0x16fc867832f1bca 0x141c2108f0f06ea))) (q (q (w 0x5a43fa8abf015e 0x2cd43c281a700e6 0x15745b48c031b7e 0xda460381270eda) (w 0x89432689a8815f 0x3c140578dfa834f 0x2be1eb87e502ae 0x26fc4c490490465)) (q (w 0x36fc3c28ddf180e 0x21b46f98a0482af 0xf5c0578157034e 0x2be3f28b351e0a) (w 0x37ac3fc84471b51 0x1fba0abc3a102d2 0x2ba119ce890e8a 0x2be012803b02f6)))) (q (q (q (w 0xcb2283c4ff0ae9 0x108437583711bd2 0x193612c8d37173a 0x20cc3fa8c4502c9) (w 0x49c3e6864d0b7e 0xec5b48c0304b2 0x2f8c3b9869d02f6 0x49c012817b1012)) (q (w 0x36744188345180e 0x5ee1b4803b004a 0x340c740911f1725 0x340420590390e02) (w 0x5ec2a88b330f3e 0x1e142f7857706d2 0x34bc01d80250bda 0x2be057803b004a))) (q (q (w 0x5ee742843f1ae5 0xec0128f25015d 0xee00a8112804b 0x1b0c2b9845f0e59) (w 0x167452840af8e96 0x1d0c7db879a868b 0x227c89a8f650e96 0x2bc3cf4551845e)) (q (w 0x3942a883f30f46 0xea057c89f11ba 0x45485e403b8016 0x23443f480ae8aa3) (w 0x3bf41a445ed91b2 0x24642f68eb48c9b 0x17b67938e5d134a 0x26846bc8b6b040d)))))) (q (q (q (q (q (w 0x1b3c4b84207966a 0x20e46c78abf087e 0xcc406b834b14e6 0x2b6436182071402) (w 0x28644d085771666 0xfcc3c1c9e7045e 0x1e7c01289e70eb6 0x279c82d89cb14e2)) (q (w 0x29ec57e80250f0a 0x173c76347cd804a 0x20b62e78ed08fcb 0x44aa419c45b0ad9) (w 0x36ec008800b002a 0x44c2436c6d70fca 0x260420b85ed0412 0x2b6436c886d0562))) (q (q (w 0x17b63e68d1b0eca 0x2cd46dd87e51f69 0x28322f6c7cd0bda 0x2a4470480d720e2) (w 0x284c2e78ed10e32 0x2cd456c8dbb0d86 0x275c4db8f270f0a 0x2ba38cca8713e6)) (q (w 0x1c62057c76116ba 0x34322f6c7cd0bda 0x17b457b471980e6 0x414c40745ed95fa) (w 0x49c2188d8a8f9b 0x2be449585a103da 0x1d643b28b6912a2 0x3bcc5008a7b076a)))) (q (q (q (w 0x10c64d08dbf0df6 0x24ac44f810918a5 0x181412c8b9f2172 0x31940968a73132e) (w 0x147421082ed12e2 0x303477c880f0b7e 0x10c43a785611586 0x2cd43ac8ad90d86)) (q (w 0x28042058a7b076a 0x36fc5d286fb1de6 0x96461d43b59342 0x28641da8af68863) (w 0x29ec53890591396 0x3ee21dac0250bda 0x2bf41da47e58bd6 0x21b62d08fdc876b))) (q (q (w 0x221e55f8ebb1521 0x62244bc10911bd 0x1d2c27f88df1a26 0x42457c857515aa) (w 0x1c07f82129133 0x173c4c78b010336 0x36ec76c82138ac2 0x2f2459a8ad92182)) (q (w 0x2da444c83d31232 0x23c61da85ed06d2 0x226448c8fc7123d 0xed42f688f11b7e) (w 0x36ec1098f909133 0x260459a8ad92182 0x3f3446f421396d2 0x1d6433c8d8a91e3))))) (q (q (q (q (w 0x359c7f489b903da 0x43046dd819b1322 0x264659a8f2716d2 0x269449f81ed1165) (w 0x3fc4c8898d1cba 0x3c9c5b488f101ca 0x22ce0ad83d31792 0x49c1e98bc90426)) (q (w 0x16840ad876506d2 0x23c61e988f0927f 0x36fc6dd81891f8d 0xde24c8cb350f0a) (w 0x26444c488b32182 0x1d9457b840b0426 0xed444c893f0b42 0x26dc44b42138bda))) (q (q (w 0x3fc2b08e0e912f 0x26446dd88f11426 0xabc5b48b350082 0x1066df89b71a02) (w 0xc6c03b80b30189 0x8c423186169133 0x225c02048b38cf6 0x2bf42f683b50426)) (q (w 0x294435386fc8083 0x18142b08d248427 0x363c7778a73101e 0x1b3c8948971087e) (w 0x234442687e9113e 0x1d944d0877111b2 0x2b643618b350eb2 0x3f6a1dac3310756)))) (q (q (q (w 0x3c541f0824f05da 0x29446c7808d1cc2 0x29c44d086771662 0x17b63c2879f1666) (w 0x804879826708b5 0x2341578e091fb6 0x15dc0de82f28dfb 0x2dfa179c7850f3e)) (q (w 0x3bbc40785610bc6 0xacc1f282f312e2 0x93c37e8bb31e2a 0xed42ce8a511cc2) (w 0x279c1038a010bda 0x286453889a10aee 0x1e143cf8b33166a 0x265c2df8ac285e7))) (q (q (w 0x340437d875915f2 0xed61cf8b331342 0x2cc4528808d0961 0x203a258ca710cee) (w 0xed42b0859d0426 0x4b421484b115f2 0x34047e58a010632 0xbcc08483c71782)) (q (w 0x29c44d087071666 0x25c2109cb351432 0x2544408905f1df2 0x266c46c80ef109a) (w 0x29c43ac89a10ee2 0xfcc53d892b076e 0x279c19887850f3e 0xb9c1768dc685e7))))))) (q (q (q (q (q (w 0x196c5988d8f1e2a 0x81c50083d105e6 0x1e1450c8a7b1342 0x2b0a103cad91666) (w 0x2adc2b785571e8a 0x1dc46c588cf01ca 0x2c42179c5a10eca 0x29445ee849b0e9e)) (q (w 0x196c33b8b311bc2 0x3bcc500812705e6 0x102c4a886fb03da 0x1e7c1038b691a02) (w 0x1d944d085771666 0x16843c28a710eb2 0x29ec50c892b076e 0x9453d80410426))) (q (q (w 0x3f644fc82b2840f 0x1b443a487891ffe 0xf847ec42138d36 0x1be439087231686) (w 0x1a6c35d8213197a 0x268410382138da2 0x249a103c041004a 0x622179c5a10b3a)) (q (w 0x443a1dac785166a 0xf464668ad50dae 0x1dc46a7878521f5 0x3948348b5d11a2) (w 0x2bdc1f98e0907a2 0xe6468d91310412 0x1b3c7dc89148963 0x23641f2884d0566)))) (q (q (q (w 0x1dc42b085cf131e 0x2bdc59986771db2 0x24844968927166a 0xe6468d87650962) (w 0x2b1479444b18662 0x3ecc730846911be 0x3dda2f6cb011f8a 0x1aee58085ed166a)) (q (w 0xf944c744b18962 0x2ccc7da84170ac2 0x44c41048b3515ee 0x2cd483246fd923a) (w 0x12c42ce86bb119a 0x436c7d344b18dfa 0x17e235dcb351666 0x5b435d46fd8a8e))) (q (q (w 0x1aee89888cd07a2 0x2dac76c85cf1a6d 0x1c8e48f8b351666 0x12c439185ed0d75) (w 0x1ecc42689328963 0xacc3b886fb11b2 0x263c76883e51a9e 0x16843b285610b9e)) (q (w 0x19dc4cd45ed874a 0x443c4dc906501ca 0x16843b283310bda 0x6bc80d45ed87e6) (w 0xf9443b8cff082e 0x173c4c788d71da2 0x278c7da87710ac2 0x2bdc59985ed1a42))))) (w 0x346c3b28785166a 0x2f6c3a50b42 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,16979337303),(25,13154689157),(26,7342691439533838475398),(29,65894058146388948857061525),(30,71335072983970160288530573),(32,1139547061341192279),(33,104465954168995),(34,886396201694690895436865437737),(35,132506655170726),(36,128450951049373550557331463),(61,1139548159980749000),(72,900812294652559497),(73,131953274978448),(75,126035128835749417312296977),(85,389300641935207681905832873525591345864708),(86,389300641935232441916208542080267184160785),(87,126039851215756278838501417),(92,67103020661321796974485639),(93,113260906021007),(102,7261835529744121302002566739337220),(103,292182261426435133267654123539),(104,124824616366432827151122451),(106,100617461989529),(107,32644797613768524266119209),(111,93091900089111838659616788),(112,93091568025198314727579668),(113,100615985537171),(122,68915449876284992429301785),(128,55617266207344130883035289),(140,1080989268317118505),(145,14647012062339038109700),(146,15620214017937585642841472216328249366),(149,540425225560827177691266369660657659428868),(156,8301863596116719902868),(170,963870386419859607),(171,17281748958197857044670104453683265544),(172,963870386419851397),(174,1785012994253444884350391602585608),(189,344392675416065019213604201620609723580438),(195,762606125446892033885715275796),(196,137452779569315),(199,10404391531424638009371),(201,6678505075586893078685),(203,1126021967331434643),(206,1013428127148531847),(209,14430085321),(211,136905372229734),(212,31572897316398679266729650016733552713),(214,837758051981418645),(226,548888),(228,8227964015537009361036),(229,16711491737),(230,76171219011327288455856332),(232,594283460661206683532781674650),(239,92362802389045),(256,14094147737),(259,1139547061341651031),(264,136905104335067),(265,1139543212245196962),(266,3456759799952352037430425803351889702669139972),(267,1085491220153835665),(268,93393873249063318258499606),(269,1121500773102297223),(270,13208413748962578186278),(281,160630559239934251580816217814849508548630),(283,11437274089914821238809),(284,3434472668208656014158568672651578567322386438),(293,810742502202318980),(294,1026915284316102788),(295,1026919682631049348),(304,262460819745340580137078677510),(305,2150158273491089243907087965470759),(316,819750800968704134),(317,1035923583082487942),(318,4888516331427128422211278550925446),(320,7261394825205866787613915752996873),(326,2454389457624683023001919437324308),(337,32038895686789422668677150),(341,72846562326915467196104877),(345,102266259734690),(350,107598678058756990325727277),(351,16712081577),(353,126034501461787381667758092),(356,14429692057),(366,93091014604860055328366597),(367,732891939128536606404528775175),(377,900803496478711895),(380,71937838568131166416920721),(383,14610330271413866733609),(387,93091900318794869966807076),(394,277330607695589446404865884176),(405,1031423831812808851),(406,13208364209366676987945),(418,8265042131474249883735),(420,11363464596172608667668),(425,11274756136),(426,14899929223),(427,13872496534515737878569),(437,20106967032958327989299375140134764566),(438,8376937259345317282531799124598823),(440,11437260579666835849238),(444,819741999438700567),(445,16980517023),(474,139104395837603),(476,15099961385),(488,9335137994165381038228),(491,16712081637),(494,17281748995341499459411999600389816328),(495,126035017979635242799349786),(499,103366958029716727928602697),(500,5132046384530550126714334636916892),(501,1013428126947401881),(502,100617461948569),(503,1126031863674814670),(521,1139514621720789020),(524,1135011022027194523),(525,138551150149788),(527,123153691844704),(535,255046176052530008154142220296),(536,108202661339699891323461673),(537,549700692145365843807275499662),(539,1139547057985871992),(540,8523220018653901873302),(543,139101040033951),(545,14430101654),(546,1072087207587529462419015770153),(550,80273342496835),(555,887298196832829572),(556,896305396087570564),(557,950348591616016516),(558,124804368744580),(562,1459208065542299652),(563,1459221259950268420),(569,8560320698774204096645),(573,1026932878649892996),(579,886400735277397600362601693191),(580,139104395845791),(582,107899876279781799720288264),(583,3813588059175507233231130902045238543733800964),(585,1121523314768552084),(591,1080994217999245484),(594,963883583378350214),(595,1035941177416278150),(596,1035945575865442438),(599,6247608631146257103082712321138729),(600,344405802942309270532186906909661798785048),(602,8892375592454497796232),(604,138003609215111),(605,42041703712042854490332608513743093916),(610,693273021061361875310730199057),(611,8707894637619850805385),(619,8301958157414907936913),(622,15053020595190753755202),(624,923326993851793540),(626,932334193106534532),(628,9298244508218461790415),(629,986377388634980484),(630,119860593524899),(633,3969690555134157295794631275832246199942234148),(634,703177750449056501326776868884),(635,113643491687314119574593577),(640,7564052382712339865754),(643,15906480276),(646,108203214755541699263078479),(647,67103020796430335752716433),(648,13208332683068297371689),(649,9150485859658302169097),(650,2454421654342791547861161648398358),(652,2089338279360887753965761592606728),(663,51512453065616208219943843966514274335),(664,132506051010750),(680,1130507972356915223),(686,1139547611097112640),(691,122060220588179),(692,1080947481573335064),(705,12617996333166656798742),(708,1906764406486890619787100750528532),(725,1044962122512392367),(726,126035128804232467466305562),(727,14429888665),(728,14698324121),(729,15101255830),(733,15620214017937585642841472216059789332),(736,119687567288493311217205314),(758,2821372337703397544205720176330392223131033625),(760,16711983273),(761,1121498022309003316),(762,130307766132884),(772,1139515721166192796),(778,105015575683230),(780,8892402629995650343087),(782,1785000614852978234564148115701768),(783,125907571515539),(792,2454463747024210344919575436795929),(794,2454429081983027260147209089753119),(801,1482899),(802,15100797085),(805,1080943079768596521),(806,13171245515396144726036),(807,1076477972511776935),(824,1080989265834221673),(831,1785012994253371088366897375420424),(855,9150634525732254580777),(857,13134604256868827963428),(860,17281748995341499459411999600389832712),(862,107599010140683813456879657),(863,15436906723),(864,124825391300854247923982358),(871,93694961046367352297766943),(880,9334975841486903722141),(881,569520426900938313425690534038),(882,1080994217999302828),(883,1135039063399170220),(884,1135037413527748780),(888,1648379043718479918),(891,2393604139115647400121797945237545),(894,132506252460237),(898,1080995317645164718),(900,19608405107635383501797767667538796582),(901,626469297182805269617078141080),(903,8458044610607422867242098339684372),(906,9335137999114995163298),(907,232759326963731770060076130335),(908,5679292592766212039651323606720537),(918,107598382910851808959569961),(924,1906764406486890619787100750528520),(927,11437981192440921907222),(931,26296534901074886576562205),(936,1022418282630906004),(958,136904701313193),(959,6752323575429251383431),(961,344405802861068190310298685292320754434089),(967,1017933926738911410),(976,1130504673687732372),(980,1017936125426655410),(998,9335061427474023301216),(1000,1751936540138848260),(1001,3481897),(1002,1769950938648330244),(1003,1787965337157812228),(1004,139101979844796),(1005,1751958533056086060),(1006,1823994134176776196),(1007,1842008532686258180),(1008,7748447747163028619411),(1009,36573991003988746660413476),(1010,132505044115615),(1011,3514653),(1012,3547445),(1013,1080983771162443873),(1014,1769972931565568044),(1015,160630559239934251580816217814850313961494),(1016,124826092160020613624643610),(1017,108313439338637),(1021,3514649),(1022,3547417),(1023,3318043),(1024,3416349),(1025,1085498366040080493),(1026,3383583),(1027,3514655),(1028,5131704671971543499379513915416598),(1029,1212563),(1030,92363339276341),(1031,1008926177124515936),(1032,93696104744499372198453273),(1033,189337904721843900046322618554514890301509370198040596),(1034,1794244),(1035,3991994021096221501340137090413146846458331140),(1036,8376927355219875934825392908984358),(1039,3449129),(1040,89765988985562362099712008),(1042,3547433),(1043,14352044320389790793794),(1044,14499618272979467206722),(1045,1783483730447679532),(1046,1126032413497762011),(1047,1819512527466643500),(1048,131951596675096),(1049,882794597205459076),(1050,37480832969660160073408558),(1053,2531609),(1054,1318510146938183532983522861252628),(1057,943342954769967026144683524116),(1058,84931318742799567664070676),(1062,3547447),(1063,123708548317329),(1064,103367511405016790553796627),(1065,68916520251368112685056157),(1066,14093426709),(1072,3547457),(1073,1139548160316448965),(1075,80273342496875),(1076,756685010740740136),(1078,20106967047813607870283999146502463508),(1079,15235317908),(1082,3481929),(1083,3514697),(1085,1026900988382969956),(1086,900800198816596040),(1087,266422067352974076714173375407685570973149247089852420),(1088,262470492037476332793191841836),(1089,80273342496832),(1090,1134987379439861884),(1091,8377249254085287559378848803184665),(1094,828761849185206425),(1096,1080944183911415920),(1098,963850593599782998),(1100,72845455382635813050351751),(1101,819735405523927094),(1103,3416421),(1104,1085498367650930864),(1105,3481957),(1106,84931318958998741278539844),(1108,86441664383096057816621070),(1110,3481959),(1113,107598678045244540498288645),(1114,15101288608),(1117,1035908187637710950),(1120,3481969),(1121,684627416702812184),(1122,138546586148961),(1123,1008886589873487968),(1124,810728206269186100),(1125,657604719426961424),(1126,139104395944136),(1129,113260906135695),(1130,9335097462319832539309),(1133,279804976653788186214161260582),(1134,1032518461159475436245003608084),(1135,1139543211976704148),(1136,18777130473263230519975806581998821396),(1137,732891938021772498227228360729),(1138,693273020434010430175254290440),(1142,5756032705080064180249),(1145,824242854582845504),(1151,1035946125218201747),(1163,103366404595866019574505497),(1169,1139547607204798626),(1170,1022571721747150195846537592854),(1182,12618036865012607426579),(1185,84122639171612),(1188,75264155684704446714396840),(1189,1032473428561865710277509947433),(1198,74960817064825511073480744),(1205,711649014467035166),(1211,5699983522885575808770763133231124),(1215,13134545706772720951337),(1217,14942159953224739758086),(1219,900803498021822473),(1221,968356937307963422),(1223,123709756686490),(1224,1139543211976876213),(1226,110511791440006),(1227,20106926453280817346578104861594148886),(1229,2454463747326441678224943078383636),(1231,136905372393641),(1233,2109620692288900960889202582781972),(1235,136354877857879),(1237,108202919607636519910301769),(1239,1134992872366907445),(1240,13208364209366677250121),(1242,5679292592766211999118377204523028),(1244,1026940575633997924),(1250,3434472669205577010997255577311419462680887300),(1257,2150098845719631791801134055735300),(1264,1085493419378811016),(1271,32702415023542671729326757736682542253991788879876),(1277,68915560935102388437680265),(1284,732891939054790170753278222344),(1289,1117012568181407864),(1296,108203325431501441642864647),(1301,89767022237457257977364516),(1303,8892362091551219843205),(1305,7268841412844082880644),(1307,9150409303414520447096),(1308,139103389237426),(1309,103366958002694580072947734),(1311,1026935627428962436),(1312,8560329696078257004680),(1314,623994626029900987564490457236),(1316,8560329696077853819015),(1318,8892402627798036652237),(1324,17281748935912820717348933904443293704),(1332,1022575349041176426090307444755),(1339,127558718603397),(1345,17613609726801645310645872814238875652),(1350,15089828501747556081668),(1355,119988322751631005075972102),(1357,855784546662424726),(1359,15369216133),(1363,6789217058628868055173),(1364,1040432131384615062),(1365,828761848849604741),(1366,855785096552554646),(1367,6936804533563372576901),(1368,6383316631413488566420),(1369,255044967753976253774043537433),(1370,118211594543302),(1371,3383639),(1372,1085495067505451184),(1373,12138380987250208456726),(1374,59489240650537402473281076778280206358),(1375,3383607),(1376,2547993),(1377,15973728467),(1378,123710025072775),(1379,65892360838755939798630540),(1380,57430728741755118121304213),(1381,19608019702233996458672799008914849800),(1382,19608019699756604890786126845876289553),(1383,12617996333166656643094),(1384,828761849185280148),(1385,2056340),(1386,16980476052),(1387,93694961032856553415680031),(1388,2072812),(1389,118211594150041),(1390,136351656124457),(1391,56826191963905616159858828),(1392,689133764974657566),(1393,69521425950599287018160262),(1394,1013428127551529110),(1395,115462211281029),(1396,762606125262424593148619759641),(1397,11363568183911840456729),(1398,833231906056503320),(1399,129754452688948),(1400,2089338279360887753966861708214294),(1401,833250047998459944),(1402,108203214782563847118823494),(1403,2072764),(1404,14094344345),(1405,93391917921215851992055840),(1406,16980517093),(1408,132506252460233),(1409,15100797081),(1410,833250051756556328),(1411,15101190304),(1412,16711999689),(1413,1008872294074548296),(1414,255046176938117856474140295190),(1415,2548021),(1416,945865335302799494),(1417,137455128600766),(1418,15101255888),(1419,828762948696793238),(1420,1049404690586402856),(1421,1121506268646277172),(1422,8707894651363880632489),(1423,833250047998476328),(1424,11363739315200122454036),(1425,136905372541112),(1426,1040449725517078678),(1427,14094541001),(1428,16980476092),(1429,15369576596),(1430,11437373169657520111635),(1431,72845344589573134576918664),(1433,2072749),(1434,16980517069),(1435,13758963860),(1436,812119194395110487953636663321),(1437,132506252288160),(1438,136355548766273),(1439,1135011021691650204),(1440,1134991228737126452),(1441,14027448510),(1442,1080948033208582196),(1443,103366442524819),(1444,896315842521899142),(1445,7933005284632488460420),(1446,57732960210173972947640468),(1447,14430101705),(1448,6789217058628868120709),(1449,1761428),(1450,59156893081820205970799290523020591109),(1451,125907571744921),(1452,9335137996365948010660),(1453,105015844151461),(1454,3416373),(1455,1116972980930379896),(1456,833250050884157480),(1457,1121528808567537688),(1459,112713432014995),(1460,16980025501),(1461,105015642783906),(1462,136904768397481),(1463,725165861937872960),(1465,16711983305),(1466,123709957595289),(1467,3383655),(1468,2941285),(1469,950360688727212182),(1470,107900983300638041969311782),(1472,123709018071193),(1473,8264974595073636040744),(1474,8892402627796627202245),(1475,101166009729078),(1476,123709488251030),(1477,14899929238),(1478,93996048654502607250948104),(1479,1121498015665127448),(1480,10957636226550998532116),(1481,1139548160786202828),(1482,89765140462371964467937312),(1483,123709018071185),(1484,1044961022799585444),(1485,711652310518341665),(1486,16980492510),(1488,8412661165696912359556),(1489,76171182117838041390874820),(1490,1139514621721690274),(1491,6789226077374270161046),(1492,93091568025198314727579684),(1493,828762948898160788),(1494,11437445230550093045801),(1495,93696104744503220824875046),(1496,62871706505693199774892168),(1498,122060489285782),(1499,1126024165750956215),(1500,3514711),(1502,732891939054749636707565772838),(1503,732894659137843769623208861734),(1505,75262642718388286111776792),(1506,1139534965237235890),(1507,107598124629397786098835497),(1509,1085498367650955437),(1510,118780688348240916122845190),(1511,76171219038349435975893196),(1512,138000387637410),(1514,4503148070659668846165739286274198),(1515,138554572218465),(1516,7895918079571503816727),(1517,846777897297813668),(1518,70126220951326327857029282),(1519,1121496924677243028),(1520,812120101089475198925517692953),(1522,851279847053607069),(1523,1139532766213562525),(1524,120410617405597),(1525,93392766444406249623814152),(1526,2924873),(1527,89464680070542517336350758),(1528,1080989268317249641),(1529,136353804632183),(1530,41209800268507254536176189480006353016),(1533,1121499673590669476),(1534,756683907134595081),(1535,1121500773102297238),(1537,85768416796697),(1538,465545827166514644037136952800634645184599),(1539,100066832883737),(1540,84630304899105563357683734),(1541,93694961046367352297668639),(1542,16980492478),(1543,76471568677631003926429846),(1544,84931318724783519685705748),(1546,93696104703966975753502742),(1547,99139185621925386462478344),(1549,1044961022799282309),(1550,103367511405016790554009622),(1551,136904768413877),(1552,103367511535621730644574230),(1553,693273020434118520414937350149),(1554,732891031327367257607480066056),(1556,7379409246058533036055),(1557,72845455256526777146785932),(1559,1135007168165584950),(1560,14094467093),(1561,732891031327367257607480066073),(1562,137454121574547),(1563,130856783405215),(1564,1071984270167023814),(1565,13208332683068834390054),(1567,9297807599670038765609),(1568,93696104744499372399837215),(1569,124258908332187),(1570,139104328908821),(1571,702630265642000437),(1572,136904768397465),(1573,76169374120719644240347284),(1574,93998262389909286474366996),(1575,1080987064260624449),(1576,565269),(1578,19275996696640531701629421660118761508),(1579,14430011540),(1580,1044962122310688903),(1581,484613268126281031740829471401933483089956),(1582,139104328908948),(1583,732894658104826098746225115161),(1584,2039865),(1585,963859941059395735),(1588,8301940165559205372040),(1589,2150128559605231334346751075393563),(1591,1085491220154261664),(1592,963857191877664901),(1593,6936754982421794029713),(1594,1032474637598514405937420509204),(1595,1013428127752904902),(1596,123709756727494),(1597,118210789040275),(1598,14430027926),(1599,900799093062967305),(1600,137454054523039),(1601,136904567234744),(1602,7626809993203583535348545699192873),(1603,100063611658294),(1604,896317493198864519),(1605,136355548995704),(1607,132506251952273),(1609,1117016416337526904),(1610,131944684003345),(1611,828754151395762311),(1612,9224421497627167219846),(1613,123708817088672),(1614,886468435123296014099766763527),(1616,132506252402889),(1617,1085491220154278048),(1618,1085491219684516000),(1619,569509848836932697064733999257),(1621,1071983720074371111),(1622,93997782959210404992327709),(1623,9187487456185803374688),(1624,846777897163571353),(1625,8523251547150365376687),(1626,69291141344005636432722367122680127508),(1628,107601666485341776270606372),(1629,1139511873076871343),(1630,1139548160853319868),(1631,139103321907359),(1632,8855401035659521876039),(1633,115461875736729),(1634,103367511418528140332621849),(1635,139104395829449),(1636,1071983718196297894),(1637,37054623964360422112536636686571438088),(1638,9335178533160573739168),(1639,123709488152726),(1640,1080989266169765993),(1641,8523224525002509566087),(1642,9334903782793958301858),(1643,8449437547608159715461),(1644,824258249356419222),(1645,9298239956233342033961),(1646,8892371098750474584199),(1647,6494006103054195196039),(1648,1117002664724062233),(1649,1080943079701487657),(1650,6789226075725002719382),(1651,9297978754048064987190),(1652,1085489568739066018),(1653,9298194926832661831741),(1654,9298059818841827450941),(1655,138554572218433),(1656,1080973873006977129),(1657,8892344063958369771656),(1658,8892371097099261198495),(1659,9297978755151536250903),(1660,1130533264211607716),(1661,999894786331918495),(1662,125355601207437),(1663,8486403092793753395252),(1664,1139510223205400738),(1665,1139532763999158430),(1666,7626809987158954437275400899592257),(1667,65969876167093161339265914265216925700),(1668,6789217068525546537093),(1669,8892402623947866505385),(1670,693273021577870709375000322056),(1671,138553766912117),(1672,132506252460239),(1673,16175079631),(1674,950367834143244420),(1675,16980476100),(1676,7379517371482253041727),(1677,125356406153333),(1678,9335178533161177743570),(1679,139104328909010),(1681,9298185943824139755625),(1683,287228385649131817761157406740),(1684,6789226075723727536263),(1685,1085494518957400233),(1686,3732416506929978754610264835981447),(1688,846777897163571333),(1689,1747438441694011396),(1690,2150190453584585897409895756611588),(1691,16980361406),(1692,693273021061321334668216442902),(1693,9150670547930928717944),(1694,1126021966526472382),(1695,16778125407),(1697,11437373172956122243091),(1698,93696104730989123407650835),(1699,1117018059497611305),(1700,139102650876063),(1701,9150589481488167305336),(1702,465557787926222720482502222486873475063830),(1703,1035953272043544681),(1704,725166955476254736),(1705,14094344349),(1706,70126147096801536703266948),(1707,886400735277397602011667947561),(1708,16980254925),(1709,118211594543305),(1710,14094344325),(1711,2804229396311583113222),(1712,549955457943075926825608593813626308378665),(1714,107599010100150317097787465),(1715,119860593524800),(1716,131957436235919),(1719,3813588059840100953665745196412329075820142596),(1720,8892375602350102446216),(1722,9150553421901131186296),(1723,262463237744553761983627837444),(1724,1139522868192993376),(1726,8412679160296561352741),(1727,139104396042462),(1728,122060220588191),(1729,14429888669),(1730,6957158679337665959704388629356582),(1731,767558489734897463724165423142),(1733,20106967047813607907177487843408920596),(1734,20106967047813607907177487843408920584),(1735,139104396042430),(1736,1085495069048963248),(1737,107598678076773038438522948),(1738,68627683121560512525266279196591964182),(1739,1135012121739755550),(1740,812120101089506725772310945817),(1741,812120101421584151194838286344),(1742,16711590041),(1743,8523251546600273993878),(1746,732891939054749633958316810245),(1747,9297974246605583335548),(1749,84930876002923001273434120),(1750,17281748935912820717339922856696512520),(1751,17281748935912820717339926705188536328),(1752,116009349464196),(1753,1085495069048881318),(1754,93091014604860055328464916),(1755,16912425057),(1757,139104395993295),(1758,139104395911375),(1759,139104395632813),(1760,1648379043718479911),(1761,65894390187793823386845316),(1764,981902380337037398),(1765,4219251282054889266484086431613062),(1766,968389382095954055),(1767,136347831435361),(1768,17281748995341499385625023305551626248),(1769,8191169588436832968758),(1770,2056388),(1771,812120101569158100485777981445),(1772,732891939128536614101445804040),(1773,1130534363924848806),(1774,8412697195593711812805),(1775,16711606453),(1777,16711606425),(1779,1071984270166966470),(1780,2941239),(1781,1785005566613209172068741805162504),(1782,17281282455350844531259953460212400136),(1783,299616552193145467007030992916),(1784,1761476),(1785,16712081639),(1786,2039913),(1787,103366442524835),(1788,1761301),(1790,1135017063770292289),(1791,127008492732591),(1792,108202698242201285109932073),(1793,99515802632220),(1794,4624854909797813294788254985568404),(1795,1080983771162443888),(1796,103915929854108),(1797,8560226109437932347527),(1798,626461136084909589234153734276),(1800,115461875736723),(1802,138554572021825),(1803,131949784735808),(1804,16913399905),(1805,1080995317645164735),(1806,1139542662556926158),(1807,11437661403332273954854),(1808,999917328266616967),(1809,8523395679379461947524),(1810,1031427681043259561),(1811,7564011834922329342097),(1812,262474118076966323544475885574),(1813,1135024760351801409),(1814,1080981564823355457),(1815,75262642858011976906588310),(1816,72845455265533977341075596),(1818,6789217068525882196125),(1819,1067478469435760772),(1820,68916557090809215412502669),(1821,139104328909004),(1822,60819442201985711515046592591381970990),(1823,74961850249151015686406264),(1824,93695551342177711003418671),(1825,9224444015624163000482),(1826,1765472634030112814),(1827,123709488029849),(1828,14698602694),(1829,16912425073),(1830,1076486768202145926),(1831,1076488417469587590),(1832,981886983952621719),(1833,828750302635163781),(1834,1013423729102028959),(1835,108202919607636518030991401),(1836,137451705589927),(1837,1035950524204638342),(1840,13490135173),(1841,139105000104165),(1842,63778253305456582278062212),(1843,115461875736709),(1844,123156577591336),(1845,828750302635262087),(1846,68915560935102388437680260),(1847,8892375604550803300525),(1849,1085497268072390820),(1850,1134999471584190504),(1851,824256599485046934),(1852,52896666541324006669254792),(1853,68915449876284992362192921),(1854,8449437547608159789189),(1857,11437373172956055117849),(1858,2231322579063310946033274303594518),(1859,139104328908979),(1861,1720389),(1862,15369650377),(1863,122058542817455),(1864,1035925232349929606),(1865,124523196739434889154707464),(1866,131956428709953),(1867,118210789040263),(1868,107598678099293235598630948),(1869,123709957988553),(1870,76167972019532010070442038),(1871,732891939054749636707565772808),(1872,1135043453593198657),(1875,14094508165),(1876,1720453),(1877,9187564047624830509190),(1878,132506251894929),(1879,138555110064248),(1880,693273021577830175329086578713),(1883,828750302635253896),(1884,9297920205609078169724),(1885,93695551328666361425813529),(1886,1013431974365438101),(1887,132506050871471),(1888,13490167941),(1889,72241878047169870420320452),(1890,136902687924377),(1892,8191210140077751648279),(1893,1085491220153893009),(1894,136905372278937),(1895,1026936177453236356),(1896,137455128600798),(1897,1121496924677243037),(1898,11437508280944943357974),(1899,14429708441),(1900,981897982155882520),(1901,130856984895678),(1902,132506252337342),(1903,99516138307731),(1904,123709219651743),(1905,139104396026044),(1906,1013429776953188487),(1907,1080990362527146057),(1908,1040455772629680294),(1909,125908175888532),(1910,130856984756383),(1911,132505044238495),(1912,14899929286),(1913,1139541559890772130),(1914,113643491687322916674248729),(1915,67963718123630520544414784668303507460),(1916,139104395583647),(1917,693273020434019437374643249160),(1918,2924853),(1919,122060220809351),(1920,1035949974515990728),(1921,9187325324955051303060),(1922,16712081609),(1923,20273120547284908781218140492195577876),(1924,93696104730988573517668377),(1926,15101198431),(1927,1022566885453503855081363529753),(1928,15100272721),(1929,139104932896916),(1930,1139548157497426082),(1931,108207678930658481849253958),(1932,16711999717),(1933,15235391689),(1935,2109620680803662948188856632287240),(1936,70126220951341722898841734),(1939,15100870713),(1941,9335137999112780685444),(1942,1080963424491937820),(1943,9335169521010496217208),(1944,828761849185247365),(1945,933433389199257004003780124697),(1946,8560320698774741164228),(1947,1761413),(1948,855785096552554662),(1949,53803323994527478711566364),(1950,1080930435384918046),(1951,70124486754712069675851909),(1952,1085491218744598681),(1953,100617462030469),(1954,103371385356380809277882390),(1955,16980590653),(1956,2150190453584401461496005454520324),(1957,693273020434064477219409002513),(1958,72846082459332233862955144),(1959,16845930644),(1960,137454054465695),(1961,132506251944081),(1962,732891938021731965830582009881),(1963,139103322169534),(1964,1035941177416278183),(1967,950360688592978068),(1968,130856783372447),(1969,1085494518890291359),(1970,93091014622876103306788905),(1971,1139463486578278430),(1972,101167352012950),(1973,732891937394506634678811959313),(1974,762601591975068479025706147860),(1975,93091014645394101443600404),(1976,684615316571127832),(1977,8264573720276410548248),(1978,8892375602350102462660),(1980,93091014645394101443641389),(1981,8560329705973257527431),(1982,9297992278594801811480),(1983,824258248752439446),(1985,132506655170758),(1986,9335079376994097872926),(1987,1085491218744582297),(1988,1139541559890772032),(1989,105015642783808),(1990,1139536614705201206),(1991,1035923583082487951),(1992,981897982156013608),(1993,9335183037310225391812),(1994,139103724880047),(1995,1139532763662958656),(1996,1085497268072390852),(1997,89617714692196),(1998,9297875169613139968124),(1999,1013432525396541492),(2001,6678424000340991131676),(2002,14905446628856175190060),(2003,981897982156128310),(2004,68010268527434718746427408),(2005,1135026966690889852),(2006,9298172442926567202940),(2007,1035947774888738918),(2008,1085494517078237350),(2009,8892344063958235553945),(2010,981897982156111924),(2012,132506050748575),(2013,107598678076772488547999780),(2014,1139532763663589534),(2015,1126021964915638336),(2016,14905446628856040955950),(2017,6198808639032118452264),(2018,8892344063958369771673),(2022,101167217795220),(2023,130856783306911),(2024,14899724399),(2025,7896035226495378243736),(2026,5608458752490387791896),(2027,1139537711599992989),(2028,1085469776657326242),(2031,1013398437112578076),(2032,8301791506080041599006),(2033,1126026365042745478),(2034,9335061427474694389918),(2037,1139548156826337442),(2038,6678405983748827086872),(2039,139105000005837),(2040,8264965591174996852832),(2041,8302039248048468779060),(2043,1139548157497499810),(2044,8301958181607116439685),(2046,57732997103667068974366868),(2049,8892375605650314879142),(2050,75868987583445777339760802),(2052,9150598493085333971064),(2053,9335133490567028408479),(2055,1139536611148849264),(2056,108203030288100962167349295),(2058,139103724880079),(2059,1117016417612955768),(2060,9298280510623241216065),(2062,74961961118777638483173496),(2063,20273120547284908781218140492195332115),(2064,19275591006344895256750301366733406227),(2065,60150848751903525773131908),(2066,9297983259302731743356),(2067,596757225119557095734436561030),(2068,74962293160180313788874872),(2069,132506252320928),(2070,9150598493085468557432),(2071,693273021577870709375000322068),(2072,126456051982423),(2076,139103724495007),(2077,9335169519909373976696),(2078,9335083949318907117727),(2080,136904701305001),(2081,716156463525953600),(2082,1121522757897994264),(2083,16711606441),(2087,1121528814003601508),(2088,9187527987482803634230),(2089,16980238526),(2091,92362802372633),(2094,626470203877201505787961016374),(2095,1139543208554152093),(2097,9150296695277598482455),(2098,981897982156275784),(2100,11363739317949035880468),(2101,860283197883433119),(2103,123709756276895),(2104,9335137972723360481437),(2106,626432722527655416881438072852),(2107,3874101184638529718682525918035988),(2110,8264843959344669401113),(2111,1794196),(2112,1121528258879160374),(2115,549947482372259778042607226537179384807430),(2116,1139542662556663982),(2117,123709018464415),(2118,123708951306399),(2119,17281748958198159534392938140816015377),(2120,1004414880512729160),(2121,693273021577830168732083888135),(2124,1139548160786202833),(2125,68009751991577410062631048),(2126,123709018054809),(2127,860291444757594268),(2128,762606125262424593148619890729),(2129,76473708707133877044609144),(2130,127008492904655),(2131,9335137987016877424799),(2132,1139548160182173858),(2133,8781695141208057848015),(2134,1080990361453142057),(2136,11400551742402673942569),(2137,8621046651157975999391358970568708),(2139,124521757776292553240739872),(2140,69121965406459675224003245069211983910),(2141,18278994567678179608431527191204118550),(2142,1130507972356915350),(2144,9335137992514435563679),(2145,732894659211630743168798212132),(2146,693273020766173422891324063764),(2147,67103463518288104782012566),(2148,762606125114837128110189740037),(2149,702645111263600673),(2154,626470203913932851153045012636),(2155,9335092954869431443618),(2156,1080956277666685031),(2158,65894058146376852752597022),(2159,132506722295971),(2160,8855473093254163800136),(2161,1085494517279514744),(2162,419245490366227134823456305071734728589318),(2163,76472970819287802957799449),(2164,76472859882098938809163801),(2165,76472859936142135142916121),(2166,810740302104502329),(2167,1040423880952971304),(2168,1117008719890710648),(2169,1286291),(2170,1032478566755002106071914717204),(2171,846764701413154949),(2172,860289795288826018),(2174,9335183041156771029112),(2175,262463237855265752723526688774),(2176,1139537714418565279),(2177,8560302670631463428232),(2178,9150292207624044707960),(2179,130869946467817217038032916),(2180,1085491220153868433),(2181,732891937726584056802602786824),(2182,125908712800453),(2183,8412697195593711812756),(2184,136343267483673),(2186,103370942634526338850676758),(2187,812120101089511231571163136008),(2188,139104328687764),(2189,9335092955966929109020),(2191,1008928926440464542),(2192,851279297163526299),(2193,76472823195853349862162590),(2194,1008890439170834528),(2195,62870046294216368882516103),(2198,14631420108),(2199,1085491219885859022),(2200,139104395993248),(2201,59156893081821415007425472583243833385),(2203,1605653),(2204,8458527407222744183565357043490852),(2205,93091014622876103441031209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfcc072828d1f69 0x2cd457b88df0b9e 0x17b459d8b0103ae 0x3432146c5a1024e) (w 0x27f47d487fd00de 0x6bc46c896513ee 0x105c3b88fb920e2 0x3b441f28d4f0566)) (q (w 0x1c1c2b085cf131e 0x1e142d08d1b0eca 0x44a0d7cb3315ee 0x2c887801520e2) (w 0xedc4ee45ed9f4e 0x6bc2f646bb8762 0x1aec0ad8b3515ee 0x6cc01d41af8962))) (q (q (w 0x2cd457b88df0b9e 0xa340d78b3b1602 0xee1da84b102b6 0x66c00380ff1741) (w 0x230a0d7c561131e 0x19dc072896b1bde 0x4400a81090eb2 0x26e4832800b221e)) (q (w 0x2cd486081af1ace 0x36fc68082af16d2 0x6bc37d8d0a835f 0xed46df8d010632) (w 0x3aa4767403b8076 0xee6dd803a835f 0xa3659a88cd1425 0xa321dac4831d09)))) (q (q (q (w 0xa3602082070076 0x43f43cd86d72059 0x81c01d828d1602 0xee1038dbb0082) (w 0x10401d900f0425 0xcdc6bb403b8e0e 0xddc5968c9d2022 0x8c44268ab716ee)) (q (w 0x1dc43f188d9119e 0x18141d187590eca 0x49c119404184b2 0x84e892856e840f) (w 0x29ec119ce951431 0x102146c03b004a 0xa040b44041824e 0x3e2409081d90dd6))) (q (q (w 0x27548998a848963 0x27048998a1a8bdb 0x1fa444f85ed0f8a 0x1d6c3b888d911a2) (w 0x2d1462e45ed99a2 0x362c5968d5e8e47 0x213409382590862 0x233c5bb8a2111b2)) (q (w 0x1e263b287590ee2 0x3bcc68686eb0501 0x18443c48a0b1e7a 0x1ff44d986050fc6) (w 0x2ddc468889f11b2 0x1d943ac8771119e 0x145621085148503 0x1ebc2df81211416))))) (q (q (q (q (w 0x1c047ca89791de6 0x7b41408a8f2202 0x34047968723126a 0x27544d98a23150a) (w 0x13bc6688b3313e2 0xfcc2f687851726 0x3c9c56c86c315ee 0xa0601d8765051a)) (q (w 0x3d9a308c10918b9 0x8ac02089f70962 0x1ff45088a1f1d32 0x2ddc468889f11b2) (w 0x1d943ac8771119e 0x48428a89f68083 0x16fc4b38f890f5e 0x28747cb91010e02))) (q (q (w 0x104c30889210082 0x263450d89dd1a02 0x17b414087c51382 0x2ccc3c28f270eca) (w 0x2bdc1f98ad90d86 0x9401d828d19a2 0x133c24d845a8083 0x296c140c10702ea)) (q (w 0x2852209c563126a 0x104c3e289210502 0x105c84f90890562 0xa062b181b31c12) (w 0x1844209c5691241 0x180c62e856d0502 0x13fc02085a10b3a 0x1e1401d8b932132)))) (q (q (q (w 0xa345998af715b2 0xa0612c82068083 0x263c57c82012241 0x359a100caf70ac2) (w 0x81a258ce070f8a 0x2a3c28ac2590906 0x24d452d82b31f2a 0x3c9c4ea89b320ba)) (q (w 0x3efc14089f68ad3 0xacc7ca8a1d0906 0x27044c68921142a 0x3c9c3b285690f8a) (w 0x33c425885cf0f0a 0x80474683e505e6 0x1b742588561131e 0x2b6457b8b330082))) (q (q (w 0x18c2140c28d0076 0x3e3454789f10b42 0x15a63b289d5126a 0x2d0c5618af9213d) (w 0x2c1c2fc82090a36 0x2b0c74645ed8bb2 0x2e9410387031982 0x15a42d090d904b2)) (q (w 0x26cc49a8f8d151e 0x3c9c3b2857713aa 0x2ccc2f685d9202a 0x3a3450a456995ee) (w 0x81c37584831586 0x9642d0812706d6 0x270449089f70cca 0x15a43e28fbf143a)))))) (q (q (q (q (q (w 0x2ccc2ec90150bda 0x1d9401d878515ee 0x104140828d1e4e 0xa0677390e08083) (w 0x435413783290525 0x8340bb8e09049e 0x41c07c817508b6 0x317468f86030206)) (q (w 0x42645998af71702 0x349c4c2424f8f0a 0xda4127895f131a 0x2e043088af707e6) (w 0x317407287852132 0xe245c3824e84df 0x5b40bb826f213e 0x31743018d1b0206))) (q (q (w 0x2ccc57b86111d0e 0x34da127c7852132 0x3942b985571e8a 0x3a0c834842104df) (w 0x213409385a10eca 0x233c55b88d90fd2 0x27743e289f08653 0x1d9468d87710652)) (q (w 0x2e4c27f8af707e6 0xe942d08ad90f0a 0xa34020824f0826 0x31146c5436b8076) (w 0x2a144ab875903da 0x49c2d087651446 0x402c4b34569874a 0x3946c5886d03ae)))) (q (q (q (w 0x286c4a3875918ba 0x18c65b485a10eca 0x2da431887c50ad1 0x104c09383a506d6) (w 0xec1468041049e 0x4841378dee86d7 0x288c5058f3d16d6 0x1e145c984ff1666)) (q (w 0x233c55b836b15b2 0x1d9435d8d1b0ee2 0x10412784130b42 0x2772137c03b051a) (w 0x155c2b980e51336 0x4842df8585159e 0x1d944fb8f671f7e 0x15a62d08b330f0a))) (q (q (w 0x15a43e289b304dd 0x346c3b888cf156e 0xfcc3b280250d76 0x1e145c984ff15ee) (w 0x93c20985a115b2 0xdac01d828d0082 0x15a61dd8cd484df 0x18c64fb87c51415)) (q (w 0xeec65f8fd30ad1 0x93c1b5826f0c62 0xec57b80410aee 0x2f9c681424f851a) (w 0x15844c783e50b9e 0x10847e8426f95ee 0x233c799892506d7 0xdac4d54569824e))))) (q (q (q (q (w 0x222c42688ad1daa 0x1cbc3988917111e 0x33041b5c5690ee2 0x1d942bb8a5b151e) (w 0xdaa332c3a5024e 0x1d947cb8a150906 0x19921b5c3a5024e 0xdac3e289b321ae)) (q (w 0x173c1b4826f082e 0x104c57b898f07ca 0x8042b08e8d05e6 0x2b6412786dd0962) (w 0x9be146803b1666 0x18c435dc7c51f7d 0x12c42e7826f20ba 0x93c36e8b330f0a))) (q (q (w 0x9be146803b15b2 0x199477a846f0651 0x1c8e2d0876513e2 0x15a423784831429) (w 0x277450e8ef50652 0xfcc3b287230f8a 0x16842ec9015049e 0x9bc2f68413074a)) (q (w 0xec1468b3315ee 0x19943e2836a8653 0x104c2d090150652 0x3a6c5998af70bda) (w 0xa34137803b0bb2 0x18c435d8f8c8653 0x93c13785d90652 0xa3401d8b330f0a)))) (q (q (q (w 0x1f40438db0849f 0x19c427f84d51a3e 0x1e145c98bf12132 0x12c2137c65b15b2) (w 0xa02194c5d90b9e 0x2f721b5d0151d36 0xa04303818907ca 0x12c42b0898f1d1a)) (q (w 0x9bc36e832906d6 0x2bdc599824f0cb6 0xec020878515b2 0x31146934041851a) (w 0x2bdc1f985dd12f6 0x340a0c4ca870ec2 0x93e57b81ff081a 0x17fc127909f0f61))) (q (q (w 0x2bdc59989f30312 0xec0209099144a 0x6261b4828d0f0a 0x62c3a187dd1ac1) (w 0x302c6a18da5007e 0x22a40e08ed506ea 0x201455f889f103e 0x112c42b885910b6)) (q (w 0xe740f6876d061a 0x2fd201fc429024e 0xd641ae808b062e 0x326c62e820f0222) (w 0x18445b487851726 0x93e4db8af7174a 0x3c3c3fa8c452189 0xfc4eb824f19c2))))))) (q (q (q (q (q (q (w 0x5540cf84291dbe 0x15dc2df85dd12f6 0x1b0c5508a99148e 0x2e4c2718a8707e6) (w 0x102c1b48ad90f0a 0x26dc57b8ba505b2 0x28941ce8b6912b2 0x17e43088937024e)) (q (w 0xec84c80410312 0x2b2201fc28d0f0a 0x3a1c62e860302da 0x2efa0c4c7852132) (w 0x32d41c3881d04a2 0x256420b80ef07c6 0xc344f99111150e 0x1d4c618419f944a))) (q (q (w 0x1b845488cbb20ea 0xf540cf8f2f081a 0x2b6427f8af713ae 0x1d8459989b716d6) (w 0x27cc49b9111150e 0x93e0698112833f 0x9b46078c5d18e2 0x2dac2bb8e092112)) (q (w 0xed2137cb33136e 0x4462140ca5d19c2 0x18141408c9b0366 0x1bac57b8f2f1522) (w 0x2dac3d885bf1de6 0x4843c28b33136e 0x67a140ccbf12f6 0x2e4c57b8aa104de)))) (q (q (q (w 0x2dac0c48cbf0f0a 0x31720cfcb33136e 0x67c66a826f86b2 0x2dac0c489370502) (w 0x2e4c543803f141a 0x1e1402089b70076 0xfe1468b3315ee 0x2bdc10085ed1425)) (q (w 0x82c64941899666 0x215c2258311121e 0x10a40f186cf157e 0xcc4851903b12f6) (w 0xfcc01d8aa113e6 0x24dc512839d15ee 0x2b6401f86dd0312 0x43c20c4c041051a))) (q (q (w 0x340a0cfce8d1d36 0xda40c4840b207a 0x1b7480b8af7136e 0x1041468ad9007e) (w 0x28345b58d368313 0xfc36e90170312 0x2ccc56c8041136e 0x158c4ae403f851a)) (q (w 0x297459384d5203a 0x351c27f867313ae 0x2a845c99099150e 0x42a454841898cb6) (w 0x405c0cf8a5d0cce 0x2b6401f81890dba 0x2a844db828d0f0a 0x17e201dc03b0082))))) (q (q (q (q (w 0x3134741403f8a82 0x279c3b087828083 0x6263c2879f07e6 0x67e78787f51a19) (w 0x340c2cf80730b7e 0x6246ce840b1256 0x2e4c1bd89710852 0xda453887850f3e)) (q (w 0xa0650c89cb0736 0xa3622288b10861 0xea16cc25914e5 0x4aa140c0250502) (w 0x3a40788bb90b7e 0x1d84693884b1a06 0xfcc2148ad7081a 0x1e7c4b883e913ce))) (q (q (w 0x1e141bd8b6d11d2 0x1dbc2bb87910f96 0xe743b683691462 0x1c1c2cf80251432) (w 0x24ac538803b0d4a 0x294401d82810396 0x248c0c4412b804a 0x378c49583b31342)) (q (w 0x28044cf89cb1432 0x29c401d8e3b0256 0x62659a812b804a 0xa2c89380711209) (w 0x2374693881d12e2 0x5e40bb8761045e 0x31744f380e5224a 0x42645388d9d0eee)))) (q (q (q (w 0xe6c53c830d0f0a 0x447c5ce41799396 0x279c68087012072 0x49c4048a731e3e) (w 0x5e4495859f00e6 0x29c44d085770736 0xfcc56c85031666 0x29e44e5830d15ee)) (q (w 0x2d7444f8c5a82f3 0x1d84117828b103a 0x24ac4f390ed00e6 0x5e45008de31246) (w 0x29c44d089cb061a 0xfcc56c86c314f2 0x5ec88f417995ee 0x181424183ef0b7e))) (q (q (w 0x1e1426f85770c5e 0x3bc4bb816482f7 0xa06093839d03da 0x254488d840d2245) (w 0xf2414089e68623 0x5ec539877d0622 0x26842bb8369024e 0xa062cf8af71432)) (q (w 0x38bc539811502f5 0xa045008b6b2082 0x5e40e5892b0b3e 0x286409581891666) (w 0x29c452889a10076 0x30444da412b804a 0x5ee0128a1882f3 0x7b41d9822f0cfd)))))) (q (q (q (q (q (w 0xec1eb812a8313 0x1b7410887cc8503 0x1e144d0879b087e 0x40c2fa879a8423) (w 0x8444b8874712a2 0x1e146f187731402 0xf3c4048cae8423 0x167c4e58369024e)) (q (w 0x120c53943119256 0x78c25d87391fae 0x25c42df85610242 0x2dac6bc8d371fca) (w 0x1e7c3cd8b330dba 0x167c3c289a10aee 0x24ac03983111402 0x182c4f3880d0422))) (q (q (w 0x84653c89cb061a 0x194c46a87011a01 0x94453986870c0e 0x1cc09381571012) (w 0x280460381ed0b3e 0x36746ef89511256 0x26844e5821116d2 0x5ec095802514a2)) (q (w 0x4ac2f8803b0502 0x3c1453c412b8076 0x279c0ef86f702af 0x378c6ce89cb1402) (w 0x2c8c53c417b9d8a 0xecc4f383cf0dee 0xda450c892b1396 0x1e14137879e8423)))) (q (q (q (w 0x2afc1f990b684df 0x3c1413787768503 0x29cc3b4817b0422 0xec0958a711612) (w 0x3bf48724211804a 0xfcc36180e51d32 0x1d843cf879b18ba 0x1c2412a825b0f0a)) (q (w 0x279c53c822f061a 0x8445008ddf1e0a 0x29d451889cb0766 0x1da40bd892b1432) (w 0x4ac5388b0914e6 0x1dca0bdc0250076 0x4ac0bd82118d52 0xec0958b730076))) (q (q (w 0x10c2095c03b1bea 0x277450a80af1156 0x1dbc3bb8aed0722 0x24846f189f682f7) (w 0x28742ae817a84df 0x33320bdc26f1be6 0x31743bb81770f0a 0x5ee0bd89210623)) (q (w 0x2ce218bc74b035d 0x120c49e82df179a 0x2074439888911ce 0x37cc05787cf143a) (w 0x1dbc01287910e0e 0x284401d87770722 0x204a194c59f045e 0x1ab462e862f01ca))))) (q (q (q (q (w 0x28541e783690652 0xe4401289c113ba 0x5ec0ad87770ee6 0x37520bdc03b0256) (w 0xca63d1879f1c6e 0x31741aec3590222 0x1ddc0bd855d06d7 0xc2c3a3417b8076)) (q (w 0x5dc6dd83d0876b 0x1ddc1b483cf2262 0x5dc4c488de87c7 0xfa63bb91311bc6) (w 0x2b62205c91911bd 0x3d1c1a4440d8e2a 0x6bc453874b0fd2 0x1d8436186d71f76))) (q (q (w 0x228c4bf4413845e 0x11162b6883f08be 0x1e6c1f9874b21ca 0x102c07284130f46) (w 0x22ac61d825504b6 0x246c4988927015e 0xf8c5c7904507d2 0x4ac3bb83911be6)) (q (w 0xf8e0e2817b0076 0x158c1c78c710225 0x3f5c880825116d6 0x2efc1f4cb331a3e) (w 0x24d446e830d103a 0x246c48c83cf123a 0x3a1c62e831101ca 0xe442bb83e30d5a)))) (q (q (q (w 0xec09587770ee6 0x260420643e382f6 0x23f44858d348817 0xa1c19983350616) (w 0x261c1a58a090516 0x148c45380c50fd2 0x64015803107e6 0x38dc3cf85f91f76)) (q (w 0x1d2c29d86c30e3e 0x15bc1e88ad50aea 0x207411787610ee6 0x663bb8391015e) (w 0xfcc3a584450691 0x39420987a30f36 0xe44205822f0032 0x1ddc0ad83cf0ee6))) (q (q (w 0x7fc64789088033 0x343414589750616 0x6243fb881d12aa 0x167c039822f015e) (w 0xe4400c8a55139e 0x17e200ccdf30eee 0x155c29d845f1996 0x1da42b783d10aea)) (q (w 0x644c2840c8063 0xf8c0ad83cf0ee6 0xec095877702f6 0x34dc2df85ba8033) (w 0x3f845b58f470242 0x43a42cf87851666 0x1dbc3c8898121de 0xec09587770722)))))))) (q (q (q (q (q (q (q (w 0x261c14540af86d2 0x9c6e5440b8c96 0x38240898327000a 0x137c30182050416) (w 0x2e4c84c82d30a06 0x1d2c2b1879f0f36 0x102a013cc5d1a3e 0x2bc11788dd103a)) (q (w 0x56c01d87770722 0x167c1f488e0815f 0x27c44f190eb0c96 0x9c0578985137a) (w 0x1ab47438c5d01ca 0xf8c0ad83cf0032 0x1ddc3b983910aee 0x660bd803b0256))) (q (q (w 0x312057c53b2115 0x17e4107802b0a46 0x2bc38f8e370fe6 0x2b542ba853b160e) (w 0x31740bdcdbf07a2 0x645b48d9d06ba 0xec09587770ee6 0x241c1da89528033)) (q (w 0x8341048a0312e6 0xf468988de30406 0x15b42df855707cd 0x12f4294845f0bf2) (w 0x1fe455b88751b32 0xc4072816b0fea 0x24b4873859f00e6 0xe444f48a1b07a2)))) (q (q (q (w 0x1ddc3b9904f0906 0xd740bd403194a6 0x1dcc0188b691b3a 0x180a018c9cd0eee) (w 0x1e147eb9099041e 0x9c1b48f85037a 0x3174188835d079e 0x644d280310d5a)) (q (w 0x4ac3bb8773004a 0x356418b40198076 0x6cc86a4025a132 0x17e43018af70bba) (w 0x1a943498c5d004a 0x1dcc00c90470792 0x6601d812b0eee 0x17f457b85dd21a9))) (q (q (w 0x1ddc6f1810302ee 0x6478983d71e32 0x2052013c03b0256 0x3752018c78710c6) (w 0x5ee3d1879f0c42 0xc46886870b1a2d 0x441e8c4ed08b5 0x43cc54f874b1fde)) (q (w 0xc4688683110ada 0x17642fc851b1739 0x9c3b980310622 0x9e01d812b0032) (w 0x9a1f1c17b0ee5 0x6478983e306b2 0x295200cc03b0eee 0x9e8568a5b0cd2))))) (q (q (q (q (w 0x288c50a86671439 0xec6fa801887d3 0x2e4c2648dd48033 0x4222209cc9b0c06) (w 0x2ccc0d9909f1c12 0x1dcc2098b0915ee 0x4ac00c8f0518ba 0x31410744458076)) (q (w 0x4484684b18a46 0xb2c16a85f908ae 0x1b9426484cb054e 0x1d2c3c38b270ada) (w 0xd6408887a30f3e 0x5dc2228b6901fe 0x31743bb87730826 0xec09580191e0a))) (q (q (w 0x6601d801916e6 0x145201dc7451475 0x3532095c59f0eda 0x195c55f8ab708fa) (w 0x37ac0b482510fea 0x3402165c1270eda 0x19bc09544139b7e 0x2adc2df85828257)) (q (w 0x111609388cf0ad2 0x77e33a81df0ded 0x41aa25dd0b1095d 0xd12264ceef0fca) (w 0x1c488543458b32 0x399228ac2270997 0x39842b7817d0ac6 0x4dc09884568abb)))) (q (q (q (w 0x1576730855d0aea 0x160218dc31b0565 0x1e7a228c45108a6 0x37dc4c244539baa) (w 0x16663818fce8ad3 0x6ea2fac6eb1361 0x2a32308c8531c72 0x19c611463180ce)) (q (w 0x19963e888648caf 0x1352333c47f10fd 0x19c6237808d0d42 0x19ce35a89b11515) (w 0x30ec41482e11c89 0x1112339c6731362 0x3a43ef46bb8906 0x1a845cc46e181e2))) (q (q (w 0x287432f8a1a8def 0x1c2e005845a8e13 0x240238ac48317c1 0x41c6aa47238616) (w 0x10fe21f8ee08e5f 0x13323acc56117d1 0xe3a3c1c4d5009e 0x1a46eb47898292)) (q (w 0x120c49e88168f97 0x80488685748f9b 0x2b6436f8af70bda 0x443427688328f9f) (w 0x80407c81070022 0x1b7457b87cf0bda 0x1902100cad90dbe 0xdbe5bb892506de)))))) (q (q (q (q (q (w 0x12922f6c30f1ed5 0x1906328865300b2 0x38ea333c6670b05 0x9dc3c446df9936) (w 0x9b41dd8f388f13 0x29ec2cb8a5c8f9f 0x20263c284ae8fcb 0x1f3655b8b770f99)) (q (w 0x1632372c7d90dc9 0x1f1c50f48138baa 0x2a546bf8a9c902f 0x29d42ea87c50f76) (w 0x2a2c5338a1f102e 0x214e3e38a74903f 0x299a42dc3b301e9 0x2bdc54e48639bf2))) (q (q (w 0x1fa41a483f30f7e 0x136433a84f3114e 0x1adc26d829f0542 0xa7e1178761147a) (w 0x287c14f8df31529 0xa7c78c8a80853f 0x27446f1893120ae 0x27b214fca072082)) (q (w 0x281c431829f1bbe 0xa860888cd6853f 0x2a2c14f881f1531 0x13663e48a94853f) (w 0x2a6452b8a1f1e0a 0x2a6226dc5a50b46 0x24c46f184f3902e 0x281a26dca0709b6)))) (q (q (q (w 0x3a9c43345a59c8e 0x169c52b855f1c42 0x218e2ea8567103f 0x1dcc25386a31529) (w 0x1ecc54e851f0f7e 0x163477f837f1a6e 0x287c43fc55f1712 0x175431788631532)) (q (w 0x225e3dd8a1e90c7 0x218c3bb881f1531 0x17542b385a51262 0x281c53384db14ea) (w 0x131c51744db853e 0x28e43ce86bf059a 0x2a745b583830db2 0x1f143dd87b1152a))) (q (q (w 0x16343178a1f135a 0x17542b38eff10ce 0x225c54e42cd9712 0xb3616687850707) (w 0x129c28f8b9d0705 0x18bc2c68eff059a 0xb36503855f0baa 0x299c166881714e9)) (q (w 0x335457b42cd853e 0x131e3bb8a988707 0x37e488342cd859a 0x28e4359832f114e) (w 0x2a0435f8761045e 0x27b41e189d10722 0x1a5c26c4567877e 0x159c3e08a9c89b3))))) (q (q (q (q (w 0x157c3b9865b09b2 0x281c53384f3143e 0x1366166829f0c5e 0x1eec3e28dd307a9) (w 0x2a622b3ca1f0ede 0x281c13f856710fe 0x3c522b3ca1f0baa 0x175469b8785135a)) (q (w 0x1b661bf8b8a8b4b 0x2a643dd8a9d1a6e 0x18bc2b389d10786 0x159e5038a1f0baa) (w 0x175469b843b0b49 0x13642b38a748b4b 0xb3614f8a67059a 0x18ec23e83eb10a5))) (q (q (w 0x1d6c3b888cf16ee 0x27b450f866d0ec6 0xf141de8b611532 0x281c35b86b50722) (w 0xfac3bb84f287d7 0x13642d28a7489b3 0x231453a44d9940e 0xfac26c84c71c8e)) (q (w 0x281c14f84db059a 0x1bd461c429f94ce 0x2bd45bc86b2859b 0x1ad43b08663045e) (w 0x131e1298a8287d7 0x21343f482150695 0x1cbc2b644d98662 0x1d042c044db8aea)))) (q (q (q (w 0x129a279c50d0a16 0x159e2c785910bce 0x3c4263812306ed 0x48e1cb833101d2) (w 0x15522d2c6750c35 0x138e27184e7119a 0x138c2a68e8d2131 0x8142fc85610f0e)) (q (w 0x6450b44e38bfa 0x16dc1f281ac8aab 0x1e7c3c385610ade 0x138e27185fd0f0e) (w 0x1d5230dc7c514d5 0x27da359c223044a 0x23ba35bc3b7074a 0x23ea397c1f503c6))) (q (q (w 0x1e76397896703c2 0x138a40bc059071d 0x12442c6481f8b9a 0x309416d828a90a7) (w 0x1afa431c22f00e6 0x174c42946478c8e 0x21fe0368efa90a7 0x29ea44bc00502a1)) (q (w 0x1942454caa50f7a 0x115a462c6ff093a 0x59246ac14f028e 0x81a00dc1690036) (w 0x239e3b6825f0916 0x11a474c5f313e5 0x15b2478cf8300b2 0x101485048fda21a))))))) (q (q (q (q (q (q (w 0x245e3a9856e9217 0x248e22c845b0b19 0x24ce3b98eab0b19 0xc2c0388b950515) (w 0x249469f8582927f 0x16a4339495d956e 0x2adc5bb8d651476 0x1fdc3fa850b113e)) (q (w 0x167c39c81690d72 0x120c33086050c5e 0x16a606981528a17 0x1024bbc1150a15) (w 0x2bac51d40418662 0x1fdc3fa8b5d156e 0xea42cf80ef218a 0x266e00c89e49313))) (q (q (w 0x20224dcc7bf1375 0x1efc40e89bb16ba 0x1dcc34e887b177a 0x26cc12c8669061a) (w 0x232444d8f051176 0xf2c1e288691292 0x220c1128391079a 0x202600780090026)) (q (w 0x1dda4a4c7bf1365 0x157c35948099012 0x27b64dd86b38f0a 0x3c44181a71292) (w 0x164a4fcc0130012 0x4ec5ce8a219c9e 0x2692517c7730bd2 0x10a484484bb0d2e)))) (q (q (q (w 0x1dcc517896b0882 0x220c15882ad0f0a 0xf3443483911012 0xf1444d83cb1192) (w 0x4c00780090eee 0x2522156c9f90c5e 0x2d747b289a50d2e 0xffc1988c41108e)) (q (w 0x1d2c51087ac8883 0x257c5708adb0bd2 0x21a41c885770882 0x226c1e588c9079a) (w 0x4c0078009078a 0x1dac15689bb0ee6 0x21a444d89f904b2 0x220c3bb83cd078a))) (q (q (w 0x202400780090026 0x88c1e5888c855b 0x37a42184441843e 0xffc26c4809975a) (w 0x108c458812900d6 0x2bc428c89bb084e 0x21f400c88090862 0x226c19882591e0a)) (q (w 0xe441e683c510d2 0x267444189ad0eee 0x11044648761055a 0x1ae0098009001e) (w 0x1bd425290e31351 0x26a434586550ca6 0xab4112822100d6 0x2692035c00f136e))))) (q (q (q (q (w 0x1ae4db806b07ae 0x2524094c0191375 0x26dc156899d00d6 0x2400988831232) (w 0x1acc44a42ad801e 0x244dd84278032 0x3c82220c013001e 0x13661128221001e)) (q (w 0x2444187bb0881 0x26ea359c013001e 0x3bc2434c0190f76 0x1eec44148c98baa) (w 0x4c43488829233 0x21a6156800f0012 0x12062868481096d 0x2254286c7bb13d9))) (q (q (w 0x3c00480131106 0x26962b284ec9293 0xab615688691291 0x2e62434c66d0ee1) (w 0x2526112821f0d32 0x16524fcc7b71375 0x1ecc3a586f9094e 0x4c2134a218f62)) (q (w 0x129a213c00f0012 0x1a745cc4a2f8a2e 0x12744d28e0c9473 0x3c00480130cb2) (w 0x10724d2c2250442 0x15a62b48363021e 0x27b251ec7bd0251 0x2451e88950f7a)))) (q (q (q (w 0xd924f6c00f0026 0x28e251ec9851c06 0x20fa51cc225043e 0x2a0e19888392166) (w 0xfe407880e91aed 0x2ea46da890b04ae 0x20943f48863184a 0x1d8411789ad1326)) (q (w 0x220a12bc33100e6 0x3c00480130f7e 0x1f640d986029327 0x37c41b580250226) (w 0x26ec3bb89a516a6 0xab40ad8e4f1326 0x268478c87730d22 0x24009870713da))) (q (q (w 0x71c8054691801e 0x1754667837f1a06 0x3c6415887771eae 0x268438386911372) (w 0x24009888313da 0x264c0944691801e 0x15a2094c691133a 0xac410f8223054e)) (q (w 0x100451e4569930a 0x3c11183f307fe 0x26e44414691843e 0x264e00780090026) (w 0xc4420b81b3160d 0x1ab40bd80311e26 0xf8a4d2c3bf0ee6 0xdae1b58f1306b2)))))) (q (q (q (q (q (w 0x44c30181b30651 0xf3a194cc5d004a 0xdac19485f1134a 0x4c15387070956) (w 0xab40ad82b10012 0x26844c987770252 0x1b94229412993da 0x6cc36f43298f46)) (q (w 0x31741948359082e 0x1c1c09489991472 0x264c3bb82b1054e 0x17f2094c9ed1342) (w 0x109c4fc42a78b9a 0x4c004812916be 0x7d47a54129801e 0xca62eb8d808563))) (q (q (w 0xdae09484591191 0x13941b587eb101d 0x1c1c09484eb09c2 0xbfc0318a9686d7) (w 0x2ef414383350666 0x359a17fc22f1b6a 0x372400c88850f7e 0x13ac27084e506d6)) (q (w 0x80c05c43e38252 0x174c77f40b98bb6 0x109e2e68efe882f 0x12743aa85b50029) (w 0x6455244eb8c0e 0xeec13582928be3 0x1b9600c8eae8dbf 0x1dfa3f5cf351745)))) (q (q (q (w 0x3a43ea477f827a 0x381c00583e28fab 0x150477280151193 0x2c1c30185cf1327) (w 0x1dc89349998bfa 0x26b67898c5c934b 0x1a403287690f99 0x2086410828a8f9b)) (q (w 0x19fa166c49d0599 0x96460a467f83da 0x5e619881789373 0x1892019c0370065) (w 0x430a4f6c6970da6 0x17845da49f9861a 0x96424187ee8bc3 0x14842c947ef8eda))) (q (q (w 0x1cc6ec45218a3e 0x28f624e8c769473 0x268a54bc5a71de9 0x101c1a44ac98c0a) (w 0x158c7084ae181de 0x3c41fc84c695ff 0x2c845d4890b01d2 0x1d5c42687e906ee)) (q (w 0x6ea591c331074a 0x119a20cc1b70832 0x8bc564446789e2 0x2b262e68bb489e3) (w 0x2df2598c5a31a71 0x198c302897f04b2 0x2ce42318a829673 0x2d0e3b583311eca))))) (q (q (q (q (w 0x2b5a5a2c1030ae9 0x34525b0c4290726 0x39ac0c2856f0056 0x333a5b2c209168a) (w 0x1ec43d6837f0c92 0xdfc3d946498baa 0x12e45c488131c9e 0x175458486490e96)) (q (w 0x1efc4f846498eee 0xdfc3d9893316db 0x12e43c28b8913ea 0x1ddc4ee85d50e96) (w 0x24cc36c87b09267 0x44a36cc5d50eee 0x158c0bb802d0362 0xb6282856d0aea))) (q (q (w 0x2a0d8c59f0e29 0x15d2248cdc30922 0x3fcc2fe471588ea 0x27d2499c2032056) (w 0x1a5c5b64b718f7e 0x23a6474877696db 0x23a25b6c76f16da 0x8044fa48e98ede)) (q (w 0x2f2100c77316da 0x2e3c3bb40bd85ee 0x33fc4f18071085e 0x56c34586a313d6) (w 0x3c9c4de820113d2 0x23dc18587731d9a 0x180c4ee820d05ef 0x2db67668547137a)))) (q (q (q (w 0x2bbe27d87bf15dd 0x5dc3df8c5d13e9 0x27c41008aef0c06 0x23a43bb89e516da) (w 0x173c2ea85d91f6a 0x2dc475e89ac91d3 0x1ddc4f888e90be6 0x23a410b82f695df)) (q (w 0x2bbc2f98ecd137a 0x2afc70f42f78eee 0xa2423e881b0b26 0x278c12c8071085e) (w 0x1dcc78289eb0cb6 0x10a417b89e51be6 0x1ddc2f98b8f0616 0x26f4793896311ee))) (q (q (w 0x2bbc7668933042e 0x23a410089e902b6 0xbde3e489e68403 0x23a64ee83cf0db2) (w 0x2774474820105ed 0x1dcc34b869f13e2 0x185430442f78eee 0x1ddc1e28ed70592)) (q (w 0x84403d460993ea 0x27d43bb8785079e 0x182630482f70abe 0xdfc3aa86470b21) (w 0x1dcc3c2860906fa 0xbdc2af89f50eee 0x3ed40d1807a86fb 0xdf469b90530bbe))))))))) (q (q (q (q (q (q (q (q (w 0x27d43c2855f05ee 0xaca03dc9f51336 0x51449142f785ea 0x44a0a2ce230296) (w 0xc2c144414b800a 0x27743df807a86fb 0x1b6415f83ce8c13 0x191e30489f10402)) (q (w 0x1d2c25c8e4f1025 0x1ca416982f68db3 0x258a17bc3e10e56 0xcdc26348138242) (w 0x8c45158da491d3 0x248e6f989f091ef 0x3e62499c1a51285 0x2f2515d10d0da6))) (q (q (w 0x1943eb40bd8a4a 0x23c4252406580d2 0x7443da40699f06 0x14965618ab483a3) (w 0x49c4b1843d13b5 0x145c29249638242 0x153c5cb49db8a36 0x2db62ea8e1c95df)) (q (w 0xb325b8c0851cc9 0x128c2c842cd8d0a 0xd0c0a3838a96f3 0x2dfe185842e96fb) (w 0x11625c3c7c113cd 0x3bc41aa8b8b01a6 0x52e006814a971f 0xd62b680350b6d)))) (q (q (q (w 0x315a1f7c78b07dd 0x1cc6c64b9588f2 0x443436985049733 0x3c5417a8b9c973f) (w 0x2d4a17ac7850f62 0x157c7548ba1971e 0x2e1c32387769747 0x13a2323c07b13ba)) (q (w 0x153426984a913c2 0x27641e6893893c3 0x1f5607887d49767 0x43e2279c50909e5) (w 0x26921f0c3e1058e 0xf428245098a8a 0x24a4077894e807b 0x19ce31786728a8b))) (q (q (w 0x3eaa4d2c01d08c9 0x2eee72a85d18ba2 0x34f25dfc01919dd 0x274a28ec4a50a3a) (w 0x1f6a08ec117023a 0x213a3edc42b084a 0x1d1c537484f8416 0x158c5e8875493a7)) (q (w 0xabc00986070676 0x3fc1b242af8552 0x91c31382d31783 0xcec30382730566) (w 0x1d525e4c2af0026 0x34c06c838f0f4e 0x181c5e486530676 0x189c169836481b3))))) (q (q (q (q (w 0x16ac1594627848e 0x4c15780d90c4e 0x136206cc33b0c0e 0xabe09489b31292) (w 0x13663148c1b08ad 0x194413b84590492 0xabc06c86070ca6 0xf8e1f188908b57)) (q (w 0x18a25e4c4d90492 0x1d5412386270ad6 0x15c1c787a716d6 0x181c5e482770caa) (w 0x16ac15780d90676 0x1942157c5ab0de6 0x2f2412484590de6 0x36630380d909b2))) (q (q (w 0x364124c1291f35 0x3dea06cc62f0c16 0x181c15780d90946 0x4a609489b281b3) (w 0x426a157c5651789 0x1f1450b44d98a92 0x2a822d5ca6d0ad7 0x3643428687177e)) (q (w 0x3643428a6b1446 0x1a1c3e286e48c4f 0x16ac31380d90d0a 0x16ae31380d90d0e) (w 0x16ac51285551c95 0x16ae06c86870c4e 0x13ac2b9c4750ae5 0x2e5422c81471dbe)))) (q (q (q (w 0x16ac251855f1692 0x36434281290676 0x13ae2af85728947 0x16d427585e50029) (w 0x128c0a38edf0b2a 0x181c19d855f0eaa 0xdae1b5889089d7 0x9dc2ca87a50cb1)) (q (w 0x4445ca4573829e 0xdac07f84ea8b57 0x157c3aa85730b56 0x364342833b0c0e) (w 0x169c527436b8946 0x128e6708a6d05e6 0x296a275c6e514d9 0x15ce53589d50e32))) (q (q (w 0x334a2d5c1e31275 0x33bc5114627827a 0x195627586519c96 0x195400c861b0aa9) (w 0x1a1c342836b09d6 0x15ac53540d981b2 0x1944757436b94da 0xcec5688ce48aab)) (q (w 0x3ec08583e28ad7 0x19463258ce28c37 0x29f232ac9870512 0x1d565eb8a790f6e) (w 0x15b23d2c8a91541 0x128477447a78ea6 0xd045ad427784ee 0x11a42a184d48943)))))) (q (q (q (q (q (w 0x224607788e48f6f 0x1d8c10e8dc115e9 0x22a62538590843b 0x4a20d3c1a70251) (w 0x1ac09448e5a1be 0x2524094406b8d66 0x1f961a287e49293 0x128a271c5cf09c5)) (q (w 0xe5406b44a382b6 0x4ae1d0812a81af 0x4292213c565084d 0x17944ed45658bb2) (w 0x276e1d790f49367 0x3db233fc3a90cfd 0x1d8c4344bc5874e 0x242e3af890a90d3))) (q (q (w 0x2ce20d8c66f0361 0xf8417b4b398ed6 0xac61d982b085ef 0x332292c5e50a49) (w 0x1dac6c240cd8662 0x26d61d089b4979b 0x77a5e9c3951e3d 0xe5c02041df84fe)) (q (w 0x218e1d688628083 0x2d0a279c76909e5 0x19bc51c4b43872a 0x13c633184f09473) (w 0x341a2b5cfcd0ad5 0xc2c8474bd788a2 0x21b63b2886c97bb 0x2d525f0c0e92041)))) (q (q (q (w 0x1da41034b558ec2 0xdbe3b5836e840f 0x12ba3f7c66f0fdd 0xe5425d44af872a) (w 0x184608786108977 0x1f3212bc3ad04ad 0x435420d47cd80e6 0x8561ca82148837)) (q (w 0x2a4a333c4510ccd 0x2a225f1ca5f0cd6 0x36425f3ca930cbe 0x2eec2fd4be98a9a) (w 0x20b63c5882c9777 0x2daa5f8cb6b19d1 0x19e44ec4bf58d66 0x19e450d4bf79512))) (q (q (w 0x2fde5fb87bb1382 0x1bcc5c2cb85179d 0x153432d8bf71f66 0x2f44172865297ef) (w 0xa9459f4bf98e92 0x300636d8504967f 0xadc3094c078142 0xe5c3af834c981f)) (q (w 0x361c1424c118662 0x1d7c2038ae8850b 0x4d409f88c695d3 0xf6c1ec83749827) (w 0xf6e04e850887b3 0x1df2284c5d51dfd 0x64532477d8792 0x2db260cc5d5182b))))) (q (q (q (q (w 0x137c60c85f90a8e 0x26cc2fc4c19982a 0x30647d78c1b8ba6 0xe3a60acc15103e) (w 0x644ad4c19829e 0x12fc23384bc9847 0x309e6ce807a897b 0x15b44ad855f13a5)) (q (w 0x152427c8cdb168a 0x173c7d549d38a8e 0x29ba616c5fd160e 0x256c5c58911076a) (w 0x8240b9820d0bee 0x283c4be89d3185a 0x289c0ad8bb31bc6 0x17de3bb83cb13ea))) (q (q (w 0x2e8a4d9c9b30c01 0xfa4e9c5d51376 0x1bc4884c2d8baa 0x17f4686820b1863) (w 0x1c5c42585bf0ff6 0x19144be84291e12 0x2a4c241898912b6 0x1dcc52f86930b3e)) (q (w 0x27d451383910422 0x1db45d981270792 0xf0c50789d314de 0x67a5d9c9d90eee) (w 0x67e21480730b3e 0x256c1068c3f0e8d 0x17dc84e86031873 0x25f40cf8939184e)))) (q (q (q (w 0x16fc5d983b90bba 0x30fe33d8e9e987b 0xdb2622cc3d0bf9 0x112c307860d0aae) (w 0x374420586550ada 0x14a42a484f9061a 0x17e432d8aa31512 0x1cfc3b98df31e32)) (q (w 0x2a4c61e84ab0eda 0x1f4c3fa8abf0256 0x5a43fd885f0ff2 0x49c2cf8c4503ae) (w 0x2ecc1dc893900e6 0x17fc2a4891086db 0x29a2626c1d703ea 0x199c2bf860f0c1a))) (q (q (w 0x37442058655098e 0xc345048da50d72 0x2a8c54485290a92 0x37cc78c85f90cb6) (w 0x1f4c1ec873f0ee6 0x1fe444f8abf156e 0x31340b487f70fea 0x1cc2cf8a9306da)) (q (w 0x2a7449c81270256 0x1db45d983b91496 0xdb66ce8c3d0956 0xf6658185f70c05) (w 0x289c1ec82091871 0x378c5818a0f12fa 0x274c5378c271766 0x15bc2b08fac87b3))))))) (q (q (q (q (q (q (w 0x2824263440b8926 0x124e18686751b4a 0x3c14549812b14bd 0x3114537457f9be6) (w 0x266452f45f793a6 0x274c537857f0bee 0x17de1ec89391766 0x35141ba83370925)) (q (w 0x1e2c37f8faa8927 0x124c21087b10f66 0x2afc3e98a8918be 0xc343fa87f91e32) (w 0xdb455181691526 0x15fc61e859f0256 0x29bc1e7876d024e 0x2a7403989d30eee))) (q (q (w 0x2ecc1dc827f1496 0x75c1b483d91272 0x1e2c7d5436d8bee 0x17748468c81007e) (w 0x124e210842912fa 0x17642e784691f55 0x24442a785f9099e 0x18fc02e806d08fa)) (q (w 0x21243e988ad0512 0x181412c849306e2 0x2c2432d8a891526 0xee4186877316e6) (w 0x1db41b68a5f1766 0x124e1ec8939024e 0x124c2bfcf051545 0x29ba1b6c36d14be)))) (q (q (q (w 0xdb61b6849393a6 0x17de03681f514b1 0x5e21b6c36d144d 0x1d3458b41798b3e) (w 0x377c507460d9ea2 0x1c34260460f86da 0x21dc2ba845f0e5a 0x30fc40e8823113e)) (q (w 0xee4186860f13ea 0x19ec1ec893900e6 0x39452f8bb31512 0x2f1c5f681b08983) (w 0x2d4c2ba8a6f08be 0x377c54989f50c0a 0x24e45d98aa31be6 0x297c1b68a0f07b2))) (q (q (w 0x289c26080e51512 0x25f42a485d08983 0x244430185fd160e 0x36bc5ee81d703c6) (w 0xee46ef89f5045e 0x19ec1ec893900e6 0x289c52f8bb31512 0x1306260836d141e)) (q (w 0x17465138bb3061a 0x256c32ac20b191d 0x27d418581891222 0x17445518ddf0982) (w 0x24e45d98a5f00e6 0x283c5138a8907b2 0x167c24944c186da 0xf6449c8a5f0982))))) (q (q (q (q (w 0x7b412888e08983 0x10f44ad90bd01de 0xee481286451ea2 0xdb45078a27061a) (w 0x167c30789f51766 0x17461ec893914be 0x26240d08d691d91 0x1e2c3c687b31526)) (q (w 0x177421e8f1912b6 0xf6449c86451ea2 0x283c2608a2714be 0x1c1c2e8800706da) (w 0x12f22e8c60f13ea 0x120c49e825b0cca 0x21d44718f191526 0x1fe41168ab70fa6))) (q (q (w 0x78c68688210fea 0x167c2e8897d0242 0x24e403983b91496 0x297c340860b07b2) (w 0x2ecc2608a27061a 0x124e249860f13ea 0x130424983d71545 0x2212260c57f0927)) (q (w 0x3b041edcbbb07b6 0x25f44ad81d701c6 0xee481790c502ca 0x289c1ec89391766) (w 0x124c2a7836d141e 0x3d24031848e8aff 0x1cec3a28335159e 0x3dbc17f8da50516)))) (q (q (q (w 0x2d7455b87d31b6a 0x15fc3fb87f50ff2 0xc342558a4b153a 0x130433a8bdd1222) (w 0x289c11783d91272 0x18e5d983b90926 0xfcc07190f707b5 0xee45e2834912b6)) (q (w 0x283c5138bb3045e 0x814249854f06da 0x2fbc1288e7681c7 0x25f4071883f0fa6) (w 0x244403181150242 0xf6449c83b917ba 0x283c513822f0cea 0x18e5d984c106da))) (q (q (w 0x34ca071caef0925 0x3a6436486c70fb6 0xbfe3b0822f12fe 0x20f417f8efd1789) (w 0x213c549895b135e 0x584071897d1612 0x17b46d2828b1222 0x24e41dc8a9d103a)) (q (w 0x8bc33a84ab07b2 0x13042498a27061a 0xb456240e39766 0x3eb43bb89990bf2) (w 0x3b048798815110a 0x1d0c4ad861708be 0x31d46da8bc50d86 0x18c0718b5d113e)))))) (q (q (q (q (q (w 0xd1c53787070772 0x2ecc11784c10cea 0xb62498a270ec2 0x26bc0f182ff1079) (w 0x2c24427897d1526 0x17b46d289111ea2 0xd3c41f87d31146 0xc34016832f0e9a)) (q (w 0x19d41178761144e 0x24e45d983b9153a 0x12ac1b68a0f07b2 0x124a016c4c10926) (w 0xb60168a8916e6 0x283c0168ddf00f5 0x256a016c9d306da 0x24e44fa80ef1d82))) (q (q (w 0x18e016849307b2 0x283c031803317bd 0x18e01680e506da 0xefc19d8c831cd9) (w 0x17b4427891081c7 0x8bc4bf88a7104a 0x2cac2ba8a8908be 0x38c4fa80ef12b6)) (q (w 0x24e41dc827f00c6 0x124c1b68a0f07b2 0x2ecc334802d01ca 0x102c24940638982) (w 0x2a4a016c02d01ca 0x3422016c02d00c6 0x2af2031c33b0776 0x2364467884d16ee)))) (q (q (q (w 0x1d8c336825910d2 0x5862b08e8c81c7 0x20d217fcb410309 0x185c30982db08c2) (w 0x89c52f8a890896 0x22346798a4507e6 0xcdc3e28aa31962 0xdc476a832f0e86)) (q (w 0x1d9c1cf842906ea 0x21844428e9d00ae 0x234444f88d9109a 0x89c65c42db822a) (w 0x1b3c3a1888d15fe 0x2a246878a6f073e 0xcfc1958135141e 0x5b44be82db0266))) (q (q (w 0xbfc0eb82030412 0x234444f88d9109a 0x190c75c42db93ea 0x1e2c0ca81d085ff) (w 0x1e2c2f187b0832b 0xcae3ee908683a3 0xcde03181331d39 0xb453e9019144d)) (q (w 0xcdc507436d878e 0x348c5fb8be6866f 0x15c37989e087b3 0x3ecc2a68fc5170a) (w 0x1dc42ce8a5f0d4e 0x29f417f83d905b6 0x29141cf8d0f0f8e 0x1d941e38347144e))))) (q (q (q (q (w 0x5641b68555154a 0x5662bb833706d2 0xcf459f8fd904f9 0x20c1208f3106ce) (w 0xda40ac8f9d026e 0x15541e389bb066e 0x2cfc159415986da 0x1f845a38ad107ca)) (q (w 0x60213ec563067e 0x5644dd827d1d72 0x36745524159878e 0xb6e34684a884fb) (w 0x1d6c5d490ff1641 0x14ec7d542ff8732 0x80c815906f1702 0x265a19bc3cb0aaa))) (q (q (w 0x25f467b84291e1a 0xef47be8337144e 0x13e4687815b0722 0x297c2ce87151a46) (w 0x29bc084857508d2 0xcde0168aa50b5e 0xcdc5b281591cd9 0x16bc2ba8a6f08ee)) (q (w 0x4244dd89170e2a 0x3eac6898bbe82b3 0x16bc53785b102b2 0x29f40168aa5144e) (w 0x5646db827c82b3 0x9f619d838a82b3 0xcde0b2863102d5 0xdb64f18f0513e5)))) (q (q (q (w 0xb5616a85030dd1 0x20a40329117097d 0xe6637888b71172 0xe7e8158f9f0bf9) (w 0x382a1ecc77313e5 0x95431e43db8936 0x1d04459440b8dde 0x11fc6cd448f9ade)) (q (w 0x2adc60e83748927 0x15d2260c76d157e 0x1524301447788ee 0x15fe29a86b88a07) (w 0x204c39c45d18242 0x6c2307c5bf0bba 0x167c1b6461788be 0x27c4100891d0ede))) (q (q (w 0xafc4f8436d8c12 0xc8418d46318c12 0x18f630489228637 0xdb41cf81d70c1d) (w 0x80448e80731e4e 0x18f467f8631137a 0xdb630489f10956 0xe7e3d9871b0bf1)) (q (w 0x17f40eb850b12c6 0x1dcc34b89e906da 0x1ec4ef863d13d6 0x1cc793860913e2) (w 0x18c44de8201123a 0x278c35183d88403 0x1dbc30489f10402 0xdb628f8bce8403)))))))) (q (q (q (q (q (q (w 0x2e1c100864713c9 0x366203dc9dd00f6 0x26c61542018d06 0x182685e87b487b3) (w 0x183e1598bd1176d 0x279c4cd85d505e9 0x26143dd87c713ea 0x182203dc07b13e6)) (q (w 0x18ec31f86eb04a2 0x31e04e80c68c13 0x2932318c1210b05 0x7fc2ff463d9d86) (w 0x139c1f746478bba 0x1ee03d89dc87df 0xa12276c4ed0921 0xa16129884d104a))) (q (q (w 0x3722332c5d91945 0x25416146678bb2 0x1b3415e822b060a 0x2bec1a64095913e) (w 0x372215ec33107fa 0x298459a84e31a26 0xdac3dd8a6f0f8e 0x199a161ca170ede)) (q (w 0x3fc6d343058b9e 0x109c20b801086d7 0x181c3428e6e882f 0x1b1e3c587b08ccf) (w 0x15aa364c6f31ec1 0x157c0d746ef877a 0x1c6e00c8a4e8e1b 0x359a39fc5e51a95)))) (q (q (q (w 0x2de41f147db9456 0x3cdc07c83e28fc3 0x2de2409c55f0ade 0x1e8403d4821827e) (w 0x5c60b88aa68f43 0x1ea19cc33911d1 0x3a469a48239b3a 0x22e600c8a0e906b)) (q (w 0x23a6574883b1121 0x24e248ec1e102c5 0x65c5a549238032 0x2c8a0cbc78b0bbe) (w 0x14923b3c767045e 0x177c5da49638a42 0x265e0848b36930b 0x2a8a4cdc4950999))) (q (q (w 0x1ea4ddc0190f72 0x13426749bd9e86 0x51c1f1405980b2 0x1d8c53249d3829e) (w 0xb6c7fc47638eca 0x137c00280851ae2 0x12c1c6408588da 0x2b2424842db809a)) (q (w 0x42236c14718f6 0x24e24eec42715ca 0x6453049df82b2 0x278e2f190c693c3) (w 0x28624f2c02d14f9 0x173c36349e7989e 0x27a63df8a0a8d8f 0x27da4f5c6930ee5))))) (q (q (q (q (w 0x27ce50589f18f7e 0x1c346f883590fb1 0x1fda386c9ff135a 0x1c3e0b58daf0e1e) (w 0x2c2400c870d079d 0x283c0ad8f1913d6 0x1efc45c470d93e6 0x204a45cca0b13ee)) (q (w 0x1492409c55f16f2 0x2d4a24ec6ff093a 0x22e44ff881302de 0x14963bb870d123e) (w 0x1ddc386c3c51241 0x22e629287bf1027 0x36ba4f9c7bf1435 0x23ec3ce80e5061e))) (q (q (w 0x13e42a4859f0aea 0x19240398d67142e 0x2c1c50a85cf0c8a 0x2c243b986030bfa) (w 0x27cc11786751e4e 0x27ac29288b90f7e 0x314439649f59e32 0x17b440e889f18ea)) (q (w 0x3c9c4fa820b11f6 0x8bc33a86c50f7e 0x3c644f588b913e6 0x27ce4f587bf1382) (w 0x3b4c08780331cd9 0x27cc03d833b077e 0x27ce4f585251e32 0x27024facddf0a49)))) (q (q (q (w 0x2c2450a4a2b8f7e 0x1efc4a34a458f7e 0x12fc2dc826294d3 0x118439e859f0f32) (w 0x1c442d28613142e 0x30fc61288a30c92 0x21cc41f877310c6 0x31d45708843103a)) (q (w 0x286c50f86c5045e 0x29a407784070f7e 0x28ac52280730d02 0x27ac79385251e32) (w 0x1ec3af89f31172 0x19243b9426393ea 0xc3440e8f5488c3 0x24a46be8a4f11ba))) (q (q (w 0x11844e48a1714c6 0x377c32d80e500f6 0x2c243b989ad0032 0x3c64131802d1bc6) (w 0x98e4f58f270a4a 0x118600c846114d5 0x16961178b5d2271 0x15cc4ab864512f1)) (q (w 0x1924535859f0312 0x1cc5118f270ee6 0x24d43fb8a5b13aa 0x2a1403d8b091bc6) (w 0xffc58481190b4a 0x1ec230802d1446 0x377c4ea8a851e4e 0x14944f58f1904c6)))))) (q (q (q (q (w 0x98e21d8cb28233 0x2a8c51187c114f1 0x15ce4e987e088c3 0x255a324d0f31d52) (w 0x168c03980fd0312 0x15cc5928a5b0ade 0x2a142af8f3713a6 0x6470c45739446)) (q (w 0x24d42b98a6b0d03 0x377c03d8777078a 0x27ac78c8a7913aa 0x285a2b9c1190a4a) (w 0x1a062b987c90d02 0x1c4629283c51061 0x1c3a324c55f0c91 0x8bc07785a300e6))) (q (q (w 0x270450d8947142a 0x2c2432d87c91806 0x27ac78c86490ee6 0xefc03d83910ae6) (w 0x1a0638886810a4a 0x1ea387cbeb1b69 0x1a043bb471190b6 0x192632489508d03)) (q (w 0x207239ec76f1615 0x1cf47aa87998b4a 0x8bc49586750c5e 0x192239ec07b061a) (w 0x64530873d07fa 0x1ec50c87bf14fa 0x1ddc1c883c5077e 0x15cc3408a711396)))) (q (q (q (w 0x3c644f585250232 0x307c03d41199be6 0x15ce5f281ba8a4b 0x1ba2324cf0514a5) (w 0xcfc5e0468185a6 0xcc411789a28e7b 0x210e2cf89b48fc3 0x51242dc4770015)) (q (w 0x843ee41458bd2 0xd347bc8fa5025e 0x2ebc1bb8b2d0696 0xda4000884d0fd2) (w 0x863b683930662 0xf3a097c40717a5 0x26b43bb8f1906ba 0x37cc08c83691612))) (q (q (w 0xd743df893886bb 0x27ac4908df3126a 0xdd419c83709173 0x251a46ec3690002) (w 0x36745a2807b025e 0x2b64187807113ca 0x152427d8a1511f6 0x286c33a854109f2)) (w 0x4646b386031382 0x274e6f98a231e32 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,2072663),(13,84628054252200188107210757),(16,71946818293846412130159858474379812902),(18,1139542662422601928),(19,1080990367828746281),(22,138555177050236),(24,139103859155163),(25,1351813),(26,619037123106298518987569537158),(29,103366958002694579468787734),(30,584376917884737610024945615016),(31,123709957972169),(32,287228385538451353318900047892),(33,104465954168995),(34,886396201694690895436865437737),(35,132506655170726),(36,128450951049373550557331463),(44,936859236566360199),(49,824258248953725061),(50,14647043593583743614985),(52,8892371100950370828488),(53,1335449),(61,1474612),(66,72846082630497610763542661),(72,900812294652559497),(73,131953274978448),(74,69288544868722721246115820953237954577),(75,126035128835749417312296977),(85,389300641935207681905832873525591345864708),(86,389300641935232441916208542080267184160785),(87,132506252337311),(92,8301967165713808564359),(93,113260906021007),(94,131402243891334),(99,62871706577752443885592718),(102,886454532439467932373360123908),(103,292182261426435133267654123539),(104,124824616366432827151122451),(106,100617461989529),(107,3984960646211910934569),(108,127008962437301),(111,93091900089111838659616788),(112,93091568025198314727579668),(113,2454458795264053126837832065032214),(122,68915449876284992429301785),(128,55617266207344130883035289),(140,16711999542),(142,2150098845719631791801134525636612),(145,4427119891651573693960647503465179189317148693),(146,15620214017937585642841472216328249366),(148,1966243),(149,3800421132487614603289),(151,2535558722512036487925251422003208),(156,8301863596116719902868),(162,1040449722295509124),(165,810733705035423879),(170,963870386419859607),(171,1121519466007363680),(172,138550613057660),(174,1785012994253444884350391602585608),(176,15369724105),(184,6789217054780443140229),(188,19275570689272970578952772159350710292),(189,139103859155132),(195,762606125446892033885715275796),(196,250090486701993780275893706760),(199,10404391531424638009371),(201,6678505075586893078685),(202,594280740282951134638903648413),(203,66196621629185579803713668),(206,1013428127148531847),(207,1906761926375387212947257202827289),(209,14430085321),(211,16711442534),(212,31572897316398679266729650016733552713),(214,837758051981418645),(215,125358420099272),(216,99135717629532080812924953),(226,548888),(228,8227964015537009361036),(229,16711491737),(230,76171219011327288455856332),(232,14698397855),(239,35667481106718509660282921),(256,812125239024240087946303447065),(259,2109625641027444592700574591664153),(264,16711753897),(265,1008921775520661600),(266,421967749017621098016838501415330152333316),(267,1085491220153835665),(268,93393873249063318258499606),(269,1121500773102297223),(270,7424248316578778289887558092046406),(281,131956428709984),(283,11437274089914821238809),(284,3434472668208656014158568672651578567322386438),(292,10939580516),(293,810742502202318980),(294,1026915284316102788),(295,6641530511650326749316),(299,71947771614140412462423805525211029529),(304,262460819745340580137078677510),(305,1040432681274720431),(311,136893493067800),(315,1040455772629557383),(316,819750800968704134),(317,1035923583082487942),(318,828762948898177174),(320,94000955637065344941948960),(322,8782575543664582236356120462827556),(326,2089338279360887794499808446029865),(335,7181353014),(336,1031425481885761669),(337,32038895686789422668677150),(339,123709756727456),(341,72846562326915467196104877),(342,1335320),(343,1139534965237276850),(344,84628054292737532555853841),(345,102266259734690),(350,19275124449027009377925083120063979540),(351,16712081577),(353,14362288214),(356,14429692057),(357,323987365606065701964321156655131144691720),(358,1085494519158989007),(362,138554371768461),(364,8486511133003174191143),(365,855785096552194183),(366,93091014604860055328366597),(367,732891939128536606404528775175),(377,900803496478711895),(378,16980361378),(379,8892375593003582464162),(380,71937838568131166416920721),(383,51177732271744540592822693277680771078),(386,1013432526067826774),(387,93091900318794869966807076),(392,9335083945472294289560),(394,277330607695589446404865884176),(395,138004011778248),(397,1085469776657268881),(404,123709488029855),(405,3434459057080132688472545014616032333994704900),(406,13208364209366676987945),(411,67962460577096589955951829604918042644),(412,262463237633895815541051154436),(418,1008916275814670423),(420,11363464596172608667668),(425,11274756136),(426,14899929223),(427,13872496534515737878569),(430,1139547610425917592),(437,1135006621899997308),(438,623994626140779625236309573831),(439,8376907544552654404374835960995895),(440,11437260579666835849238),(444,819741999438700567),(445,16980517023),(446,732891937726584056802737004552),(449,1139511873076895906),(460,245448970716099484315695084093870213472595122262843410),(463,1085495618402238654),(474,215421213909605466986906886161),(476,15099961385),(488,65894242622850078675615876),(491,16712081637),(492,72845455256526777952116878),(493,8560329696077853892743),(494,17281748995341499459411999600389816328),(495,126035017979635242799349786),(496,105016045478050),(497,131951194325124),(499,103366958029716727928602697),(500,1080990367828746304),(501,35667259745789626152296489),(502,100617461948569),(503,131956832190683),(517,886400735609443500039457857577),(518,1139543212513747106),(521,1139543209024012450),(523,1013428127752880263),(524,76168968238295280820322444),(525,72544035530432054088155292),(527,123153691844704),(531,123709756727431),(535,255046176052530008154142220296),(536,108202661339699891323461673),(537,549700692145365843807275499662),(539,1139547057985871992),(540,8523220018653901873302),(543,1139534414944157855),(544,1335420),(545,14430101654),(546,7646725943237937982810621129187353),(550,80273342496835),(552,12618104422856315822147),(553,16980148412),(555,887298196832829572),(556,896305396087570564),(557,950348591616016516),(558,124804368744580),(560,138554573062256),(562,1459208065542299652),(563,1459221260285812740),(566,68010010372119423368839315),(569,8560320698774204096645),(571,13758529669),(573,1026932878649892996),(576,59489605733910268203474826212166672452),(579,886400735277397600362601693191),(580,139104395845791),(582,107899876279781799720288264),(583,17879282284589851341294027466993043548824199905592443368972313),(584,8043748802220925706402),(585,812120101421584155593287475208),(590,15503909071),(591,1080994217999245484),(592,860288146155643045),(593,1117010368754556953),(594,963883583378350214),(595,1035941177416278150),(596,1035945575865442438),(599,762647537981720837778584281129),(600,37056449636262464445415526573215416456),(602,8892375592454497796232),(604,138003609215111),(605,626473221542612510257459929129),(606,6653432566578965880624837587697668),(608,1022565072027804383796517068822),(610,693273021061361875310730199057),(611,2150098843603716459575852614696964),(612,1085481321193816223),(613,732891938021772502625274855441),(619,8301958157414907936913),(620,68009641311112967805321352),(621,8560320682280120287385),(622,15053020595190753755202),(624,923326993851793540),(625,16980386011),(626,932334193106534532),(628,9298244508218461790415),(629,136355549724792),(630,8043748803320638677191),(632,255046175978743030759926603796),(633,886468435123296014099766976591),(634,703177750449056501326776868884),(635,113643491687314119574593577),(640,7564052382712339865754),(641,123708816752785),(643,15906480276),(644,123709488251015),(645,1393949038524403711302006833300558317315342344),(646,118208439722049),(647,67103020796430335752716433),(648,13208332683068297371689),(649,9150485859658302169097),(650,732910375284255792036009287697),(652,2089338279360887753965761592606728),(654,9224335917139552092294),(656,131406069620886),(658,136904768413748),(663,51512453065616208219943843966514274335),(664,132506051010750),(674,7895909108658213396501),(680,1130507972356915223),(682,16913465584),(686,7416320788742475554964),(690,127008694231247),(691,69521167673658756234920070),(692,138550814466100),(693,828762948898046100),(697,54710313534170732180963468),(703,153824911597242194917143757599635736240136),(705,12617996333166656798742),(708,1906764406486890619787100750528532),(716,122059683651743),(722,126034354072488974521638953),(724,7895918115861831000198),(725,5829873724570430832665),(726,126035128804232467466305562),(727,14429888665),(728,14698324121),(729,15101255830),(733,15620214017937585642841472216059789332),(736,119687567288493311217205314),(744,1260133675804892021927565147198329748092755976),(752,120410952949910),(758,732894659248524227467590967313),(760,136347764326487),(761,1121498022309003316),(762,13208945173718608044105),(763,17281748958198159534392939240327659537),(772,59487455976779524802526060034153791558),(774,1013411083510341782),(775,8338874177855457427618),(776,68916151262439593802465437),(778,105015575683230),(779,99139185689483229163495449),(780,8892402629995650343087),(781,1080963426908545158),(782,1785000614852978234564148115701768),(783,125907571515539),(787,8523224525002509590663),(792,103366625961301252495368217),(794,2454429081983027260147209089753119),(798,40047699461570275235212125279616573636),(800,71939646596776410226475208),(801,1482899),(802,15100797085),(803,123709018071197),(804,1121528813668040776),(805,1080943079768596521),(806,13171245515396144726036),(807,1076477972511776935),(808,131951059410985),(810,132506251927697),(811,693273020434118525363209576453),(818,132506252337312),(819,1085494519158710445),(824,1031438677367398553),(825,59485224696296771090072243376925253698),(831,26598766346961997491544072),(832,1135037413527748797),(840,89618586804285),(855,9150634525732254580777),(857,1335417),(859,100063678767129),(860,17281748995341499459411999600389832712),(861,7646725943237937982812270396629017),(862,107599010140683813456879657),(863,15436906723),(864,124825391300854247923982358),(867,15101288638),(868,1085494518688964767),(871,93694961046367352297766943),(876,75868913773947637013864648),(879,55315034761450421757214855),(880,15089733919008555704326),(881,569520426900938313425690534038),(882,136355548954711),(883,1135039063399170220),(884,1135037413527748780),(887,824258247879999636),(888,1648379043718479918),(891,1031448572972048548),(894,132506252460237),(898,1080995317645164718),(900,1035953266741813312),(901,65894242622850079749456006),(902,1121498024322269208),(903,16783288437494988754339428668960571400),(904,68912350773729468183027737),(906,15369609364),(907,232759326963731770060076130335),(908,5679292592766212039651323606720537),(909,139102583849032),(913,7379346187416943075369),(918,107598382910851808959569961),(919,711647910324084761),(924,1906764406486890619787100750528520),(926,103366241058963),(927,1117015317564457080),(931,26296534901074886576562205),(936,1022418282630906004),(938,138554573062265),(940,14698143901),(945,126458199482487),(947,589389831148933593887071727187271079895062),(958,136904701288617),(959,824258248953766023),(961,1044949476249731207),(964,8523251546600273862791),(967,1017933926738911410),(972,89766579484050099280453673),(974,86871082541081),(976,1130504672009945140),(978,1135043461647171704),(979,1605811),(980,1017936125426655410),(987,1085495067304075400),(997,812120101569158100485778120709),(998,68623504908040331697814292930874253321),(999,1040435979809628329),(1000,1751936540138848260),(1001,3481897),(1002,14499438108649850052614),(1003,1787965337157812228),(1004,139101979844796),(1005,8892371100950639263808),(1006,1823994134176776196),(1007,1842008532686258180),(1008,2109620692288900960890302295777300),(1009,36573991003988746660413476),(1010,1117015866312695895),(1011,3514653),(1012,3547445),(1013,76171182117838041390915780),(1014,1769972931565568044),(1015,2089306092919866334079714331009046),(1016,124826092160020613624643610),(1017,108313439338637),(1021,3514649),(1022,3547417),(1023,3318043),(1024,3416349),(1025,1085498366040080493),(1026,3383583),(1027,3514655),(1028,255046176679795871702692831273),(1029,1212563),(1030,92363339276341),(1031,1008926177124515936),(1032,93696104744499372198453273),(1033,136901479104536),(1034,1794244),(1035,7342659925882862485639),(1036,8376927355219875934825392908984358),(1039,139103322202327),(1040,1040449725516685447),(1041,16711360564),(1042,3547433),(1043,14352044320389790793794),(1044,14499618272979467206722),(1045,1783483730447679532),(1046,132506655138011),(1047,1819512527466643500),(1048,131951596675096),(1049,882794597205459076),(1050,144296838723706290205792430200727596605444),(1053,2531609),(1054,1318510146938183532983522861252628),(1057,84628017435285879810891796),(1058,84931318742799567664070676),(1062,3547447),(1063,123708548292753),(1064,103367511405016790553796627),(1065,1013428127752904905),(1066,14093426709),(1069,119860593066117),(1072,3547457),(1073,732891939054826197901163962393),(1075,80273342496875),(1076,113643491678315167663718441),(1078,2454458795566247625189201516109844),(1079,15235317908),(1082,3481929),(1083,3514697),(1085,1026900988382969956),(1086,900800198816596040),(1087,693273020434064476669653205009),(1088,262470492037476332793191841836),(1089,80273342496832),(1090,1134987379439861884),(1091,8377249254085287559378848803184665),(1094,828761849185206425),(1096,693273020434118518765669982216),(1098,963850593599782998),(1099,6715326495144419672197),(1100,72845455382635813050351751),(1101,819735405523927094),(1103,3416421),(1104,1085498367650930864),(1105,3481957),(1106,84931318958998741278539844),(1108,69521167673662057521266822),(1110,3481959),(1113,107598678045244540498288645),(1114,15101288608),(1116,136904701050904),(1117,1035908187637710950),(1120,3481969),(1121,684627416702812184),(1122,1044962122311327951),(1123,1008886589873487968),(1124,8855419053362740609158),(1125,657604719426961424),(1126,139104395944136),(1129,113260906135695),(1130,7932987261437885997188),(1133,279804976653788186214161260582),(1134,51509978423460749717120252819319996420),(1135,1139543211976704148),(1136,18777130473263230519975806581998821396),(1137,732891938021772498227228360729),(1138,15571148963),(1139,257522661258232974810745610247),(1140,2535519094830290084594336279961608),(1142,5756032705080064180249),(1144,132506655170695),(1145,824242854582845504),(1147,19275996696640531701629421660118654981),(1150,125908712833230),(1151,1035946125218201747),(1157,93091900048575593386975273),(1163,1466516),(1164,657599221734547577),(1166,693263348105098293408602136584),(1169,83571205922840),(1170,1022571721747150195846537592854),(1177,86321931657268),(1182,12618036865012607426579),(1183,17281444722055918590855415388765945873),(1185,84122639171612),(1188,15369576611),(1189,1032473428561865710277509947433),(1198,1022614034150836707867652309014),(1201,118211393142934),(1205,711649014467035166),(1211,1683876422283803795685861525340969428261740552),(1215,13134545706772720951337),(1217,14942159953224739758086),(1218,14698602646),(1219,900803498021822473),(1220,255041944922882352690147565590),(1221,968356937307963422),(1223,123709756686490),(1224,1139543211976876213),(1225,8855450585157538005193),(1226,110511791440006),(1227,112713432211609),(1228,131956496474272),(1229,8560226112736668975239),(1231,136905372393641),(1233,2109620692288900960889202582781972),(1234,1459208065542299657),(1235,136354877857879),(1237,108202919607636519910301769),(1238,139104932987028),(1239,1134992872366907445),(1240,13208364209366677250121),(1241,1013431976379146400),(1242,693273021577906737622934560788),(1244,767558491468895913001538101270),(1245,1080930438539386967),(1246,100616656429108),(1250,3434472669205577010997255577311419462680887300),(1257,41376907162562861816404298637832355904),(1261,126034981293335217824931860),(1262,8302003219252859027591),(1263,138550612819992),(1264,139103255052384),(1265,8080529676185585819798),(1266,138555176222816),(1267,131956428742752),(1268,1080963974516187190),(1269,16711999657),(1270,9187564042126802657476),(1271,32702415023542671729326757736682542253991788879876),(1272,100063947661366),(1276,732894659211671279963491057700),(1277,68915560935102388437680265),(1284,732891939054790170753278222344),(1289,1117012568181407864),(1296,596756620361503886289763745926),(1303,1035942826683719814),(1305,7268841412844082880644),(1307,9150409303414520447096),(1308,732891635790277066021579030553),(1309,103366958002694580072947734),(1310,1040455223410835663),(1311,1026935627428962436),(1312,8560329696078257004680),(1316,8560329696077853819015),(1318,8892402627798036652237),(1324,17281748935912820717348933904443293704),(1332,85770296500252),(1339,127558718603397),(1345,93393320049403090404974596),(1350,15089828501747556081668),(1355,113643491687322915667615769),(1357,855784546662424726),(1359,15369216133),(1364,1040432131384615062),(1365,828761848849604741),(1366,855785096552554646),(1367,6936804533563372576901),(1368,6383316631413488566420),(1369,255044967753976253774043537433),(1370,118211594543302),(1371,3383639),(1372,1085495067505451184),(1373,12138380987250208456726),(1375,3383607),(1376,2547993),(1377,15973728467),(1378,123710025072775),(1379,65892360838755939798630540),(1380,123709756727446),(1381,19608019702233996458672799008914849800),(1382,19608019699756604890786126845876289553),(1383,12617996333166656643094),(1384,828761849185280148),(1385,2056340),(1386,16980476052),(1387,93694961032856553415680031),(1388,2072812),(1389,118211594150041),(1390,136351656124457),(1391,56826191963905616159858828),(1392,93091900048575592447320089),(1393,69521425950599287018160262),(1394,1013428127551529110),(1395,115462211281029),(1396,93091900048575593386844185),(1397,11363568183911840456729),(1398,833231906056503320),(1399,123708548309137),(1400,2089338279360887753966861708214294),(1401,833250047998459944),(1402,108203214782563847118823494),(1403,2072764),(1404,14094344345),(1405,93391917921215851992055840),(1406,16980517093),(1407,13154820243),(1408,132506252460233),(1409,15100797081),(1410,833250051756556328),(1411,15101190304),(1412,16711999689),(1414,255046176938117856474140295190),(1415,2548021),(1416,945865335302799494),(1417,137455128600766),(1418,15101255888),(1419,828762948696793238),(1420,1049404690586402856),(1421,1121506268646277172),(1422,8707894651363880632489),(1423,833250047998476328),(1427,14094541001),(1428,16980476092),(1430,11437373169657520111635),(1431,72845344589573134576918664),(1432,693275741144415467583859531798),(1433,2072749),(1434,16980517069),(1435,13758963860),(1436,31133566412668951580811305),(1437,132506252288160),(1438,136355548766273),(1439,138551150108828),(1441,255046176163273525740431646761),(1442,13154623641),(1443,103366442524819),(1444,896315842521899142),(1445,7933005284632488460420),(1446,57732960210173972947640468),(1447,14430101705),(1448,6789217058628868120709),(1449,1761428),(1450,7221300421399992346251369870688261),(1451,125907571744921),(1452,9335137996365948010660),(1453,105015844151461),(1454,3416373),(1455,1116972980930379896),(1456,11437373174605322559519),(1457,1121528808567537688),(1458,8301863584571713593492),(1459,112713432014995),(1460,16980025501),(1461,105015642783906),(1462,9335133491666540486862),(1463,725165861937872960),(1464,7785431311701242953865),(1465,16711983305),(1466,123709957595289),(1467,3383655),(1468,1040449725516660871),(1469,950360688727212182),(1470,968375087236694163),(1471,2089338274222657872699507758735368),(1472,123709018071193),(1473,8264974595073636040744),(1474,76171219038349435975893189),(1476,123709488251030),(1477,14899929238),(1478,93996048654502607250948104),(1479,999917325649092740),(1480,10957636226550998532116),(1481,1139548160786202828),(1482,125908510998661),(1483,123709018071185),(1484,164716274055689075976225277806899823321110),(1485,711652310518341665),(1486,16980492510),(1487,72846230222466248552849548),(1488,122060220416132),(1489,14899929250),(1490,1139514621721690274),(1491,6789226077374270161046),(1492,93091568025198314727579684),(1493,828762948898160788),(1494,11437445230550093045801),(1496,62871706505693199774892168),(1499,1126024165750956215),(1500,3514711),(1502,732891939054749636707565772838),(1505,75262642718388286111776792),(1506,93091014645392451370721300),(1507,107598124629397786098835497),(1508,594281345004146879235148103814),(1509,1085498367650955437),(1510,849258302821425414186044153894),(1512,138000387637410),(1514,4503148070659668846165739286274198),(1515,8052963399303364421297108674592772),(1516,7895918079571503816727),(1517,846777897297813668),(1519,1121496924677243028),(1520,2352977417766710846771277022306323),(1521,9298194951023394496617),(1522,851279847053607069),(1523,9298194966416557285481),(1524,8892375605650247983280),(1527,89464680070542517336350758),(1528,1085489568269303970),(1529,136353804632183),(1530,105015642783865),(1532,75868876875959185482023074),(1533,1121499673590669476),(1534,756683907134595081),(1535,1121500773102297238),(1536,8892267504963593543820),(1537,85768416796697),(1538,465545827166514644037136952800634645184599),(1539,8892267504963593543837),(1540,84630304899105563357683734),(1541,93694961046367352297668639),(1542,16980492478),(1543,881448370804924729788666880045),(1544,93091900066591091609247764),(1545,8265109703064537825376),(1546,139103657795686),(1547,99139185621925386462478344),(1548,7932955736241568268423),(1549,15101255887),(1552,103367511535621730644574230),(1553,85770229178396),(1554,732891031327367257607480066056),(1556,7379409246058533036055),(1558,123709488210121),(1559,1135007168165584950),(1560,9297807599670575439881),(1561,732891031327367257607480066073),(1562,137454121574547),(1563,130856783405215),(1565,13208332683068834390054),(1567,732891031327367257607949852680),(1568,93696104744499372399837215),(1569,124258908332187),(1571,702630265642000437),(1572,136904768397465),(1573,76169374120719644240347284),(1575,1080987064260624449),(1578,19275996696640531701629421660118761508),(1580,1044962122310688903),(1582,139104328908948),(1584,2039865),(1585,963859941059395735),(1588,8301940165559205372040),(1589,2150128559605231334346751075393563),(1591,1085491220154261664),(1592,963857191877664901),(1593,6936754982421794029713),(1596,123709756727494),(1598,14430027926),(1599,900799093062967305),(1600,137454054523039),(1602,7626809993203583535348545699192873),(1603,100063611658294),(1604,896317493198864519),(1605,136355548995704),(1607,132506251952273),(1609,1117016416337526904),(1610,131944684003345),(1611,828754151395762311),(1612,9224421497627167219846),(1613,123708817088672),(1616,132506252402889),(1617,1085491220154278048),(1618,1085491219684516000),(1619,569509848836932697064733999257),(1621,1071983720074371111),(1622,93997782959210404992327709),(1624,846777897163571353),(1628,107601666485341776270606372),(1630,1139548160853319868),(1631,139103321907359),(1632,8855401035659521876039),(1633,115461875736729),(1634,103367511418528140332621849),(1635,139104395829449),(1636,1071983718196297894),(1638,9335178533160573739168),(1642,9334903782793958301858),(1644,824258249356419222),(1646,8892371098750474584199),(1647,6494006103054195196039),(1648,1117002664724062233),(1650,6789226075725002719382),(1651,9297978754048064987190),(1653,9298194926832661831741),(1654,9298059818841827450941),(1658,8892371097099261198495),(1660,1130533264211607716),(1661,999894786331918495),(1662,125355601207437),(1666,7626809987158954437275400899592257),(1670,693273021577870709375000322056),(1671,138553766912117),(1672,132506252460239),(1673,16175079631),(1676,7379517371482253041727),(1678,9335178533161177743570),(1679,139104328909010),(1681,9298185943824139755625),(1683,287228385649131817761157406740),(1684,6789226075723727536263),(1685,1085494518957400233),(1686,3732416506929978754610264835981447),(1688,846777897163571333),(1690,2150190453584585897409895756611588),(1691,16980361406),(1693,9150670547930928717944),(1695,16778125407),(1699,1117018059497611305),(1700,139102650876063),(1704,725166955476254736),(1705,14094344349),(1706,70126147096801536703266948),(1707,886400735277397602011667947561),(1709,118211594543305),(1710,14094344325),(1714,107599010100150317097787465),(1715,119860593524800),(1719,3813588059840100953665745196412329075820142596),(1720,8892375602350102446216),(1722,9150553421901131186296),(1723,262463237744553761983627837444),(1724,1139522868192993376),(1726,8412679160296561352741),(1729,14429888669),(1734,20106967047813607907177487843408920584),(1735,139104396042430),(1736,1085495069048963248),(1737,107598678076773038438522948),(1738,68627683121560512525266279196591964182),(1739,1135012121739755550),(1742,16711590041),(1743,8523251546600273993878),(1749,84930876002923001273434120),(1750,17281748935912820717339922856696512520),(1751,17281748935912820717339926705188536328),(1753,1085495069048881318),(1754,93091014604860055328464916),(1755,16912425057),(1757,139104395993295),(1758,139104395911375),(1759,139104395632813),(1764,981902380337037398),(1766,968389382095954055),(1767,136347831435361),(1773,1130534363924848806),(1774,8412697195593711812805),(1775,16711606453),(1777,16711606425),(1779,1071984270166966470),(1780,2941239),(1782,17281282455350844531259953460212400136),(1783,299616552193145467007030992916),(1784,1761476),(1785,16712081639),(1790,1135017063770292289),(1791,127008492732591),(1792,108202698242201285109932073),(1794,4624854909797813294788254985568404),(1796,103915929854108),(1802,138554572021825),(1803,131949784735808),(1804,16913399905),(1805,1080995317645164735),(1810,1031427681043259561),(1811,7564011834922329342097),(1812,262474118076966323544475885574),(1813,1135024760351801409),(1814,1080981564823355457),(1816,72845455265533977341075596),(1818,6789217068525882196125),(1819,1067478469435760772),(1822,60819442201985711515046592591381970990),(1823,74961850249151015686406264),(1824,93695551342177711003418671),(1825,9224444015624163000482),(1828,14698602694),(1829,16912425073),(1830,1076486768202145926),(1832,981886983952621719),(1833,828750302635163781),(1835,108202919607636518030991401),(1836,137451705589927),(1837,1035950524204638342),(1840,13490135173),(1841,139105000104165),(1843,115461875736709),(1844,123156577591336),(1845,828750302635262087),(1846,68915560935102388437680260),(1847,8892375604550803300525),(1849,1085497268072390820),(1850,1134999471584190504),(1851,824256599485046934),(1852,52896666541324006669254792),(1853,68915449876284992362192921),(1854,8449437547608159789189),(1857,11437373172956055117849),(1858,2231322579063310946033274303594518),(1861,1720389),(1862,15369650377),(1863,122058542817455),(1864,1035925232349929606),(1865,124523196739434889154707464),(1866,131956428709953),(1867,118210789040263),(1868,107598678099293235598630948),(1869,123709957988553),(1872,1135043453593198657),(1876,1720453),(1878,132506251894929),(1880,693273021577830175329086578713),(1883,828750302635253896),(1885,93695551328666361425813529),(1887,132506050871471),(1888,13490167941),(1890,136902687924377),(1893,1085491220153893009),(1896,137455128600798),(1897,1121496924677243037),(1899,14429708441),(1900,981897982155882520),(1901,130856984895678),(1902,132506252337342),(1905,139104396026044),(1906,1013429776953188487),(1909,125908175888532),(1910,130856984756383),(1911,132505044238495),(1912,14899929286),(1914,113643491687322916674248729),(1915,67963718123630520544414784668303507460),(1916,139104395583647),(1918,2924853),(1920,1035949974515990728),(1921,9187325324955051303060),(1922,16712081609),(1923,20273120547284908781218140492195577876),(1928,15100272721),(1931,108207678930658481849253958),(1932,16711999717),(1933,15235391689),(1939,15100870713),(1941,9335137999112780685444),(1942,1080963424491937820),(1947,1761413),(1949,53803323994527478711566364),(1950,1080930435384918046),(1951,70124486754712069675851909),(1952,1085491218744598681),(1956,2150190453584401461496005454520324),(1958,72846082459332233862955144),(1959,16845930644),(1960,137454054465695),(1961,132506251944081),(1963,139103322169534),(1964,1035941177416278183),(1967,950360688592978068),(1968,130856783372447),(1969,1085494518890291359),(1970,93091014622876103306788905),(1972,101167352012950),(1976,684615316571127832),(1977,8264573720276410548248),(1978,8892375602350102462660),(1983,824258248752439446),(1985,132506655170758),(1987,1085491218744582297),(1989,105015642783808),(1991,1035923583082487951),(1992,981897982156013608),(1993,9335183037310225391812),(2001,6678424000340991131676),(2005,1135026966690889852),(2008,1085494517078237350),(2013,107598678076772488547999780),(2014,1139532763663589534),(2016,14905446628856040955950),(2017,6198808639032118452264),(2026,5608458752490387791896),(2031,1013398437112578076),(2033,1126026365042745478),(2037,1139548156826337442),(2038,6678405983748827086872),(2039,139105000005837),(2040,8264965591174996852832),(2043,1139548157497499810),(2046,57732997103667068974366868),(2049,8892375605650314879142),(2050,75868987583445777339760802),(2052,9150598493085333971064),(2059,1117016417612955768),(2063,20273120547284908781218140492195332115),(2065,60150848751903525773131908),(2066,9297983259302731743356),(2067,596757225119557095734436561030),(2068,74962293160180313788874872),(2069,132506252320928),(2071,693273021577870709375000322068),(2072,126456051982423),(2081,716156463525953600),(2088,9187527987482803634230),(2089,16980238526),(2091,92362802372633),(2095,1139543208554152093),(2097,9150296695277598482455),(2100,11363739317949035880468),(2103,123709756276895),(2104,9335137972723360481437),(2107,3874101184638529718682525918035988),(2110,8264843959344669401113),(2111,1794196),(2112,1121528258879160374),(2116,1139542662556663982),(2120,1004414880512729160),(2121,693273021577830168732083888135),(2124,1139548160786202833),(2126,123709018054809),(2131,9335137987016877424799),(2133,8781695141208057848015),(2140,69121965406459675224003245069211983910),(2141,18278994567678179608431527191204118550),(2142,1130507972356915350),(2148,762606125114837128110189740037),(2149,702645111263600673),(2158,65894058146376852752597022),(2169,1286291),(2177,8560302670631463428232),(2178,9150292207624044707960),(2180,1085491220153868433),(2182,125908712800453),(2184,136343267483673),(2186,103370942634526338850676758),(2188,139104328687764),(2194,1008890439170834528),(2195,62870046294216368882516103),(2198,14631420108),(2199,1085491219885859022),(2203,1605653),(2205,93091014622876103441031209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742959 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ba37fc6ff1db5 0x1ddc50a85f300e2 0x46469b89e51612 0xc3c78c8a1b0cea) (w 0x27922f9cdf31446 0x367400c807b025e 0x286c33a8a1500e2 0x285c58489c1061e)) (q (w 0x3f7c47d85f30baa 0x270451189d3041a 0x3c646f986c70232 0x644f2412f8dfe) (w 0x25e44b7830f8f7e 0x25e22f9c5d50bba 0x34dc4f28b750f7e 0x37cc09784290be6))) (q (q (w 0x2782097c4210232 0x29e43df89e51a92 0x10a44b884211be6 0x22e409781191432) (w 0x1efc4f2412f93d6 0xff457d8f648d8f 0xb2453049f383ba 0x27cc4a8801913eb)) (q (w 0x4641cd830d0662 0x29e453887bf13ca 0x1464c49f39432 0x4ec2f481450b26) (w 0x27cc4b8801914c2 0x27943c287731612 0x272c6f98a790f7e 0x28643bb83cb00f6)))) (q (q (q (w 0x4bc45c82ad1e32 0x192c225413b93d6 0x26b20a2c1d7041a 0x94301459382ee) (w 0x1ddc58485930c97 0x29aa2c9cf191be6 0x17f42ea85f316c2 0x2d7455f8859028a)) (q (w 0x37cc542913b1072 0x27941ff8f270232 0x4ec09789eb0b26 0x27520a2cf191172) (w 0x208c4f581451be6 0x164c4f287bf1172 0x17f20a2c8b90276 0x3d9420385f39fbe))) (q (q (w 0x8bc30988a70fd2 0x288c50d86c50cea 0x285c6f985d51e32 0x46419887370eda) (w 0x173c4e947378ebe 0x21667ef85f30bb2 0x2b5c2fe85dd12cd 0x16cc2ba8a1702ee)) (q (w 0xdd4396811508be 0x20e441f8abf1146 0x21642038f650eee 0x1cdc08c8331025e) (w 0x1b1445c813b1e4e 0x27ac0a289c10cea 0x4bc6f98a22825f 0x3c6450d412f828a))))) (q (q (q (q (w 0x22e44118145025e 0x4bc2c98a26825f 0x4be45c813b028a 0x5bc07c8b7908ad) (w 0x157c4d68df11d52 0xab43bb8019142e 0x208422b413b944e 0x2d4c6f88ea901f2)) (q (w 0x1ef409d41458abe 0x24846f9812f1446 0x5be62c8a488277 0x1ea1bacf0300f5) (w 0x37cc70a41098212 0x5122c9c12f0276 0x647164145855a 0x164c6f9813b025e))) (q (q (w 0x1f4c5de412f828a 0x4be09788b88277 0x1c2a0a2c12717b1 0x15062a085371dca) (w 0x11621e8c00b07a1 0x3f0c4ec459391ca 0x1cde73d89c88e17 0x1ef650c86c714f1)) (q (w 0x15bc1ac8af71c32 0x29e242cc7770d16 0x1a2c50c8a61061e 0x1cda187c8590abe) (w 0x157c1878e190032 0x1df4097811910b2 0x2862187c6870d16 0xc3c3b946878d8e)))) (q (q (q (w 0x285456688fa861f 0x137c2b281ae8d17 0x2b2a2b2cf19061e 0x17e430185bf03ae) (w 0x158423b8d668e6f 0x1c4a42ccd5d0222 0x7ac460868b1a7e 0x325442189470ff2)) (q (w 0x15d447d80e5021e 0x359c2948a3f0a92 0x1d2c2ab85610e6e 0x1db442c80731446) (w 0x1a2e50a859f024e 0x1cdc42187411149 0x15bc22f8a3f01ca 0x49c2cf868b0ada))) (q (q (w 0x28540398a1b0eda 0x17545d0468b90b2 0x21643458a170e27 0x286c511875d0d8a) (w 0x4a479381191382 0xd744f28f191be6 0x17bc3be812f02b6 0x159418787730cb6)) (q (w 0x1cde3df8a6a8d17 0xc3c6f981290e26 0x83c16b8cfa90b3 0x152427e84fb0126) (w 0x43c1ad83590e02 0x20542ba8ac30022 0x17e42fe8a3f0ada 0x4a43be812f02b6)))))) (q (q (q (q (q (w 0x190c1f185651e32 0x1b1a049c30f1be6 0x296a40ac30f0bde 0x20544bc89d5033e) (w 0x216404985bf0bba 0x27946f98f270232 0x1df4097815b06ba 0x24e345830f0bde)) (q (w 0x15842ba84771bb9 0x15940498d5d0222 0x24e03d8b091e32 0x357408880331ebd) (w 0xd7638589c0861f 0x159650b8401129d 0x2322049c0930eed 0x2b0c2b7468b8022))) (q (q (w 0x1a2e00a868a8e17 0x2752281c20b0a05 0x23723bec9c10f7e 0x2aec2494815957e) (w 0x1ea2e1c5c308fe 0x43c03d485996d2 0xf4600883d0914b 0x2b6417a86dd0609)) (q (w 0x1cc38748b9933a 0x1ddc34983ce8e1f 0x56c08c83690ee6 0x24e0498347025e) (w 0xe5c0b2883b1821 0x3440df818e8233 0x8b410a8bd70ab6 0x20bc09187ff02f2)))) (q (q (q (w 0x167c1b480011056 0xddc1298e83156e 0xcc4093876d157e 0x173c34540d1872e) (w 0x48e28185fd160e 0x342097c1d90231 0xcc4574875f1216 0x1b643d940d1872e)) (q (w 0x296a0bcc5d50f62 0xf2403d418f8f7e 0x94e0f688ec837f 0x15ba1e4c25913f1) (w 0x1dda01ac787006a 0x173c1f7469395da 0x8d44d146d98126 0x1e1e8868df0846b))) (q (q (w 0x179455a851f1739 0x20ae698807a8fff 0x3e42287c5eb0a1d 0x40ac301853b116a) (w 0x136e23784da8bd7 0x1ea417c68d17d1 0x1d7c07048c19b06 0x23262ea8ba281c3)) (q (w 0x174c68848dd9302 0xc4c3668c0e91cb 0x112c8178983106e 0x130442b87f5113a) (w 0x25041ae89610852 0x1bc5fe820b040a 0x239c103850b04ba 0x27041a989c3024e))))) (q (q (q (q (w 0x1d740eb84830b3e 0x24c4e7860513b2 0x177421e839e86bb 0x25041058bfc91db) (w 0x258409089890a16 0x26fc6ef807b11da 0x1a5c0eb89cd06ba 0x271c3b985eb0cb6)) (q (w 0xd4c4e1891b1e0a 0x1df43df8093139e 0x27044e4801913b2 0x171c2e484dc86bb) (w 0x201c12f80ad0fbe 0x212c5788309012e 0x1d1c07980eb108e 0x349c5b08429025a))) (q (q (w 0x27344b088f51282 0x271c101820d0412 0x1dcc78285eb0d2e 0x273c4e883531386) (w 0x27041ff875f0126 0x26fc3b78b050662 0x1df41ae8777078a 0x23744e4801913b2)) (q (w 0x97e0c587f0815b 0x2722184c7bb1381 0xc244ec801911ba 0x39a4056c0ad13ae) (w 0x1bec30c87ae8613 0xd762ef8f0086a7 0x3c146de80931f22 0x272c4e087c913aa)))) (q (q (q (w 0x272418489d7015a 0x1f244ea8b350032 0x39d405689cb1382 0x2b605689cb1382) (w 0xd72184cbff00f5 0xcfc03d435d89ce 0x13761e28d28867f 0x11da087c10f0ae5)) (q (w 0x10f40e84477820e 0x15ce09687ee89cf 0x1ea207c40f00f5 0x8ec03d4245848a) (w 0xf2e1e5807a8477 0x1ea1afc35f00f5 0x2aac03d436386c6 0x1866556807a8bd7))) (q (q (w 0x1ea1b0c36100f5 0xd9403d43bf877e 0xd9e1b3807a86cb 0x1ea3becadf00f5) (w 0xd1c08947ef955e 0x42e085807a8227 0x1ea07dc0fb00f5 0x3fc03d40f781ee)) (q (w 0x416082807a81ff 0x1ea1acc35900f5 0xd6c03d41118222 0xf1e1e3807a86b7) (w 0x1ea120c24100f5 0xef403d43bb8776 0xcee19d807a877b 0x1ea19ec33d00f5))))))) (q (q (q (q (q (q (w 0x90c03d44098812 0x91e123807a8487 0xf3a1eac34707a9 0xd1c12543cf868e) (w 0x1046208807a8497 0x1ea46ecaf900f5 0x2fec03d48ed97b6 0x246e5f2807a91eb)) (q (w 0x1ea4a0cbdf00f5 0xfb403d49619892 0x2606661807a87db 0x1ea4d1cad100f5) (w 0x2e9403d49bf9896 0x270e66a807a9383 0x1ea4e3cba700f5 0xd1c68247518ea2))) (q (q (w 0x27364fd807a9397 0x1ea4e7cdbf00f5 0x190c03d49d1a14e 0x274e573807a8c87) (w 0x1ea07ac0f500f5 0x86c03d49d59c6a 0x275e702807a8437 0x1ea4eccb5700f5)) (q (w 0x16bc03d49eb9cfa 0x27ce79f807a8b5f 0x3552446c88d00f5 0x2eac03d49f9868e) (w 0x28ae769807a93f7 0x1ea522cb1100f5 0x2d2403d4a4996a2 0x2aae733807a954f)))) (q (q (q (w 0x3822556ccd900f5 0x3cb403d4aaf868e 0x2a6e54d807a9577 0x1ea55ecf7f00f5) (w 0x3fb403d4acb9f7a 0x2aa6554807a959b 0x1ea0c9c19300f5 0x389403d4ad19ffa)) (q (w 0x2b9e5a6807a95bf 0x1ea574cfa300f5 0x38fc03d41018202 0x11ce239807a95f3) (w 0x1ea20dc3470835 0x1f3c03d49919322 0xc461a383108f9f 0x1ea308c61100f5))) (q (q (w 0xe0c03d44138826 0x2bee7f5807a8707 0x93a582cddf00f5 0x32c403d424f868e) (w 0x10661a384189613 0x1ea3bfc77f00f5 0x1b7c03d4b0b9cda 0x2bfe57f807a8dbf)) (q (w 0x1ea588cb4700f5 0x15ac03d40d981b2 0x2c865e4807a8ad7 0xf2591ce6f00f5) (w 0x186c03d403d868e 0x52e1a3814a8c37 0x1ea150c2a100f5 0x9f403d45b18b62))))) (q (q (q (q (w 0x5660ac807a84fb 0x1ea592cf5f00f5 0x35403d406380c6 0x2cae73d807a81ab) (w 0x1ea4efc9df00f5 0x1cf403d46ef8dde 0x5c60b8807a8e7b 0x1ea1b5c36b00f5)) (q (w 0x199c03d4997932e 0xc3e187807a8ccf 0x136a5a0cd5300f5 0x43c03d4347868e) (w 0x43e1618a6c80f7 0x32f226dc06f1121 0x18b2448c6971f26 0x2d1e369872b09f2))) (q (q (w 0x43225a4c3d714d5 0x2c86e4b4d81e2 0xa0457b4b518022 0x29ac532830d1d76) (w 0xb2140c4290126 0x44645524b57935a 0x1e442aa4b5796ae 0x2b825abcb5716d3)) (q (w 0x176474d4ae19dfa 0x2cdc5ab86d90d16 0x14de29b899296af 0x264e48d8c730325) (w 0xd923e7cae70f9d 0x3baa204c33d0812 0x13c5538b210e9e 0x133657f84cd09aa)))) (q (q (q (w 0x2c865129111205d 0x2a925bacec12209 0x2e1e00c8b798f82 0x2e8676080fd09c1) (w 0x11b60098c2d08d9 0x17e42a7820f0bf9 0x3b04730800b0b9a 0x30b42af88530652)) (q (w 0xca465083e28653 0xca6236855f1b9a 0xf8a236cea9049d 0x13b42c8454f9602) (w 0x214c20b81511592 0xca661683290abe 0x34c5728ac90029 0x3aa42a74417985a))) (q (q (w 0xca42eb819d0abe 0x4fc4ee419d882e 0x3e4156856d08ae 0x30b42af815b1cc2) (w 0x4fe2af856f033a 0x85a0cec1ff18dd 0xaec60743298b7e 0x1e2c2ef87ac8577)) (q (w 0x4b42e28b0c882f 0x3cdc7958df089db 0x288a2a7c13f0f46 0x19dc33e8a1b0fb6) (w 0x26ca2ebc093144a 0x21140b246778baa 0x1b4c34c86248cfb 0xf5c39b484588d6)))))) (q (q (q (q (q (w 0xffc3d18a6e90a7 0x744bf49b387e6 0x2a0c3e988a3050e 0x1b0c4d9913b107e) (w 0x76331825901ae 0x744d9cde313fd 0x24c53289c91afa 0x208c53681cb14c6)) (q (w 0x285c5368c6114da 0x22e44298a6e803b 0x76536801d142e 0x29820e5c1cb14d9) (w 0x3c1452748538f92 0x332564ca6d13bb 0xcc46da897f0046 0x29b43e48b488047))) (q (q (w 0x20fa066c01d14c2 0x12ec25784470276 0x33453189b304b2 0x29b40498a650f0a) (w 0x3360e5880d1392 0x38aa022c4230089 0x33600e8a61019a 0x19a43378ac914d5)) (q (w 0x29b40498a65019a 0x29b441181cb1392 0x6416140cd942e 0x72e00c8a6c8277) (w 0x135434484951fc5 0x187c5b8846f099e 0x111e4a4874b0abe 0x276401e86dd0aa9)))) (q (q (q (w 0x1a7434c844707a2 0x1d3c237867109aa 0x187c4a48b710ac2 0x1a7434c87a4807b) (w 0x158401e8541068e 0x1b9a223c9490c3e 0x2c7411f8d3b09f6 0x1d3c23786f71d8a)) (q (w 0x111e223803d0ac2 0x8b43a1840b1389 0x102e1a4834d0452 0x15041a386990ea9) (w 0x187c2b08949007a 0x145c1e84347888e 0x1a8458e84d109f6 0x2dc42b0874f08de))) (q (q (w 0xf601e861f1292 0x111e09d80190199 0x276401e83470abe 0x1eec50c403d9d1a) (w 0x12566db834794fa 0x44a268c7bb1241 0x15d43a7856314ee 0x1a6401e846f0ada)) (q (w 0x1f425a80108227 0x15844fc845b108a 0x15b454f90f30e9e 0x44c34c846f1292) (w 0x4429c899a8227 0x2bfc4a48832896b 0x1e0a27dc46f0226 0x274a25ac4b50a86))))) (q (q (q (q (w 0x13ea239c4730e9e 0x44c239846f096a 0x5144ff41138d32 0x584089414586f2) (w 0x158c2b083d08227 0x466093811886f3 0x205a1e8cb6b0f5d 0x36ac0b1447380ae)) (q (w 0x1b9227dc12704b2 0x14e609f8a6d0226 0x29ea2a0c3b31449 0x44c55085390f92) (w 0x424c3704539944a 0x1e147fb4337866e 0xe0e1df83828a87 0x15bc58b83d51149))) (q (q (w 0xd9230fc74b0e9a 0x1d6c0c34245848a 0x19c63ff8786830f 0x150c0d98aaf2111) (w 0x26408581ba8a87 0x1e00388968377 0x42aa344c5cd1425 0x1c45446a18a36)) (q (w 0x6fc3bb46dd800a 0x17740d9841a8dc3 0x9432585f915ee 0x963b986a5135a) (w 0x114c3cf87d9062d 0x24c01286e08367 0xb0c255836914da 0x2bc25840258032)))) (q (q (q (w 0x372401586030bf2 0x13fc71b871f0e3a 0x23342ba8ad50fe6 0x1ab442c841106b2) (w 0x1ddc3b981b3079e 0xda400c8a6d0126 0x72012c0250956 0x4ec00ec0250032)) (q (w 0x15d451986ee804b 0xce06a81090066 0xe1a057c42d15ad 0x2b206ac33b15ce) (w 0x34d4243413b95be 0xccc19a822d0816 0xd341a4873b0e86 0x2b0c2c743178cde))) (q (q (w 0x102e3bb85d506fe 0x102c1bf85211c35 0x293a205c0930eee 0x1dbc34b86a3003a) (w 0x10343b944118ee6 0x10464ce841113fe 0x6244a7899d20e1 0x293c03985a314c6)) (q (w 0x24a434b87110d46 0x1044530876f019a 0x1d845418ba88837 0x27fc20d8af6885b) (w 0x168c30e80f1085a 0x1a8c527807303f2 0x2984388827f1afa 0xecc34b8a630822)))))))) (q (q (q (q (q (q (q (w 0x29943b780cd1252 0x20d4612441b8126 0x1ff4412816b0cae 0x1e8c3618613114e) (w 0x106c1f983f507f6 0x35f43b080730b46 0x298c3888a4f0c0a 0x299c32d86970d46)) (q (w 0x7e40498a65145a 0xecc13f841114c2 0xfd63b780cd1252 0xfee07880670c39) (w 0x25ba1fac3f50ee5 0x20e455f88110912 0x27fc0498a650ed6 0x24a41fa80ad133e))) (q (q (w 0x2b2208c76f019a 0x285c1fa841b857e 0x10b650b8e2d07eb 0x26b457b85431999) (w 0x29841fa8093133a 0x22e43c28b05085a 0xa02216c42d14c2 0xbd42ee896f03c6)) (q (w 0x33449483b3133a 0x285c05683f50ede 0x285c429842d13fe 0x844140c3f514d6) (w 0x298445c801c8423 0x1ddc1e189ff0f92 0x293c14083f514d6 0x7650b876f0422)))) (q (q (q (w 0x83459d4211821e 0xfd62cc89928503 0x2b2027c04f18f9 0x90c056429d853a) (w 0x3dc19f83628487 0x114e6f48e00885b 0xd821f8c33d07e1 0xa41f143618e9a)) (q (w 0x2b2243ce6b030a 0x1b1406b407980f2 0x24c09a88fe8963 0x148668e879a826b) (w 0x150e4a28b4312a5 0x163e5008b4314e1 0x16661178b91187d 0x2b2325c10316c9))) (q (q (w 0x2cd440742998532 0x68c01a84908d47 0x299201ac4990abe 0x1dac5f986c58126) (w 0x99448d46e186d2 0xeec19d8043070e 0x26403f80c08087 0x4f409982ef12d6)) (q (w 0x1fe0218ca7070e 0x103c48d8bf5138e 0x2c241de83ed0676 0xfb447783bd0676) (w 0x246c5b5807e8dcf 0x25ec1ba89a30ad6 0x2ba447789330dce 0xcec1b483ed077a))))) (q (q (q (q (w 0xa473c407f855a 0x268c46181930132 0xe1c56681431282 0xcec1df821b0612) (w 0x27340604029887a 0x2d413282e50183 0x17ac4f580990326 0x5240a18acd1186)) (q (w 0x10f419d8b17070e 0x187c72c807a85cb 0x143c76c8375813a 0xab419d838f13c6) (w 0x1c0c42d461f887a 0x216a17cc75905f2 0x2643ac81c907ea 0x5240a18acd1186))) (q (q (w 0xa417283bb0c3e 0x1fc5cd88eb2196 0x75c0f981e903f6 0x1eec49b4029855a) (w 0x32fc4ef8b0500ff 0x31a172c0291256 0x2f0c03f40c78a92 0xefc1c5407f86d2)) (q (w 0x10ec268827b126e 0x34b203fc33b00fe 0x24dc47a83bf058a 0x2dac268840f0136) (w 0x16d43da42c58676 0x1c140088ac50372 0x30c190853d0a92 0x14c026809b19be)))) (q (q (q (w 0x154c5d880108373 0x14f400843219dba 0xc8419384d90192 0x2f4415983f10332) (w 0x14c138891b0372 0x1fc162838f009a 0x1fe48982ad0676 0x14f42a983ef0021)) (q (w 0x32626c80c9158a 0xa9417585b51c85 0x1ec0db8ac7158a 0x229400680bf0a92) (w 0x390c3c58010817f 0x442419382eb0a4e 0x30c04d809d158a 0x12c008c0c9017e))) (q (q (w 0xab4028c05100ae 0x79c475807f1226 0xb9448a81dd1ee2 0x2fe0eb80291256) (w 0x230a061c40f18e5 0x230463840c9a1e6 0x75c03f80bf0192 0x244c0148f711256)) (q (w 0x24540f388eb03ba 0x36c1f8407f85ca 0x1fbc1b082b31186 0x186402182650186) (w 0x244c5668ae701aa 0x8ec36f40bf8776 0x1d41c38b6b063a 0x1fc1dd80bf04d6)))))) (q (q (q (q (q (w 0x24540ee81e711d6 0xab40eb833b05ca 0xcec11d888c80eb 0x234c7a6407f877a) (w 0xf8c46384e50646 0xe1c09989bd0112 0xcec03f8b6b138e 0xef41f68029055a)) (q (w 0x25aa014c0750efe 0x1bba03fc8cb03ce 0x26f403f813301ee 0x1d4014877f07da) (w 0x2af464b827a8053 0x2261de807f955a 0x4f40998a4912d5 0x7c40ee88ef0112))) (q (q (w 0x1d41de83ed03ae 0x28cc5a240898052 0x5c4099813d002e 0x2fe1de8943030a) (w 0x1d40eb8089055a 0x1d41de802900fe 0x2d47c7402983ae 0x177421e81d31536)) (q (w 0xda4129893b1e76 0x7b40f181d70676 0x31c5a840758052 0xbc43d985cf0bb2) (w 0x9ec748843b05de 0x1ea03fc33b0dc6 0x2dac04d843b03ae 0x22639781e312be)))) (q (q (q (w 0x1cbc0eb807f071e 0x78c19d80750dc6 0x26c03d407f8052 0x1b8c4af8b6b0876) (w 0x14c008407b8676 0x1ec1c78473009a 0x1b8c397895f00fe 0xa40f181d70676)) (q (w 0x3ec4b5401180ea 0x271c573826b0bd6 0x2a6c58b8f690716 0xcec03a80110776) (w 0x203a008c02903c6 0xc242878a9b06ea 0x25c421e8e7713c6 0x444a889a1120a))) (q (q (w 0x7d40ad81d70676 0xa40f681e303f2 0x27ac05a80c08023 0xcec1c08e9104f6) (w 0x3fc404c810b0292 0x42c74782f880a7 0x246c1224075887a 0x72403a807b8326)) (q (w 0x42c4d0833b00a6 0x1fba029cff10132 0x10f402983bb0086 0x254448289711fe2) (w 0x232c7a983e28087 0x6740e8800a80a7 0x2aaa03ac5dd1dba 0x2e00585ff09f2))))) (q (q (q (q (w 0x1d2c005870300f5 0x242ee8c811dda 0x177403a81950216 0x50c029833b03ae) (w 0x7b400880430292 0xa40fa81f903c6 0x17ea005c43d03ae 0x263c5a885d90a7a)) (q (w 0x16a406d80dd09ae 0x257c0288c7112d6 0x275413280d480a3 0xcec02883bb114a) (w 0x2c39788c112be 0x78c0f680110086 0xa40ad81f503f2 0x1efc4ab400b83ae))) (q (q (w 0x24ec65f895b1ea6 0x44021800b04a6 0x7d40fc81e303da 0x1552005c1d70052) (w 0x4665f85dd0d92 0x25ea014c00b0126 0x24c1b481e31e7a 0x24da021c0290016)) (q (w 0x2c04980431576 0x121c0804043834a 0x10c1de893304c6 0x2c0eb833b0252) (w 0x394415483d08087 0x246c67e81b506c2 0x1ac49982630202 0x14606c833b077a)))) (q (q (q (w 0x140405085471801 0x1eb42078e51158a 0x33243a48b6b086a 0x54c02a80570cb2) (w 0x1bcc416805118c6 0xa400581d70086 0x408c4f980628087 0x34ac7d8868f044a)) (q (w 0x14613683bb0676 0x98c028812913a9 0x2c19d80430776 0x246c55883668087) (w 0x1461bf843b16d6 0x135c3ce8fd51229 0x1ecc2e785d9002a 0x1444eb891b0e02))) (q (q (w 0x34c09980db0f9e 0x75c19d80430026 0x56014800b01b2 0x10e0f681dd1229) (w 0x14602185ab1225 0x1440eb81dd017d 0x23ba029c029002a 0x2ba44b581f11492)) (q (w 0x14a02bc05103ae 0x189c099805700d6 0xda400a8051077a 0x56014800b0676) (w 0x14e0dd8dff1235 0x15e49b84d11ee1 0x10c005809303c6 0x10e01480150282))))))) (q (q (q (q (q (q (w 0x42c0618b6b00a5 0x24544af896b0e5e 0x51c0a780510086 0xa400a81410baa) (w 0x24aa00ac00b03ae 0xa65cd897103c6 0x29f2021c141029a 0x29ec029c9e10f76)) (q (w 0x54021809303f2 0x1f1c7b940438016 0xa40de8043126e 0x54005809306d2) (w 0x1ac13189d48087 0x2c19d8043077a 0x7cc0f4893a8087 0x3dcc0ee895080c7))) (q (q (w 0xda40ad83ed00c6 0x24aa031c043002a 0x18c035d0cb20fa 0x1aa00ac0150086) (w 0x2c04980510022 0x64412283e28023 0x73c5ea891b0c36 0x39dc2ee82210d92)) (q (w 0xcec21e87890872 0x2246cf891a8087 0x1cbc4af884f0c22 0x2aa406c833b03c6) (w 0x75c00580150086 0x694005809300ae 0x264c47540438022 0x6944958acd03f6)))) (q (q (q (w 0x389a02bc02903ae 0x203c3be88c70216 0x7e4482850f0136 0x64c48d805703ea) (w 0x10e473b89e30442 0x10c014843d0f12 0x540eb833b0022 0x24cc2b540118016)) (q (w 0x1bbc0084043877a 0x7744b54057802a 0x15c08280f7002e 0xfb41de86270086) (w 0xcec00580150022 0x25ec0f189368017 0x5604e91268023 0x5e4ac81ed126d))) (q (q (w 0xefc021c7c512f5 0x2ca416888ec80af 0x18e7ab8bf51386 0x10e02b87770085) (w 0x644b7895f00c5 0x15e4be8b0512f6 0x25ec02b87c712e1 0xd645a94057960a)) (q (w 0x15c3e389710a9e 0x2c144bd801912de 0x10e4be804312f2 0x1a2a02bc1a3101d) (w 0x922031c5df0bca 0xf4c58540758c16 0x39403a887b04ae 0x1dc446c87fd136a))))) (q (q (q (q (w 0x24c5af87570d06 0x21f42cf812b1352 0x3c9c22b8223015a 0x1d63b6815b06d2) (w 0x23643b383d30ad1 0x16844a4887b06ae 0x2b422688670ede 0x1e440ad836908ae)) (q (w 0x1ee44a8075024e 0x1d403d8f05136d 0x1d622b83e3112a 0x2d7c22b850d1319) (w 0x2c5203dc3e307ae 0x1ee09f807b147e 0x19842d288730361 0x267c0d39057015a))) (q (q (w 0x117c3dd89b7160a 0x263434882ad10f6 0x11d443e8019110a 0x115c03d889508d2) (w 0xafc4db407f87c6 0x198424184450ee2 0x1d41ce8fb11176 0x167c03f889b0eda)) (q (w 0x129411082ad131a 0x64442875d09be 0x1ec44a846910fa 0xf8c22b847510f6) (w 0x3c143598b5e80eb 0x1d423d845707c6 0x643dd888480eb 0x263403a83d716be)))) (q (q (q (w 0x1ec44a845707c6 0x1ee15f83e280eb 0x1d446387c11319 0x1ec056407588ae) (w 0x115c03a844080f7 0x1fe00c889480eb 0x1fc044c0751be1 0x1a9c056407f910a)) (q (w 0x26e3b686e08133 0x72050c54d0a6d 0x175418240b58032 0x3060498f00817f) (w 0xc1a061c10d10b5 0xe5489d40c78ebe 0x3563b581de8193 0x28e206dc67b10c5))) (q (q (w 0x165c24940dd8742 0x3ee2d3820081ef 0xf22085c5970b85 0xeb461941438736) (w 0x54e1d581868293 0x195a0b8c3ad1699 0x1d6c4e54187875a 0x64e1cd819e8323)) (q (w 0x1f82071c3a301c5 0x82c0914195872a 0x6662cb84ec8247 0x8720cfc10d0391) (w 0xe4c15e41a78cbe 0x863b08020836b 0x1c3a04ac75d0129 0xe5401141b7875a)))))) (q (q (q (q (q (w 0x6e63b78b568047 0x8520ddc3ad066d 0xe8427d41bd845a 0x73e1e680ac8393) (w 0x1a9405641d38ef6 0x77e18f80ac83bb 0x2b20f3c23d0159 0x1a7c05641e98476)) (q (w 0x7ce35480ac83e3 0x2b20fdc69b0159 0x1a5405642018d1e 0x8761e180ac842b) (w 0x2b2110c3230159 0xa3c05642238632 0x8ee14880ac844b 0x2b2045c08b0159))) (q (q (w 0x20c056408d811a 0x1f603e80ac8107 0x2b211ec2410159 0xeec05642418782) (w 0x92613280ac848b 0x2b2129c2670159 0x9b4056425784d2 0x8fe11f80ac84c7)) (q (w 0x2b2043c0870159 0xf1c056426584d6 0x6fe0df80ac84cf 0x2b2134c2950159) (w 0xa6c056426b8526 0x2b614b80ac84db 0x9ea138c27f04f1 0x9fc126427984fe)))) (q (q (q (w 0x92e13f824a849b 0xc92048c27f0121 0x9fc1e9427b84fe 0xa4613f86b0851f) (w 0x1aaa149c27f0d59 0x9fc047429584fe 0xa5e13f83d4811f 0xe6213fc27f079d)) (q (w 0x90c314429b8d6a 0xafe3e0807e857b 0x231c2bb80bf0b19 0x138422d8459057e) (w 0xb4412542bf9106 0x2852162c6250c52 0x220a172ca1b007a 0x2d7a175c9f704ca))) (q (q (w 0x246403f42ef8f76 0xbe6176827085e3 0xc1619d83bd1611 0x1dea15ec1fb0579) (w 0xc260e7830783ba 0x1d40ad82ad1065 0xc76782887c8633 0x3d2469a87811e0d)) (q (w 0x21cc44488510f96 0x167c24185190c0a 0x1cc2d285990606 0x1a5c0ee887d10f6) (w 0x1da43b98f050cb6 0x24c2b688bb0aae 0x1d7c1f18867089a 0x1fc1ff8089112a))))) (q (q (q (q (w 0xc6446188830752 0xbbc03a857501ca 0xc7203fc07f1106 0x230c1f1807b0256) (w 0x22604988bb0632 0x1fc0448b051135 0x1ec5af408996be 0x1a5c10f862880f7)) (q (w 0x117403a83e3057e 0x1d6044889516be 0x87e03f8b0516bd 0x17f415fc1c702a1) (w 0x157c2ea8b8902f2 0x231c1f187731e0a 0x1ec10f889b1656 0x225418c88c300ea))) (q (q (w 0x1d603f8b5f0112 0x3bdc45f407b85e2 0x168433981a70ab2 0x2adc49e848316ee) (w 0x13a42548f748113 0x87e36a8e72834f 0xbbe54c80931515 0xaca178c0931439)) (q (w 0x37a18ec1df0446 0x26426940df87fe 0x174c344431f811a 0x1b4c23a862c8643) (w 0x177483187388647 0xbc12543258b7e 0x1b4c3158505059e 0x4f403d42cf8a8e)))) (q (q (q (w 0x249a0c1ceb70306 0xcd41a743279852 0x65c724433781d2 0x2d3c02b81979d82) (w 0x16842d38a6114a2 0x2d3c407434f9342 0x1ea0cbc9a1032e 0x1ea099c13d0266)) (q (w 0xd1a098c1370262 0x2c3c064413793c2 0x2cdc0cb8136827b 0x65e1a7892b0206) (w 0x1ec437584212175 0x19b41d18259082e 0x4540a08a731402 0x177c3c5847d092e))) (q (q (w 0x24aa0a0ce49130a 0xd3c0cb834513ea 0xd3e3df8a7c832f 0x179455a851f173a) (w 0x73c3bb43619432 0x27943c28fee86eb 0x1f4c5f787bf14e2 0x29cc12c8bad1092)) (q (w 0x280421488230126 0xd8440783751bc6 0x25c4049835d1432 0x22b4011436195b6) (w 0x21245ae889f0fa6 0x7745d68023908e 0x24c53984290ee6 0x378c50043819432))))))))) (q (q (q (q (q (q (q (q (w 0xf5c53883810733 0x25c41b08a791046 0xa4c0e7436195b6 0xe0604987770ee6) (w 0x65c53d855f06c1 0x203c5b38b4a86c3 0x3b0460989850b22 0xd844d0855f1ab6)) (q (w 0xe860f9877286c3 0x1efc0ab43a394f6 0xcdc0af832a8777 0x95441287e90516) (w 0x3a6462a88a704b6 0x279456c86c311ee 0x181411787610f7e 0x29d45188b7314e2))) (q (q (w 0x29ec0498a730cd2 0x1822195c30d032e 0xcde31b86330c72 0x1ddc50c83910655) (w 0x65c53d83611256 0xcae0cb8a7b02ae 0x29ec1e0c3bb1431 0x27921e3c1970787)) (q (w 0x29ec19583c710b2 0x258c407432b832e 0xf264c289a10922 0x65c53d832b0741) (w 0x1dcc0ee89e68657 0x28043d48c18879b 0xeb42788b39065e 0x1afc56c8a7d079a)))) (q (q (q (w 0x117c88684ff14e2 0x15bc07288a50ada 0x11f47ac84a7101e 0x29cc63e8b8b0886) (w 0x157c049835d1256 0x18140ca83cc879f 0x23545388a010cc2 0x3942b6845f221a)) (q (w 0x26842f280c30ade 0x30e2af809314e6 0x30c5a9810d171d 0x24c1ae8a511342) (w 0xf5c62740c3879e 0x157c0618b40832b 0x188471b40c394f6 0x15bc56c810d0ada))) (q (q (w 0x157c06189e50ee6 0x65c53d83610656 0xd8605a89e48657 0x24ac2cf8a510786) (w 0x65c53d832b14c2 0xddc2be8e008787 0x9643b48abf16ee 0x40c59b8b9286ef)) (q (w 0x1dcc3c28f050d3a 0x65c53d83c713ca 0x18842c743c78786 0x73c1e5857507e6) (w 0x1dcc57b8ad9078a 0x24c53989e50eee 0x378c2c743cd8206 0x28641ba882307fe))))) (q (q (q (q (w 0xcac5308483079a 0xf1c528809314e6 0xf3e0cb8a7b0786 0xf3a0dec4230379) (w 0x120c1e68a19032a 0x24c539832b14c2 0x29ec1e183c714a2 0x1ffc3514195832e)) (q (w 0x157c3dd8a7d1d2a 0x29841ae8a19032f 0x18bc3b98a7b0fca 0x2084109432b8956) (w 0x157c1958a730427 0x12ac3b987e514c2 0x2d3c0a080568657 0x3241bb883880af))) (q (q (w 0x50633186050662 0x1dcc1bbc13714f5 0x29443b98a7b00ae 0x157c10940578656) (w 0x2d3c6de82908427 0x443424c86ae8523 0x4494609898518fa 0xa442b7856d1d52)) (q (w 0x15c2af83470426 0x1d209bc1370ede 0x84e3a9856309ba 0x50a148c39914f5) (w 0xdcc5968e41037a 0x20e441f8abf0fa6 0x964198876b074e 0x286434b8c4e8287)))) (q (q (q (w 0x22cc68c41bd94f6 0xdcc7828ed71146 0x29e4530883f1506 0x18140a080c9195a) (w 0x1d7c0de8a710f7e 0x28641d3895107fa 0x964198876b06d2 0x29cc0ca80570522)) (q (w 0xcae09b8a7b0126 0x5040648dbd0821 0x2cd44668a71101e 0x24c5398f0507ae) (w 0xe9c0ca895107fa 0x157c33843478662 0x29c401880b506e7 0x27941a38a7911b6))) (q (q (w 0xa4419882590656 0x24c5398a1907fa 0x254402b813714f6 0x9e41c34057832a) (w 0xc1469489bf167e 0x4de08483bd0676 0x208c53d85af00a5 0x29f202bc0571432)) (q (w 0x1eec72485df006a 0xe8c02989a1032e 0x29ec5c1877680a7 0x65c4668a7c8523) (w 0xd1453087bb1d2a 0x286402b80530522 0x3924593880e80a7 0x291202bcb4f0abe)))))) (q (q (q (q (q (w 0x157c4d080570932 0x1b74127856e80af 0x31f47788ab50bd2 0x129a0cbc0930abe) (w 0x93e26f856f0296 0x203c148c5e51745 0xd742af89a1049e 0x3aa4463424f8126)) (q (w 0x31f40cb814f028e 0x3aea195c55f049e 0x3a5c55f8a010852 0x34c0b188c70fea) (w 0x25c42b780e50222 0x31f477881150bd2 0xecc0498a730abe 0x47c5c6823681a7))) (q (q (w 0x408a08fc3b304b2 0x47c50083bf0676 0x17a42b7897101ca 0x129c060800d000a) (w 0x34c539855f1342 0xa440498a5100e6 0x25440f689a10656 0x6fc3bb40059256)) (q (w 0x47e10e877681a7 0x14069824f032e 0x65452885a714f6 0x1650c80531256) (w 0x68c1e4846d16a5 0x65400280570abe 0xf04528400580a6 0x34e05a8a7c80af)))) (q (q (q (w 0x168453d859f00ae 0x14c495800514c2 0x14e36d8726800b 0x60a02bc4531759) (w 0x8f41b341839ca6 0x3a5c03a4105820a 0x7cc3bc4075a046 0x1d3c1624195843a)) (q (w 0x562a58014832f 0x24c2af804f0acd 0xe241768278809f 0x7ce1a1814716fa) (w 0xe341c584a104d9 0xe3412482b2849f 0x9b66728b6b0682 0x3c14257814314f1))) (q (q (w 0x29c41dd8a7d0f0a 0xf141e58a01007a 0x24c5398a750eee 0xa320a1c3751432) (w 0x28641cc828d874e 0x29cc1ba814314a2 0x1dca0a1c8230126 0x1dbc2bb80d3037a)) (q (w 0x27ea069c14314e2 0x34c1bb41438486 0x12c13540d38aee 0x3fc03d41bd8716) (w 0x93e12782988523 0x192162c26500fa 0x65c2b64065927a 0x203a0cbc69d08de))))) (q (q (q (q (w 0x17c18a432b8bbe 0x3ac2638bbd050e 0xa1420183f705fe 0x2094064822f1b6a) (w 0x17e19887e905ba 0x268459a832b05e9 0x1eec53e89e11b7a 0xbd2119c2331432)) (q (w 0x36f459a8d670bbe 0x1ee400c82c30882 0xa72143c2330f8e 0x94c02682b303d2) (w 0x2f9c0898be2809b 0xb5c27e872684a7 0xa1c24a42d78db6 0xd5c02f88d8850f))) (q (q (w 0x400a02fc3af0cf2 0x288a12bc20104ae 0x8cc3e387c3050e 0x1c9c357831c8467) (w 0xdc12542878e42 0x157c3ff8b6c806f 0xb7611980190586 0x23948868b35035d)) (q (w 0x37c409f855f05ba 0x8cc00c82c3103e 0x443471b8ad8835f 0x207c2af81af147a) (w 0xb0c6f88f37027e 0x1caa0d7c2330032 0xb760fd86d503be 0x8cc1dc86b717e2)))) (q (q (q (w 0xbfe0d7876f0aaa 0xcae0fd82430c59 0xd162ea850915c5 0x8cc2af813f1a26) (w 0xd1e0d7876f0aaa 0x151c25b83791d15 0xd5e68985f90a52 0x120c119876f0aaa)) (q (w 0x235c43b8a9306eb 0x564161859d0322 0x6bc1a387630f76 0x44342ab856c86ef) (w 0x16fc2ec85cf0b02 0x2a4c241823306ee 0x16740c888cf156e 0x1d8c3dd81590586))) (q (q (w 0xdd21bbc1af068e 0x16740c888d710ee 0xb0c3b1815917c6 0x1eec5498a5f068e) (w 0x44dc0a94375835e 0x8242408c2308be 0x1564277902b0ce6 0x173c2c08fab0e8a)) (q (w 0x18141ba85bf0bb2 0x2ddc43b83771512 0x233c46b87e9156e 0x1674241819111b2) (w 0x2a4c52f8be302b2 0x392c3b785550f76 0xd1c3b182c3035e 0x54e0ad81c50466))))))) (q (q (q (q (q (q (w 0x41a41548bf113ed 0x21e407281ad0fd2 0x16dc2fe83570ade 0x151c6b3878b06f2) (w 0x15541198d130bf2 0x16c420381af0ede 0x17cc10185471ace 0x155468985fd0bf2)) (q (w 0x289c50a82330ede 0x16740ad82ad035e 0x19ac1a382c30906 0xd5e0a98a15143a) (w 0x1d3c05182cf05b9 0x1b4c2b685050212 0x11dc756910d0e2a 0x28e81582090a8e))) (q (q (w 0xe241c6834305d5 0xaa436d82870f56 0x56c1568b1f04da 0x23421bac9f711e6) (w 0xdd41dc84f70b4a 0x289c3b184070c6a 0xd1c16184830b3a 0x16fc50a8a1d0cd6)) (q (w 0x151c23b85dd12ce 0x28c50d902b1fbe 0xd5c2ec85cf1ace 0x8cc0d7876f0aaa) (w 0x2b443d7437582a6 0x3a141a98af30dd6 0x15d40968e3701c6 0x4244fb874b0ea6)))) (q (q (q (w 0x18141ba803311ba 0x40ac10480a31436 0x259c6b384770a8e 0x16fc2ee85d90b9e) (w 0x120c3ab866b06ae 0x28545138a1d0b3a 0x8cc0ad82ad02a6 0xb0c0d7876f0aaa)) (q (w 0x21ac23340e3868e 0x3ec0d881bb030e 0x8cc2ff82dd03ae 0x12fa07dc60b0906) (w 0x3ec29485531862 0x1ff443b8a0f17e2 0x2a5c46c88d70d76 0x1d8c3b785550466))) (q (q (w 0xb0c2418a4b0882 0x6bc3dd8a93068e 0x3d4c4884153876e 0x1ff436784c512fa) (w 0x1cc42c3888f109a 0x49c35d87710e66 0x1d8c3b785550466 0x2a4c1a382c30906)) (q (w 0x61e1db81af0f76 0x1fd46c68ab71841 0x6ee1db8d0d0242 0x3d4467c8eef2219) (w 0x8cc156c4e7087a 0xd4e0d7876f0aaa 0x1bc16e85531221 0x2c4be81bb00e6))))) (q (q (q (q (w 0x2fc412386d506a6 0x1d8c3b785550466 0xd1c16184830882 0x54c0d787bb1526) (w 0x1bac7b0897c82a7 0x2ddc3e689b11a1a 0x181446c88cf0ffa 0x54c6878a890ee2)) (q (w 0x292c1a387630586 0x61c50783b71526 0x343a0a9c7bb035e 0x6443b882450286) (w 0x2adc03980e5119e 0x48431881bb0b12 0x16fc2ee897d03c6 0xedc0c38a0f02a6))) (q (q (w 0x297c5f189230906 0x6bc11987bb1526 0xb0c07182f30ec6 0x1bc47d4153868e) (w 0x3ec2948553097e 0x1ff443b89f717e2 0x2a5c46c88d70d76 0x1dbc2aa82330762)) (q (w 0x28441798763035e 0x120c0718921131a 0x287433583470586 0x1dc207dc153142a) (w 0x19ac4fb86b70d76 0xb740eb8b98830f 0x155411982ff0bfe 0x3a4a0c8c1af0ede)))) (q (q (q (w 0x23ec3c5806f12ba 0x14ec2a385531ace 0x259c09081910a52 0x8cc07d824706a6) (w 0x2fc436a866b0906 0x24845138757030e 0x38c1798a15143a 0x26341a382c30ec6)) (q (w 0x6bc3b7855502a6 0x12fc279808881f7 0x1f3443b8d650f96 0x235c44f8ab716ee) (w 0x19ac24188d1119e 0xbac0de40898c0a 0x7a408880ff00f6 0xe441dc89a303be))) (q (q (w 0x22477a87710676 0x8cc5f880fb1436 0x2844725876f0aaa 0x61c1b4866b131a) (w 0x28744908a270eae 0x38c1798153142a 0x6bc1a382c30ec6 0x4434369832a8113)) (q (w 0x3e2c36d828681f7 0x26c40d486eb086a 0xe441dc80fb1436 0x233c77a87710676) (w 0x151c4458ab7115a 0x173c4b38d670c62 0x2242df85dd0bb2 0x120c3ab866b030e)))))) (q (q (q (q (q (w 0x289c4c68a1d1242 0x38c1798153142a 0x6bc3b785550466 0x2261a387630586) (w 0x15540448b010465 0xe32071c1af0ede 0x283c117830b20ee 0x1ec693809900b2)) (q (w 0xeac4d789110f6e 0x5b40ba817701f2 0x277c14080851f0e 0x3940eb8def1272) (w 0x3eac59b8c9b08d2 0x17742ec85cf12fa 0x1eec1298a8901c6 0x8cc2a683470586))) (q (q (w 0x155404481131a1e 0x20e207dc1af0ede 0xccc063818b0fe2 0x21541a44153880e) (w 0x22c445587e91296 0xba413d4175845e 0x44c25a81a6830f 0x23443cb85a48323)) (q (w 0x8cc1dc88690fc6 0x2dec59341a7845e 0x1ec0a0805913ee 0x5b40bb80f9080e) (w 0x168449080851fbe 0x343c2a682c3034e 0x286c3848a1d144e 0xee459b8b3b0226)))) (q (q (q (w 0x359c23481910132 0x38c2e785d901f6 0x1dbc2aa8089068e 0x251a0b6c233035e) (w 0x265c452892110da 0x64404c83b902da 0x359c59b846901ca 0x17742ec85cf12ce)) (q (w 0x343c07d870901c6 0xd1c16180890226 0x6bc3b785550466 0xb345268faa8113) (w 0xbb480240e38d0a 0x11c07184a50a2e 0x20b434288f11f06 0x1bcc3d98ed10882))) (q (q (w 0x20b437e8faa81c7 0x1dbc2aa80890f76 0x276a07dc1af0466 0x1c9c361872d10aa) (w 0x8bc26589110636 0x1e343798ac30882 0x209429d8a891da2 0x1dc4468889f11b2)) (q (w 0x13a410083b90eca 0x1dbc2aa80e31a1e 0x3ec24e82c30b3a 0x6bc52f82330112) (w 0x3944d1416d8f76 0x1324507828f1086 0x1cc686897d1ec6 0x1ff40b689df02b2))))) (q (q (q (q (w 0x1d942ce877111b2 0x8041dc849d0586 0x297c22080fb09d2 0x38c6878ed10e9a) (w 0x1dbc2aa80890f76 0x38c69181af0466 0x6bc3b785550466 0x15b2071c7bb0112)) (q (w 0x19045c280fb8e9e 0x175403486f302db 0x38c2ec8fab0a8e 0x8cc044882d0f76) (w 0x6460d7876f0aaa 0x3ab411784cb1221 0x209438c893913be 0xee464288d90ffa))) (q (q (w 0x348c54481910402 0x1a43b2859d1a1e 0x17742ec82c312fa 0x22452f80e30baa) (w 0x6bc3b785550466 0x6d44ad40e38f76 0x3945d081d706d6 0x3c6c64d816f1a1e)) (q (w 0x283c7d58113166e 0x1eb41e884210bb2 0x2f2c17d8bf91626 0x38c2a6868d105e) (w 0x8cc41687bb0882 0x2243b785550de6 0x1a1452640e3835e 0x20b437e8d668323)))) (q (q (q (w 0x6bc044876f0aaa 0x2fe20d3c0e30466 0x1bcc6c881a99796 0x8cc68981a6836b) (w 0x69e0d7876f0aaa 0x1a4379820102d9 0x17646b385470baa 0x22441680e3034e)) (q (w 0x6bc3b785550466 0x4b488a88dc82db 0x169202fc76500be 0x17c4fb8033080e) (w 0x2844725902b1fbe 0x259c2df898d143e 0x1a450d8d670bba 0x1dc44678ab711a2))) (q (q (w 0x17642eb816d0772 0x2243b78555105a 0x167451387570eca 0x6bc0d385d50586) (w 0x17e0718a150466 0x18c42c2847f091d 0x17c4908121198a 0x2344467889f156e)) (q (w 0x13bc0b683b90ee2 0x359c3b2859d1436 0xb0c03489670bae 0x16fc2ea85dd0bb2) (w 0x2244168a15034e 0x28443b785550466 0x38c5138757143e 0x9c4112405f835e)))))))) (q (q (q (q (q (q (w 0x3c6c0b784d50ca6 0x17643ed8d67170a 0x2c4c3d683d105ce 0x1a344178bcb036a) (w 0x38c4c6805f0a9a 0x1554044882d0de6 0x17e0d782330ede 0x226549812b141d)) (q (w 0x342026c04d04d1 0x14ec89640af815e 0x14e2a3805281a3 0x38e3a48475059d) (w 0x3294153902b2259 0x15640b88d6e82db 0x44b20b7c3e70e8a 0x44b20b8d06f0bb6))) (q (q (w 0x326c2fe85d90b9e 0x1e4041807e834f 0x9f20d7c34300ff 0x6ee1228265029e) (w 0x1632069c0d314c1 0x1ecc3a584b91c9a 0x2c48f41bd8f62 0x20c03d422583f2)) (q (w 0x1024111804d053a 0x10b40fd89330202 0x23ba026c24304ce 0x44b2080c20b03fe) (w 0x2ae20e8cedd03a2 0x90c5a3912d0a76 0xf84135422383f6 0x177c8964233870a)))) (q (q (q (w 0x9c6069892a84a7 0x1d240da88c5225d 0x9ee41685d51da2 0x36f459a84172259) (w 0x379c18e82aa84fb 0x1bcc2ee8c3719ea 0x1e3a140c82d0402 0x178c89642a7867a)) (q (w 0x36f459a82528587 0x1a340d442539a6e 0x15343798b13105e 0xb3e6cb8a0e8353) (w 0x11e02388f105f1 0x3b743d8878b2259 0x1bec4e042e78baa 0x2fa174cee304fa))) (q (q (w 0x2fe10586010a06 0xbae37584211dd9 0x1bcc41681912259 0x1cc07b816e8323) (w 0x18c01a8ef082df 0x165201ac1290346 0x1ea031cf5900aa 0x260098009001e)) (q (w 0x3e0ea800d0341 0x4e004820104f5 0x2322094c37d1201 0x41c18c41a18012) (w 0x26404687b6820f 0x7561ff8c468347 0x10ca13dc2631b65 0x14fc05b83d90bce))))) (q (q (q (q (w 0x2de00481fd029a 0x2417a8b350e7d 0xbb60f8877483fb 0xbce117864d12fd) (w 0x28843a580632179 0x10f40a68eef0f62 0xdc31240638126 0x1b44731874916b2)) (q (w 0x17a403140378d2e 0x53660a8a7280c7 0x29c217cc1f10ee5 0x340f942ff87ae) (w 0x1524896400d8126 0x67489641f38a7a 0x15ba0ffc1ff0cca 0x20b41ae431988da))) (q (q (w 0x344c2a68547225a 0x1cc246431d962a 0x1e1a195c3ad12fe 0x2e8a199c5cd0ba6) (w 0x7f455243438012 0x29ec5128b3d0f82 0x2dc2f0912c868f 0xd4e2f28530816f)) (q (w 0x2daa159c0090565 0x244e143578012 0xdd600488de86d7 0x27421bbc0091329) (w 0x244ea437d8012 0xe8e0048aa68733 0x41c21d5c00920bd 0x2420643af8012)))) (q (q (q (w 0xeee004855c8763 0x104a1e0c009087d 0x241c143c38012 0xf1e0048afa8707) (w 0x2e3a17bc00905ed 0x2417a43c98012 0xf2e00483e085eb 0x2fe21e6c00917e1)) (q (w 0x2430743cf8012 0xc6e004831a87a7 0x13321eac0090e25 0x2432543e18012) (w 0xf4600483d087c7 0x132019c0090065 0x2403a404d8012 0x8ce004823280eb))) (q (q (w 0xa1a0dac0090369 0x2413642878012 0xa06004828084db 0xba20d4c0090351) (w 0x1b448e40098012 0xd1e0d0834685d3 0x14821f6c0f900fd 0xbe41f7c7850abe)) (q (w 0xdca1f8ce19068e 0x1dca1fac09306ba 0x24c1fa83f78526 0xd1c1f88e190807) (w 0xd741b983ee87e3 0xf521f7c3470126 0x19dc0de81c7000e 0x16cc1a285d5000f)))))) (q (q (q (q (q (w 0x157c0498369083e 0x1a1c1a341c7868e 0x1ddc10e89f087ab 0xfc41f789e5038e) (w 0x87400341c7868e 0x1ddc2d983450baa 0x24c2af81c714f2 0x29e2003c3f1068e)) (q (w 0xfc4003840307aa 0x102c13f41c7868e 0x24c2ea81bd0eee 0x1e1a38007038e) (w 0x24c1ae83730701 0x71e50c8e19037b 0x71c0de87c9069d 0x16cc0b985fc838f))) (q (q (w 0x71c1a7c7770baa 0x29e40de8e14838f 0x1c1a781c71446 0x22c8814007868e) (w 0x71e01a8e18837b 0x279a1a7c13f1431 0x71c01a89e5027e 0x8d2003c347000e)) (q (w 0x106c00341c788c6 0x1f4c0a44235868e 0x118c15c87f91e92 0x18746d7816b036e) (w 0x1cc1d6822f0656 0x13c00a80b6836f 0x259c4c588fb0ace 0x75c0f281f71806)))) (q (q (q (w 0x561b4855f0126 0x13e6de8b352259 0x110a05bc1c71505 0x71e3bb835306fe) (w 0x3942d18015036d 0x71c1a2856f1432 0x286c2af877704fe 0x287450f866f07ae)) (q (w 0x8d450a89211422 0x5600383470126 0x2a245498a4b036d 0x7966fe85a30f82) (w 0x29cc5188005036d 0x3940f28a7114a2 0xa7c1a2856f0052 0x13c1b48063038e))) (q (q (w 0xd7432d81dd04fe 0x157c3b9877707ae 0x1c00a80930aee 0x1f0449541e5868e) (w 0x71c49c8345046b 0xd740ee827f009e 0x24c2af87730eee 0x1c1a3801503ca)) (q (w 0x561a380071e0a 0x5b43bb81770add 0x2dc1a541c78abe 0xb242b781d501ca) (w 0x1d8411786050662 0x287450d89f7144e 0x378c2af8093142a 0x7963e08a92816f))))) (q (q (q (q (w 0x25f454480231881 0x30bc3e0876b04b2 0x7741c880b703ca 0x1dcc02787770cb6) (w 0xd741eb8ed71bc6 0x4f45d640238126 0x2864500842907fe 0x25c44f28a7305fe)) (q (w 0xd7476b804f038e 0x8c6f183090126 0xd1c00380151e0a 0x562f88a6c800f) (w 0x3bc0974023800e 0x2de00384ea809f 0x166c1d483fd0249 0x1d14360412583f2))) (q (q (w 0xea4590867d0fea 0x29b409083ff0ebe 0x1c0e5412f800e 0x14cc0fb83dc827b) (w 0x8a45bb89ee838f 0x18743fa8743045a 0x1cc0f584db11d2 0x72e20380ef0cde)) (q (w 0x13a057cabf015d 0x242c714404f880e 0x2b3c61280db090a 0x2adc3e980c70b06) (w 0x1fdc3fa87f916ba 0x16ea063c22f00e6 0x48407781d9080e 0x289409e8b7881b7)))) (q (q (w 0x29ec3e0801483b3 0x2bda0f5c007144a 0x26c454341f7875e 0x1ecc2a386eb05ba) (w 0xf3421e8a9103a2 0x2dc3fa8b770502 0x28342df81eb14ba 0x29b44ac80ef0232)) (w 0x24dc00384a3002e 0xa7e512802307fe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,19949194611137382822494212),(2,15033172057),(3,14429388853),(4,1139543212245573684),(5,100609676443681),(6,9187446923794593243177),(7,4503234731298638596564564281770119),(8,9150296712871999447073),(9,1085494518890553384),(10,136353804157048),(11,9150287705672744706081),(12,2072663),(13,84628054252200188107210757),(14,139104932773974),(16,8782545832198088765692615363829798),(17,136347764326453),(18,9335079445721493610551),(19,1080990367828746281),(20,1008893188150665249),(22,138555177050236),(24,139103859155163),(25,12282175540),(26,139104328802505),(27,76473745654667418477699113),(29,103366958002694579468787734),(30,15369576601),(31,123709957972169),(32,287228385538451353318900047892),(33,6752219967892903854110),(34,7261357684283166105865730734260265),(35,8892371100948827127849),(36,128450951049373550557331463),(38,8892362054164602585128),(39,309511608218757146499302498326),(40,711654513232584737),(41,8892402623948134940845),(43,257522661627091298389806456873),(44,936859236566360199),(47,121),(49,9187564034428476252319),(50,983027758150590121552694681609),(52,8892371100950370828488),(53,1008892088639037473),(58,64986552030362041398100088),(60,84121834545192),(61,9798992004),(62,110510113611816),(63,689131016530862120),(65,84121834528808),(66,72846082630497610763542661),(67,110510113595432),(68,623991299749632836744430034969),(69,110510650499112),(70,110511187370024),(71,7379346223155702169641),(72,900803498022608937),(73,2040039),(74,8458074321168365905515481684746257),(75,126035128835749417312296977),(76,132506789158952),(77,14362271799),(80,123709689569481),(81,72846230253996943502581913),(85,389300641935207681905832873525591345864708),(86,8560081975006121230376),(87,4605523132143957859895042090152364504609185817),(90,16980582614),(91,136355548954677),(92,8301967165713808564359),(93,113260906021007),(94,131402243891334),(95,1013424275904929878),(96,1121518367436030152),(97,554662124742059427669539225696),(99,1722618533721634077393600439302952456733101962015285649430),(100,11363649245956488470569),(102,117658012811350),(103,292182261426435133267654123539),(104,1085491219885859020),(105,123159664861280),(106,4169428086949006450729),(107,3984960646211910934569),(108,127008962437172),(109,2535533959783422471706473023119385),(110,89464311009554755215458329),(111,11363757335096324431892),(112,93091900066591641499508756),(113,75868987542909532200411177),(122,68912350773724520380702745),(123,99135754568063921825587208),(125,1859780),(127,10000425012),(128,1013398437380734992),(130,6936804518167793008680),(131,84122639941766),(132,10268876852),(133,31435650370187261385031688),(135,16644751446),(136,10000310324),(137,16175112393),(140,2535519104199723463555937063870484),(142,2150098845719631791801134525636612),(143,16711606312),(145,131956496113809),(146,240188780588150949056281255958),(148,49185492682520783673649061589151957000),(149,3800421132487614603289),(151,2765462565741766981644587177473218503378149396),(152,87421443301508),(153,100615582834820),(154,1121514518138265747),(155,76170812962240048384081961),(156,8301863596116719902868),(157,1031427681042202664),(158,139104864895029),(159,15101255881),(160,2089338279965867190623188763975721),(161,8449437548705657290792),(162,963870386418819095),(164,89464237222577360865640473),(165,702645114753835061),(166,139103656788064),(169,2535603276566571607838650339155997),(170,963870386419859607),(171,1121519466007363680),(172,138548733771828),(174,1785012994253444884350391602585608),(176,15369724105),(182,132506252402848),(183,1152672666861892290816730556558855319966293805714021297484556990226457),(184,1013432525396377759),(186,888904420649810469292301787177),(188,1049462422665494718),(189,139103859155132),(193,828762947488784520),(195,797231701709414441),(196,250090486701993780275893706760),(199,1080973870120894529),(200,1085494519159070926),(201,232759024215745508842280312857),(202,136902688038952),(203,9187509983531801944105),(204,255046177048793809618980880415),(206,8892344075503711543453),(207,8227964015537009295493),(208,1843415),(209,1085480223628271656),(211,15101141152),(212,1085494518890438846),(214,837758051981418645),(215,6752314559432829083688),(216,99135717629532080812924953),(217,139103523373244),(218,1130536013192290512),(219,1182081070102621323902466760280215765614010388),(220,1121528263711727764),(221,968374534258720808),(222,8560302670631463428136),(223,136901613223976),(226,548888),(227,17281931556834972953011895675411111944),(228,17282053248811273806551123588829839368),(229,93546884545832808654340777484519390767629950915911697),(230,76171219011327288455856332),(231,136901614051368),(232,1085491218946179231),(233,136904768167976),(234,85770296074293),(236,136347495702581),(238,136905372803112),(239,132503030833192),(242,1135033556780458049),(243,95118829854760),(244,95118829191208),(245,136354475212853),(248,136904835899432),(249,123709689569425),(251,139104395649181),(253,132506789388328),(254,1139547061341577336),(255,8892344075504583958685),(256,132506789404712),(259,2109625641027444592700574591664153),(264,16980295766),(265,75263417621252625937760376),(266,128108608430120),(267,1085491220153835665),(268,93393873249063318258499606),(269,1121500773101920308),(270,136901614297128),(271,1085494519158644900),(272,132503030603816),(273,72846230253996941488062504),(274,5608247083309310836769),(281,472950223541218124266982146088),(282,1008889887803842584),(283,11437274089914821238809),(284,3434472668208656014158568672651578567322386438),(285,128104984256552),(286,90718635196456),(287,125905692565544),(288,101717107744808),(289,125905154768936),(290,101717106917416),(291,125905692565556),(292,100617059360808),(293,774709854475821097),(294,1026915284114505769),(295,70124486763717618589302824),(297,139104395911358),(299,1085494518957334568),(303,1022575346974888866813080494109),(304,262460819745340580137078677510),(305,127005875298344),(306,100616522227752),(307,101715093651496),(308,8560118009300832780328),(309,6789194543930004275240),(310,828762948294066216),(311,136893493067800),(312,123159664394264),(315,1040455772629557383),(316,1035923583015108649),(317,8892375605648435896360),(318,139104396099799),(319,833265996822650921),(320,1085494518890094632),(322,8782575543664582236356120462827556),(323,5030634340744343984657919081251002),(326,255046176679795873351960272937),(327,1116994424628510761),(328,81922609938484),(329,8855486620552901754921),(330,9150666052579048063017),(331,1116994422614433833),(332,8560118003803140194344),(333,29962032558117280240548112107304732894605932175378),(334,8560118009300698333224),(335,46694163884750951921561917497824157736),(336,1031425481684066356),(337,32038895686789422668677150),(339,1017933926738911284),(341,72846562326915467196104877),(342,72846488526432220692643999),(343,1139534965237276850),(344,84628054292737532555853841),(345,12483674284),(349,107598678058756990325628973),(350,8892362092100639424552),(351,57732923226604486394003590),(353,122609372594335),(354,70125113957529070190256168),(357,323987365606065701964321156655131144691720),(358,1085494519158989007),(359,1135012117779759134),(362,138554371768461),(363,72846562205301783039156388),(364,8486511133003174191143),(365,855785096552194183),(366,1085493418237730856),(367,732891939128536606404528775175),(370,84119351001152),(371,1085491219684491454),(372,693263348474060198129959075857),(373,123705729343551),(374,136904567095336),(375,8053940326),(376,16710942784),(377,255046175978761046807904854036),(378,2072798),(379,1085495067505320125),(380,16711983144),(386,103366375186484),(387,136905372401704),(388,136905372147752),(391,12349120564),(392,9335083945472294060085),(394,277330607695589446404865884176),(395,267915539316320847935222655523657369534937511219240980),(396,945841693856555061),(397,132503634845841),(398,16175079639),(399,8892267502764704342056),(400,9150598493086072537208),(401,1085495068914720932),(402,337597497046226880337922106225526971768840),(403,7379409281793667956759),(404,1085491215523258463),(406,13208364209366676987945),(409,125909182701783),(411,7261652340915469336242008647065639),(412,262463237633895815541051154436),(413,12282388532),(414,12550823988),(415,12013690932),(417,1818839),(418,8486515702034146640072),(420,11363464596172608667668),(423,118210989654080),(426,14899929223),(427,12819292332),(428,103916265185332),(429,101715899752500),(431,846777896962129972),(432,136903559970912),(433,828760198978109492),(434,846774597487591476),(435,846777896022474804),(437,1139514621923090484),(438,623994626140779625236309573831),(439,8376907544552654404374835960995895),(440,11437260579666835849238),(442,139104395993236),(443,13490094214),(444,14161658060),(445,16980517023),(446,1139543211305590836),(449,139104932519988),(460,828760199649271860),(463,1085495618402238654),(464,16711753768),(465,109411407282228),(469,139104395575453),(472,139104396058807),(474,215421213909605466986906886161),(476,15099961385),(477,905311496703254676),(478,101717107744820),(479,136901614297140),(480,139103322136735),(481,139104395575348),(483,139104999555124),(484,122060220309636),(485,12819341489),(486,132506050814124),(487,9261337509272361509036),(488,137454926880940),(489,1017928976788996268),(491,16712081637),(492,72845455256526777952116878),(493,8560329696077853892743),(494,17281748995341499459411999600389816328),(495,126035017979635242799349786),(496,72544109497566629081940020),(497,123707407442073),(499,103366958029716727928602697),(500,1080990367828746304),(501,35667259745789626152296489),(502,689132665798303784),(506,1139547610292084936),(507,9187559539077065277481),(509,1785000614852978257084345745612805),(519,103915459944500),(524,76168673036345256067563573),(525,16712081448),(531,123709756727431),(534,828752501658509364),(535,255046176052530008154142220296),(536,108202661339699891323461673),(539,1139547057985871992),(547,16980295833),(552,12618104422856315822147),(560,138554573062256),(562,1459208065542299652),(569,896320791733747847),(571,13758570629),(573,1026932878649892996),(576,59489605733910268203474826212166672452),(580,139104395845791),(591,1080994217999245484),(593,1117010368754556953),(600,37783101291044110716018729),(605,626473221542612510257459929129),(606,6653432566578965880624837587697668),(608,1022565072027804383796517068822),(610,693273021061361875310730199057),(613,732891938021772502625274855441),(621,693273021061321341265084882961),(625,16980386011),(627,14698340511),(628,9298244508218461790415),(629,136355549724792),(634,703177750449056501326776868884),(641,123708816728209),(643,15906480276),(644,123709488251015),(645,1393949038524403711302006833300558317315342344),(648,13208332683068297371689),(649,9150485859658302169097),(650,732910375284255792036009287697),(652,2089338279360887753965761592606728),(654,9224335917139552092294),(658,136904768413748),(663,51512453065616208219943843966514274335),(668,136354811420792),(672,1116958682111090713),(673,37886689664686391772209301811915726876),(674,7895909108658213396501),(680,1130507972356915223),(682,16913465584),(690,963856090553565245),(693,828762946817654836),(697,2089306092919866334079714331009055),(703,153824911597242194917143757599635736240136),(705,12617996333166656798742),(713,8560329691126360490116),(716,2048704127350507946611672023728136),(722,126034354072488974521638953),(726,126035128804232467466305562),(727,14429659188),(728,14698094644),(729,15101255830),(736,119687567288493311217205314),(744,1260133675804892021927565147198329748092755976),(758,732894659248524227467590967313),(762,13208945173718608044105),(763,17281748958198159534392939240327659537),(774,1013411083510341782),(778,105015575683230),(779,99139185689483229163495449),(782,1785000614852978234564148115701768),(798,40047699461570275235212125279616573636),(801,1204276),(802,15100797085),(803,123709018071197),(804,1121528813668040776),(807,1076477972511776935),(808,131951059410985),(810,132506251927697),(818,132506252337312),(819,1085494519158644788),(825,59485224696296771090072243376925253698),(831,26598766346961997491544072),(832,1135037413527748797),(841,1121462282208215064),(848,1044962122311278799),(855,9150634525732254580777),(860,17281748995341499459411999600389832712),(862,107599010140683813456879657),(863,15436906723),(866,136903559790678),(867,1135044002879111233),(871,93694961046367352297766943),(876,136905305628891),(882,136355548954711),(884,1135037413527748780),(888,1648379043718479918),(894,132506252460237),(895,127008694198462),(901,15973728404),(902,1121498024322269208),(904,68912350773729468183027737),(906,15369609364),(907,232759326963731770060076130335),(908,5679292592766212039651323606720537),(909,139102583849032),(913,7379346187416943075369),(923,1080981566702403649),(924,1906764406486890619787100750528520),(926,103365100068916),(931,26296534901074886576562205),(936,1022418281489924148),(940,14698143901),(961,1044949476249731207),(972,89766579484050099280453673),(974,86871082541081),(976,1130504672009945140),(979,1605811),(990,1135044011402985568),(1000,1751936540138848260),(1001,3481897),(1002,14499438108649850052614),(1003,1787965337157812228),(1006,1823994134176776196),(1007,1842008532686258180),(1011,3514653),(1012,3547445),(1013,76171182117838041390915780),(1014,1769972931565568044),(1017,108313439338637),(1021,3514649),(1022,3547417),(1024,3416349),(1025,1085498366040080493),(1026,3383583),(1027,3514655),(1028,255046176679795871702692831273),(1029,1212563),(1033,136901479104536),(1034,68623788869191541580756768720429432836),(1036,8376927355219875934825392908984358),(1041,16711360564),(1042,3547433),(1043,14352044320389790793794),(1044,14499618272979467206722),(1045,846777896961876020),(1046,132506655138011),(1047,1085494518890438832),(1048,131951596675096),(1053,2531609),(1054,1318510146938183532983522861252628),(1062,3547447),(1068,16979828788),(1072,3547457),(1079,15235317908),(1082,3481929),(1083,3514697),(1087,693273020434064476669653205009),(1088,262470492037476332793191841836),(1091,8377249254085287559378848803184665),(1094,828760198978150452),(1096,9335174030110769053884),(1100,72845455382635813050351751),(1103,3416421),(1104,1085498367650930864),(1105,3481957),(1106,10537312308),(1110,3481959),(1113,107598678045244540498288645),(1114,15101288608),(1126,139104395944136),(1136,18777130473263230519975806581998821396),(1137,732891938021772498227228360729),(1139,257522661258232974810745610247),(1142,846777897297674292),(1144,132506655170695),(1150,125908712833230),(1163,1466516),(1169,83571205922840),(1170,1022571721747150195846537592854),(1182,12618036865012607426579),(1183,17281444722055918590855415388765945873),(1198,1022614034150836707867652309014),(1200,136904768167988),(1211,1683876422283803795685861525340969428261740552),(1215,13134545706772720951337),(1216,115461875507252),(1217,14942159953224739758086),(1219,900803498021822473),(1220,255041944922882352690147565590),(1223,123709756686490),(1224,1139543211976876084),(1227,112713431982132),(1228,131956496474272),(1233,828760199582089268),(1234,1459208065542299657),(1235,136354877857879),(1237,108202919607636519910301769),(1239,1134992872366907445),(1240,13208364209366677250121),(1244,767558491468895913001538101270),(1245,1080930438539386967),(1247,76169374120717993496444980),(1255,139104395567156),(1262,1121528812728401992),(1263,138546787024920),(1266,138555176222816),(1268,1080963974516187190),(1270,9187564042126802657476),(1284,732891939054790170753278222344),(1289,1117012568181407864),(1301,1121496923536334900),(1303,1035942826683719814),(1307,9150409303414520447096),(1309,103366958002694580072947734),(1310,1040455223410835663),(1312,8560329696078257004680),(1324,17281748935912820717348933904443293704),(1332,85770296500252),(1339,127558718603397),(1350,15089828501747556081668),(1369,255044967753976253774043537433),(1371,3383639),(1375,3383607),(1376,2547993),(1377,15973728467),(1378,123710025072775),(1381,1139532763529199668),(1385,2056340),(1386,16980476052),(1388,2072812),(1390,136351656124457),(1392,107901241338854799837470745),(1397,11363568183911840456729),(1398,833231906056503320),(1399,123708548309137),(1400,2089338279360887753966861708214294),(1402,108203214782563847118823494),(1403,2072764),(1404,74961850249135622187843636),(1406,16980517093),(1407,13154541620),(1408,132506252460233),(1409,15100797081),(1410,16711606324),(1411,15101190304),(1412,846777896962039860),(1415,2548021),(1416,103366442246196),(1417,137455128600766),(1419,828762948696793238),(1420,1049404690586402856),(1421,1121506268646277172),(1425,8892375604550803234868),(1426,950360687451996212),(1427,14094541001),(1429,68912350773723970624888857),(1431,72845344589573134576918664),(1432,693275741144415467583859531798),(1433,2072749),(1434,16980517069),(1435,13758963860),(1437,132506252288160),(1438,136355548766273),(1439,138551150108828),(1440,14094147636),(1441,255046176163273525740431646761),(1442,13154623641),(1450,7221300421399992346251369870688261),(1451,1080987619117138040),(1453,105015844151461),(1454,3416373),(1455,1116972980930379896),(1456,11437373174605322559519),(1457,1121528808567537688),(1459,112713432014995),(1460,16644964477),(1463,725165861937872960),(1465,16711983305),(1466,9150490370406702170232),(1467,3383655),(1468,1135043453593067585),(1471,2089338274222657872699507758735368),(1472,123709018071193),(1474,76171219038349435975893189),(1475,1116958684795822145),(1477,14899929238),(1482,125908510998661),(1483,123709018071185),(1487,72846230222466248552849548),(1492,93091568025198314727579684),(1494,11437445230550093045801),(1499,1126024165750956215),(1500,3514711),(1506,93091014645392451370721300),(1507,107598124629397786098835497),(1509,1085498367650955437),(1510,849258302821425414186044153894),(1520,2352977417766710846771277022306323),(1529,136353804632183),(1538,465545827166514644037136952800634645184599),(1539,8892267504963593543837),(1540,84630304899105563357683734),(1541,93694961046367352297668639),(1542,16980492478),(1544,93091900066591091609247764),(1547,99139185621925386462478344),(1549,15101255887),(1562,137454121574547),(1565,13208332683068834390054),(1567,732891031327367257607949852680),(1569,124258908332187),(1582,139104328908948),(1584,2039865),(1588,8301940165559205372040),(1589,2150128559605231334346751075393563),(1592,963857191877664901),(1596,123709756727494),(1599,900799093062967305),(1600,137454054523039),(1603,100063611658294),(1604,896317493198864519),(1605,136355548995704),(1607,132506251952273),(1609,1117016416337526904),(1617,1085491220154278048),(1621,1071983720074371111),(1622,93997782959210404992327709),(1628,107601666485341776270606372),(1632,8855401035659521876039),(1635,139104395829449),(1646,8892371098750474584199),(1648,1117002664724062233),(1651,9297978754048064987190),(1653,9298194926832661831741),(1654,9298059818841827450941),(1660,1130533264211607716),(1670,693273021577870709375000322056),(1673,16175079631),(1676,7379517371482253041727),(1679,139104328909010),(1683,287228385649131817761157406740),(1690,2150190453584585897409895756611588),(1691,16980361406),(1699,1117018059497611305),(1704,725166955476254736),(1707,886400735277397602011667947561),(1720,8892375602350102446216),(1722,9150553421901131186296),(1723,262463237744553761983627837444),(1724,1139522868192993376),(1735,139104396042430),(1737,107598678076773038438522948),(1738,68627683121560512525266279196591964182),(1750,17281748935912820717339922856696512520),(1753,1085495069048881318),(1757,139104395993295),(1758,139104395911375),(1767,136347831435361),(1773,1130534363924848806),(1777,16711606425),(1782,17281282455350844531259953460212400136),(1790,1135017063770292289),(1792,108202698242201285109932073),(1803,131949784735808),(1804,16913399905),(1816,72845455265533977341075596),(1822,60819442201985711515046592591381970990),(1835,108202919607636518030991401),(1837,1035950524204638342),(1851,824256599485046934),(1869,123709957988553),(1872,1135043453593198657),(1878,132506251894929),(1880,693273021577830175329086578713),(1885,93695551328666361425813529),(1887,132506050871471),(1888,13490167941),(1893,1085491220153893009),(1896,137455128600798),(1902,132506252337342),(1910,130856984756383),(1911,132505044238495),(1912,14899929286),(1915,67963718123630520544414784668303507460),(1916,139104395583647),(1922,16712081609),(1923,20273120547284908781218140492195577876),(1928,15100272721),(1931,108207678930658481849253958),(1952,1085491218744598681),(1956,2150190453584401461496005454520324),(1959,16845930644),(1960,137454054465695),(1961,132506251944081),(1969,1085494518890291359),(1970,93091014622876103306788905),(1985,132506655170758),(1987,1085491218744582297),(2013,107598678076772488547999780),(2016,14905446628856040955950),(2052,9150598493085333971064),(2059,1117016417612955768),(2063,20273120547284908781218140492195332115),(2066,9297983259302731743356),(2067,596757225119557095734436561030),(2068,74962293160180313788874872),(2069,132506252320928),(2071,693273021577870709375000322068),(2072,126456051982423),(2081,716156463525953600),(2088,9187527987482803634230),(2089,16980238526),(2103,123709756276895),(2111,1794196),(2112,1121528258879160374),(2120,1004414880512729160),(2124,1139548160786202833),(2126,123709018054809),(2140,69121965406459675224003245069211983910),(2142,1130507972356915350),(2169,1286291),(2180,1085491220153868433),(2182,125908712800453),(2198,14631420108),(2199,1085491219885859022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742959 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3421e809f03a1 0x8142a982210196 0x136c0b5890f00ba 0x29741d480b7053e) (w 0x46450685bf03d6 0x5c536895901de 0xffc49b80070946 0x376a04fca250046)) (q (w 0x1bcc768820104c6 0x27c4bd812f1522 0x5c0778119141a 0x297405b8a6d12b2) (w 0xffc49b80070946 0x27e2df8a250046 0x2dc065c75903fd 0x6740e8412f83d6))) (q (q (w 0x16fc097419d887a 0xec1a641ff813e 0x1fdc3fa8b5d156e 0x14a460b403b82ce) (w 0xb7436a823f0c5a 0x120c2858a8703f6 0x36ca0b3c707148e 0x98c379882d0556)) (q (w 0x77c0b38a910402 0x21d45b08a0d079a 0x34343fa87f9157e 0xea409084a314ba) (w 0x1c5368a25126e 0x59e0f580b70046 0x440b391090a25 0x2dc04f81ff12f6)))) (q (q (q (w 0x16fc51281eb126e 0x59e30b8cf8813f 0x3d4443a86d51522 0x28343fc83cd1ec6) (w 0x4640b58a87044e 0x5c07781890cfe 0x128c1d48a6d12b2 0x289401183ff000e)) (q (w 0x297404f80730b7e 0x4bc0f580b7126e 0x87c54841ff8b7e 0x19fc4c48a87044e) (w 0xf3409080730312 0x1fdc5ae80af141a 0x27c25187190fea 0x16fc05b8a9914ba))) (q (q (w 0x7fc49b83a912f6 0x8c0038a6d144a 0x87e3c58a12815f 0x2a1c76e87b101c6) (w 0xc2c2258c3f0842 0x2bc4ac9109121e 0x1fe43fd87d310be 0x7fc4bd80110e32)) (q (w 0x29b42df809f00e6 0x128c52e83a9016e 0xffc0f58937000e 0x2a4204fca250046) (w 0x2adc57583e71ec6 0x28343fb87f516ba 0x36c08c816b12f6 0x29b44ac801701de))))) (q (q (q (q (w 0x128c52e83a9016e 0xffc0f58937000e 0x2be04f8a250046 0x2bc0f585dd025d) (w 0x80413d8a0c815f 0x120c55f8a9116c2 0x343439c87f508fa 0x2bc4bd80110242)) (q (w 0x29741d480b714da 0x289449b80070946 0x3e0c54340e3813e 0x11f42418a91018e) (w 0x48438c81930e72 0x38c057897b0022 0xea405b8a6d1532 0x1c2518a5d144a))) (q (q (w 0x2be04f8023126e 0x256406d8f5312f5 0x1c25183a914da 0x144c04f8a250046) (w 0x7ac05b8937015e 0x31e80b85fe813f 0x88404f820b165e 0x17428980730aa6)) (q (w 0x24dc52e81eb015e 0x2640de409f816e 0x31a43468e5a815f 0x1fec0b1805d09aa) (w 0x2bc0a58bc51082 0x83c2348b370242 0x2c042ee901712f6 0x15340898a87034e)))) (q (q (q (w 0x5c07781d914f6 0x2dc0038a6d12b2 0x27c49b8a250752 0x26414b838680bb) (w 0xd5c3c187a700b2 0x349c6038b75141a 0x405c4bd8469166e 0x29ec2a68b010c8e)) (q (w 0x8c3af83ff03b2 0x289405b800714da 0x2c02011c05d013e 0x17659b8059a02e) (w 0x8c07281d914f6 0x502011c0b7013e 0x1cc42c0409f872a 0xe2c0d7824e81b7))) (q (q (w 0x38e120820104c6 0xaca083c0f9020d 0x2bf459986bf176e 0x414c60683790df6) (w 0x10dc59a87851b1e 0x171c0c685ac8233 0x180c27c9016825f 0x41bc81441418bfa)) (q (w 0x52e1018b812056 0x8c0ec8a7b016e 0x1841288048831b 0x8e405684850152) (w 0xf7a024c60b03f6 0x25c4408c6b0f02 0x171c2e48049150e 0x83448780ab0602)))))) (q (q (q (q (q (w 0x8c54c8a4702fa 0x2dc19881d914f6 0xbec424812d0852 0x3ac072884b100e) (w 0xadc11380df01e6 0x2d844238b5d1752 0x64552875f0726 0x2834512874707fa)) (q (w 0x1fa030c00714da 0x37c07280231016 0x2a945b0884716ba 0x28940c6897b0032) (w 0x25e0038a6d141a 0x9445438af11521 0xa7413580490402 0x291c1068173121e))) (q (q (w 0xcc40ec8a7b0046 0x89c424812d016e 0x2d844238b5d1752 0x28941c9800714da) (w 0x40ac6494049941a 0x25c03080490153 0x37c5d480eb056e 0xbec5528b5d0ebe)) (q (w 0x2d843a38019108e 0x29b41fe818d12f6 0x28345128393000e 0x76453d8a5d016e) (w 0x8240a08b448093 0x8c024806192b2 0x193a024c1d914f6 0x89c5c280ad0a3e)))) (q (q (q (w 0x1d1c5d4801905f6 0x211c5ae839307fa 0x824063409796c2 0x2a1c3b0809712b2) (w 0x135418f81130346 0x2dc04c808d0a9a 0x76453d80230092 0x2834512818d12f6)) (q (w 0x60a024c00714da 0x904101813907da 0x9843c0825e812f 0x2ddc4d5863f05c2) (w 0x89c30283511072 0x196c0fd826b150e 0x93c15a81df065e 0xe34210826d0716))) (q (q (w 0x269c01c82650906 0x38c07281071522 0x1c5368a990302 0x25c4bd80b706d2) (w 0x60c104895907fa 0x76453d80490482 0xe63af8a250046 0xe1476e821f0f61)) (q (w 0xf340ef81e704d6 0xe451b8477202e 0x2dc120813d154a 0x76453d804914ba) (w 0x3e440540398046 0xe6011803900fe 0x9b416281df204d 0x124120800701c6))))) (q (q (q (q (w 0x2dc2a6831f0132 0x76453d80230072 0x1fc2388a3680ff 0xe404680991ae2) (w 0x29ec0118049016e 0xed4487403983b2 0x29b4101820d12f6 0x76453d8023000e)) (q (w 0x85c48740498072 0x1d1c815830b202e 0xe40038a6d0092 0x29ec512814b12f6) (w 0x8c030802303b2 0x2dc50681d914f6 0x180c2e781f28093 0x30d40cd40618bfa))) (q (q (w 0x15843c5898f1886 0x25e3cc8c3e80ff 0x28e80b85cf0145 0x263c2b781ad0bf9) (w 0x151c1548a1306f2 0x2a1c05185f9079a 0xee4011814b012e 0x1c44ac83fd0092)) (q (w 0x289401c830b14ba 0x2dc0ec8a7b1a26 0xe452e866f0093 0x405c10b40a39522) (w 0x2ae487820d2056 0x76453d80230146 0x64454340a3816e 0xe40248d130cf6)))) (q (q (q (w 0x29ec05180b714ba 0x29ec01180ab03b2 0x672024c0b703b2 0x2a405b40a38bba) (w 0x76453d80490412 0x1d1c51240498046 0x2a60038a6d141a 0x2da056c209034d)) (q (w 0x76453d80491602 0xe243a98b26818f 0x3940bb883d0842 0x76c1dc822f166e) (w 0x405c0428a3707fa 0xc2c0548007018e 0x3d044bd8039144a 0x76453d8049016e))) (q (q (w 0x18f201cc02312b2 0x2a1c34c846b0322 0x31c80b85d90072 0x2dc024854d000e) (w 0x1240d381d914f6 0x8c05581d914f6 0x3e1c0ec8a7b016e 0x76453d8049016e)) (q (w 0x1c05a40238046 0x49c4c440398046 0x21601c8e188093 0x21401180390f79) (w 0xeb411683fa810b 0x2ae0ca80228153 0xd8205bc7c11c2d 0x1ddc01140c7800e))))))) (q (q (q (q (q (q (w 0x38e0038a1681bf 0x214063c5ef018d 0x1bb42e540f98046 0x13c2c188930ab2) (w 0xec0328a3b06de 0xfa450e859f0906 0x1040938397142a 0x304441c8ab70ebe)) (q (w 0x17bc049840701de 0x3e4511800113ee 0x10604280e30046 0x17e418b85bf01b5) (w 0x14a45ae8ab716ee 0xf743fb87f50452 0x2c1c0eb816b0c3a 0x120c01883f30622))) (q (q (w 0x5ec2cf80730ed2 0x288c1c8821d0526 0x28541f48a1d143e 0x27943bb87731422) (w 0xc60ad85ef0126 0x2e5a027c11f0045 0x23ec4b386d903e6 0x120c01d81cb0242)) (q (w 0x287c2cf80730ed2 0xee45088a15143a 0x101c3af8093009e 0x8c07780e30062) (w 0x8a018c0850082 0x3344944041818e 0x31e349802280cb 0x4b43758eed12cd)))) (q (q (q (w 0x2eb44dc8e570842 0xee43b48abf16ee 0x5f429e808e819b 0x80c5c080b92086) (w 0x11e45618570811f 0x17645c0808f0a36 0x2e6375870a811f 0x26e442488ad1cae)) (q (w 0x17640478967025a 0x3840728715225a 0x286c36c80cd1072 0x1da406383b90962) (w 0x120c04983e9080e 0xbc40038065142a 0x21401180311242 0x23e042804113ee))) (q (q (w 0x288c04788130045 0x1efc07c40318062 0x282a063c031011f 0x2a3c5358a5b0092) (w 0x8c0498007018e 0x1efc02040498062 0x45410e860c8083 0x2a3c4c4812112f2)) (q (w 0x21d425e40cd8126 0x5ac54687f910d6 0x9c0db80730152 0x33044c4859f019a) (w 0x290c54a8a6b14b6 0xea40248041151e 0x24c00380ef03da 0xc41fe80850046))))) (q (q (q (q (w 0x12610680608083 0x19443a38b0312f1 0x8c3bb81cf0092 0x10403280c7126a) (w 0x42040428031000e 0x8c02080c7126a 0x1061d080228063 0x96407081270431)) (q (w 0x41443b940498662 0x2b8435e40c78956 0x12406380cd845e 0xee420380ef05e2) (w 0x286a024c0932062 0xbc448f84b116e6 0xb9406a89f6818f 0x12ac02482f1018e))) (q (q (w 0x288c011804101c6 0x2dcc0668a1a8093 0x204c0498a1d0772 0x288c02480ab0046) (w 0x12607c80850062 0x104018408f811e 0xf413f87788157 0x22c402240c78d3a)) (q (w 0x32b401086cd175a 0x282c542825901ae 0x1efc5478a9514d6 0x8c0498007018e) (w 0x12407c84070062 0x156c80f40218156 0x7c23288650fa2 0x1b2c3c987950356)))) (q (q (q (w 0x228c3f382df0c26 0xbcc41f88410fa6 0x2a14302822f178a 0x7b43b98b730cb6) (w 0x12ac6f1893501de 0x290c1dc84070ebe 0x29ac0498a8f0ed2 0x1240558021011e)) (q (w 0x8c003803101f2 0x29a407c401f810a 0x29ba00fc01f12ae 0x2d4549401d803a) (w 0x8601180070126 0x65a018c7c904e1 0x3b0410940459d82 0x1ae2024c1030ade))) (q (q (w 0x1f403d408f80de 0xe542b9407d810e 0x2c643b940878662 0x14d404740ab8046) (w 0x191409188fb0f3a 0x2ac32e8a150906 0x7c042802305e2 0x27dc0718127072e)) (q (w 0x1c50b859f009e 0x2bb41f1404f942a 0x7c042804f1242 0xf8a027c0f90f7e) (w 0xbc4011408f839e 0x23ec3ce85d08157 0x120c322812312ce 0xbc41dc859f00e6)))))) (q (q (q (q (q (w 0x7c0038a17142a 0x24c0278027010a 0x31e07c87bf0046 0x2482066c08712cd) (w 0x162c2df85fd16de 0x22b45dc8e010e82 0x4b44dc88491096 0x17bc241864512ce)) (q (w 0x35617887690772 0x27dc490870d07c5 0x443206aca1501aa 0x35206dd07f160e) (w 0x19404980270f7e 0x3e4003804f018e 0x13e00f80850046 0x82c4cc40418082))) (q (q (w 0x229c41285ed11f6 0x19a450d822f0d7a 0x1141dc80f905e2 0x7c042804f0082) (w 0x10607c87bf0046 0x2482063c08f1241 0x286c25889f70092 0x3e417880c7008a)) (q (w 0x13c00f80850046 0x10607c87bf0082 0x2434542806f0a15 0x191409182f90f3a) (w 0x24c5478a43024e 0x23c49a83a914b6 0x47c505404f9446 0x1040038a6b009e)))) (q (q (q (w 0x3e4011801f010a 0x1ae47888738809f 0x48c4bc879d0242 0xee4039859f0c8a) (w 0x282c1468a84811f 0x2d141f183c501b6 0x23c49a81030412 0x296c511804f004e)) (q (w 0x2a3c00f80851982 0x10453580230126 0x4841744027800e 0x48c4bc80e5121a) (w 0x13e1dc864516ae 0x1241dd852f12f1 0x13c49a81030412 0x198c2d288470fee))) (q (q (w 0xe841dc8045150a 0x1da40138a2307fe 0x2140208a8f14d6 0x7c0118093000e) (w 0x8c20d801f81f2 0x443443789ec804f 0x139c21e8eef225a 0x743e080e28083)) (q (w 0x2fa022c0070046 0x25c18589030aa6 0x19bc00f801d07fe 0x1c011809314ca) (w 0x34d439a81528093 0x1bac08b811d15ea 0x1b0c5cb872712de 0x5247dd81630aa6))))) (q (q (q (q (w 0x1f4c45187fb1206 0xbec181830b16ee 0x118c41c883f1082 0x16640f6867f095a) (w 0x15144a782f30692 0x28b433780730092 0x1d7c0498a6514ce 0x1dcc34b8a63045e)) (q (w 0xeb4071801d07fe 0x8c0228a6102b6 0x27740138007003e 0x1160038023003e) (w 0x1dd2024c0b5141d 0x424469b404f843a 0xeaa042c4211a32 0x1f04528408f9df2))) (q (q (w 0x31e2cd8004817f 0x41bc0b88ca32259 0x323c47c40d5a056 0x75c06a896503c2) (w 0x21dc5dc816e81b7 0x167c45888af0fd2 0x1f0401040e18cde 0x38e3e080888043)) (q (w 0x9c0ad827f01bd 0x3e67828a5481bf 0x8c3d18415006d 0x44b201bc01f0da2) (w 0x3544b941038a96 0x2f1c51a410794e2 0x1dcc4398697113e 0x7c22784550362)))) (q (q (q (w 0x45e0118027008a 0x192208ecf051429 0x156477b411f87ae 0x12f4432886b104e) (w 0x14ac55b8875127a 0xf743fa87f90a5a 0x7bc0db80a902d6 0x19bc03983ad01de)) (q (w 0x23c4a341238906 0x48c047c967144e 0x9c1d680ab1566 0x289a09cc01f008a) (w 0x6c422f8a1b1122 0x6dc0b587f910ea 0xeb4022801f0046 0x4f6013866f00e6))) (q (q (w 0x23a0a0c1ef011d 0xfcc0a0813d01de 0x2ac559801f0272 0x23e0228027075a) (w 0xaca09ccb9f2259 0x117c1c78c070682 0x286c28c82f304a2 0x152c04e8e310272)) (q (w 0x10f47778d51225a 0x259c47d894709ce 0x7c0e3803b022a 0x120c337807301be) (w 0x11401383ad1566 0x259c0208a1a8273 0x1ebc2a8810a827b 0x3844d886eb0de2)))))))) (q (q (q (q (q (q (q (w 0x3bbc89684ef0b82 0x22dc4b384e7087a 0x95412d87d50fae 0x3a409e851904a2) (w 0x48c09c80e501e2 0x7c06f80730e0e 0x2acc33787690046 0x11401383ad0156)) (q (w 0x92a070c08f0ebe 0x2c4191854b07b2 0x354434b807b225a 0x3f4273843d1dde) (w 0x251c50d88fb021a 0x7c011813d12ce 0x34d2058c0df004e 0x46c5ae889f16aa))) (q (q (w 0xc5461f8dad103a 0x2c4117851904aa 0x1cc00f8707038e 0x2ac55984830cde) (w 0x2c60228027075a 0x3a409e8d350a31 0x101405880e501e2 0x23c070840707f2)) (q (w 0x8c00f80df00e6 0x9c1d680ab1566 0x286a047ca1f008a 0xc6485e40ab87ae) (w 0x3d4421e80a30e96 0x2c600f80df02b6 0x142c0eb80610f39 0x279405889670242)))) (q (q (q (w 0x94450c87730762 0x23c17880ab0a32 0x7c38380731422 0x37c01383ad008a) (w 0x8c00f811d0046 0x23c2cf811c811f 0x23e0118045003e 0x139c8968b3503c9)) (q (w 0x23c06f843d1dde 0x2ae0118093003e 0x4944aa803703c9 0x2ac4ba81210b8a) (w 0x23c013804514fe 0x792055c0230126 0x2ac0c4895503ee 0x37c00f80230126))) (q (q (w 0x2ae047802700e6 0x2a02058c3fd0245 0x1f040588a9d15fa 0x9c055808f003e) (w 0x2bf44ad40b1808a 0x92c2948c0681c3 0xc8c072810d07ba 0x3bbc886912d0082)) (q (w 0xdc4be82cf09ce 0xda41d6869701c2 0x7c013807301be 0x7dc4a940378046) (w 0x37c00f80371512 0xeb455981f90162 0x2ac33784830f82 0xde0228027011e))))) (q (q (q (q (w 0x1fa45048f491ec9 0x3dc71e4041904a 0x3f0402088791162 0x3c43ef87dd117e) (w 0x6dc5f0825504b6 0x8bc302851907d6 0x7c38380370ec2 0x23c0fc8073075a)) (q (w 0x120c013866f0ed2 0xcda01bc0450156 0x18ec31f81150b7e 0x2adc5bb8b3108a2) (w 0x10f443c88710ffa 0x113c22a89690362 0x19bc2418ab3006e 0x1140fc80ab0ed2))) (q (q (w 0x23c06f8027075a 0x16943fb8718806f 0xffc4aa80a312ea 0x29fc32d89e50312) (w 0x29cc1eb8773029a 0xeb4022801f0126 0x1cc047802301be 0x25ca055c037004e)) (q (w 0x14439c812107ae 0x2cd417a8d790b7e 0x241a028c15b03ee 0x28c10289530396) (w 0x2a045388973020e 0x1444f2876907ae 0x23c03980ab0906 0x11401383ad01be)))) (q (q (q (w 0x2c60118037003e 0xa6c3a082e10c7d 0x2ddc49288751476 0x17242e380e9156e) (w 0x1ce401d87f50ff2 0x2c409081e30e32 0x1444f2875f07fe 0x1cc04783ad0e0e)) (q (w 0x120c013866f0ed2 0x37c01b80450156 0x1eba01dc023003e 0x10485e88b11e2e) (w 0x19bc28580a9022a 0x1da424183eb0c0a 0xeb4039851904a2 0x21e430b405187fe))) (q (q (w 0x3c420c8041180e 0x1cc28c866f01ca 0x1da424183eb075a 0x10422485988083) (w 0x24144a8854b013a 0x1440eb81f501aa 0x44b459a89e507fe 0x1c1c21e84e71dde)) (q (w 0x2ac01d818901be 0xeb40478073006e 0x8c00f8045004e 0x23bc08080608083) (w 0x27941ff80970616 0xeb44b8893b03ee 0x9c039808f01be 0x2792028c023003e)))))) (q (q (q (q (q (w 0x1ce428585bf05ea 0x104028812103c6 0x1c1c011803b0312 0x1cc04783ad003e) (w 0x120c013866f006e 0x2ac08b80450156 0x1be45e58356806f 0x24c07c403b9dba)) (q (w 0x44b459a8dfc8083 0x23c21e84e71dde 0x7c01180df1e0a 0x7dc6fe4051806e) (w 0xc9c2e28125129a 0x56c782805112da 0x23c02280df006e 0x622028c023003e))) (q (q (w 0x1914102894d18fe 0xdc047802701aa 0x25e00f80231e0a 0x3bc758883b1789) (w 0x1954480409d875a 0x25342d287f710fe 0x25c4b68327013a 0x1dcc1d889e507fe)) (q (w 0x47c3318f0514a2 0x9c1d6804502b6 0x37c01b8041011e 0xde0288023003e) (w 0x10f42ee86fd03a1 0xcd43c98f0680a3 0x269443287d10ab6 0x3eec0b186cb00ce)))) (q (q (q (w 0x1f4c45187fb05be 0xbcc1a4883f1082 0x1d840f18769075a 0xffc3028663045e) (w 0xa2c281872280cf 0x1694689881d225a 0x3bc0af894d20fe 0x27941ff806701ca)) (q (w 0x1dcc11786630762 0x28a44b6832714a6 0x23c01383ad02b6 0x166c02883d70082) (w 0xdc022859f018e 0x3c14011801f01be 0x247a01bc01f0046 0xc1a022c1d3009e))) (q (q (w 0x74c497404f95da 0xb0a028c1dd0126 0x16fc38b89150912 0xdc0328b3505ea) (w 0x24e2033c01f000e 0x114033808f8f82 0x120c02781dd03a6 0x194011801f00a2)) (q (w 0x2482022c007006e 0xa14151404f806e 0x10c440482c11162 0x21c1178b4301ae) (w 0x27dc1c88a1b0662 0x13c6f1877707ae 0xbc43b4866f0906 0x1c01b8065143e))))) (q (q (q (q (w 0x1460228023003e 0x122489640218042 0xdc01c808e80cf 0x2cd446680668073) (w 0x19c3e08a8880cf 0x12ac501808712e6 0x378c003803700ca 0x144010803907ae)) (q (w 0x19e00f8023008a 0x19c14687c10091 0xdc03280391bc6 0x1140288023000e) (w 0x21425d40218042 0xe64fe8785166a 0x249c52983c51bfa 0x3c143bb8041142a))) (q (q (w 0x84011801f07ae 0x2482010c027006e 0xbc406680d50406 0x8c003803700ca) (w 0x80c06a4045803e 0x1465878b608093 0x24c53f89750192 0x1c01b80650046)) (q (w 0x21c146897280cf 0xffc13f804900ce 0xda4012804513ca 0x9c4032801f0046) (w 0x1160138007006e 0x2cd46dd84e32259 0x3bb40ba85f4810b 0x1947a8843d0e96)))) (q (q (q (w 0x196c1dc8007006e 0x1692043c0230ee6 0x24b43b9865b0772 0xdc00f802307ae) (w 0x19cc22f8480811f 0x13bc2ab85590ada 0x1fc2df912d07ce 0x1da43838d130bf2)) (q (w 0x23ac2a9820b0c0a 0x21cc44488ab0996 0x1940e2808f103a 0x196c35f83b9000e) (w 0x24b4043822f0ee6 0x24c497801f07ae 0x23e01b83ff0046 0x40ac33288b52259))) (q (q (w 0x9bc48f808f012f 0x23e0118037003e 0x3ac07980951aed 0x2074215842504b6) (w 0x132c49f85190b32 0x150c47c80710616 0x7140eb8209041a 0x120c50383ff0772)) (q (w 0x8bc003803700ca 0x24c5028a030c0a 0x2764b280970046 0x27940478de30092) (w 0x196c022826f010a 0x9c1eb87730eee 0xdc0108271003e 0x25b2013c023000e))))))) (q (q (q (q (q (q (w 0xffc0248ba900a2 0xe444f28761045e 0x47c0ee8a15124e 0x1dcc7828777010a) (w 0xdc010827100ca 0x8c00f8027000e 0x378c78289fc8043 0xdc013802116c6)) (q (w 0x44ba010c01f0046 0x17f42e7909d160e 0x165c08e40278412 0x27c0ea89e4808b) (w 0xc24178826f010a 0x9c401383d71436 0xdc0328021008a 0x8c00f804f000e))) (q (q (w 0xbec02983d0808b 0x12cc2b68c3f0e96 0xe443b981dd08be 0x9c4011801f0eee) (w 0xdc01080650b2e 0xad47a4404f800e 0x1fa45698f6507a2 0xbcc45380e501e6)) (q (w 0x26c4375804f12fe 0x2074455912d1876 0x71468985a500fe 0xe4433089310d7e) (w 0x2144f283ff010e 0x24bc022877704fe 0x7741eb892d0126 0x9c4011801f0ee6)))) (q (q (q (w 0x1c01080650b2e 0x182027c0371226 0x207426588eb0416 0x8bc1ff804f0b4a) (w 0x2140ee839113ca 0x198413887730eee 0x11400380650b2e 0xf5c4968093125e)) (q (w 0xdc00f80210046 0x7c011803716c6 0x294c01c8a5e809f 0xc241eb80451e0a) (w 0x165c020804f1bc6 0x84003803700ca 0x294a01cc023003e 0xc241eb89fd013e))) (q (q (w 0x165c020804f1bc6 0x84003803700ca 0xe41ff8023003e 0x8c00f8f05008a) (w 0x1d04194858a8073 0xc2c02b8bcd120e 0x25cc3a3812d0852 0x120c04f82590a86)) (q (w 0xc241d383d700ce 0x24c0328de32062 0x26bc3b9865b0092 0x9c0228021010a) (w 0x1c01b803904e2 0x274011801f009e 0x1dcc042865b13ca 0xc241eb80450092))))) (q (q (q (q (w 0xdc6f1803904e2 0x8c027801f000e 0x27f4676809e80a3 0x378c78280850082) (w 0xc240228065023e 0xe413880270042 0x7c0278007006e 0xe1a003c0510046)) (q (w 0x844537401f8492 0x8e2a380d08043 0x14ec37f803b008d 0x296a013c0690d0a) (w 0x17c0034037827e 0xe62ee80ca800f 0x10f401f8edd2259 0x1ea01dc5dd09ce))) (q (q (w 0x1f46b88cdd08e2 0x2d9c107403f8132 0x13a489681a70442 0x20b4140882f007e) (w 0x13d201fc1130132 0x6d476840458b7a 0x13e0c8853b0bb2 0x14681586652259)) (q (w 0x16ba02bc0071045 0x111c0ac4061800e 0xa9a033c00700c2 0xaf488682b3000e) (w 0x181c33382cd04ae 0xa848124069800e 0x1f6003833b162e 0x6ec0a182a10521)))) (q (q (q (w 0x1fe003833b048a 0x2a944f283d71c31 0x3403a408580be 0x1d60888b94801b) (w 0xfd2043c1a114f5 0x24042408f96e6 0x17c5128b3d000e 0x214047805f010e)) (q (w 0x2402f80148013 0x222042c2f9002b 0x44c34b8a5f0a4a 0x2400a801d0126) (w 0x1c04280671272 0xf8407d87ea810f 0x297c047c46f0d3a 0x25f204ec007002a))) (q (q (w 0x22455983bf00fa 0x2400e8087013a 0x2a4c4f280671272 0x1c04280150126) (w 0x260048015016a 0x2200ec39d1419 0x1072004c01518c2 0x1c0fd804d1646)) (q (w 0x9ac02a8180802b 0x11e4163807b00f2 0x10b44c0833d083a 0xd9c592836307c6) (w 0x243c8810904ce 0x24da026c0070486 0x17c512405580be 0x1e61048b0680cf)))))) (q (q (q (q (q (w 0x1840268e1901a5 0x1e44446833d002a 0x90c3a883670012 0x1f600382670212) (w 0x2162608cab06e1 0x21e00385af00c9 0x2262bb87c101a5 0xc2c12c866f1bd9)) (q (w 0x75c548840100e2 0x19940138959121e 0x405c2aa8079042e 0x2242d887151426) (w 0x42400487910852 0x15dc512803d14ba 0x373c0044027800e 0x1c62bb80d3007b))) (q (q (w 0x25ec038814b0dc9 0x1f402f8087004e 0x15642dc812e804f 0x9e013805480e3) (w 0x34c19e80151c31 0x1341b183670ea2 0x42456e824300c2 0xe441b480090f22)) (q (w 0x5602a8007004e 0x9e19f80ff06c5 0x1d201bc03714d5 0x1f04004404d800e) (w 0x17c01e8a7a80eb 0x28bc17b873c80f3 0xb9c2848ef116be 0x7ec19180690642)))) (q (q (q (w 0x157c29c82431542 0x17c5368079009a 0x1efc0044069800e 0x1a602f8a2500d2) (w 0x9a03ec07514f5 0x7444bd4027800e 0xd92043c4210852 0xcf41f281d71812)) (q (w 0xacc1bc8ecb131e 0x1bec37c90170446 0x8842a982dd0e52 0x13043fa84c5121e) (w 0x33840938a5d0906 0x21c00a853900d2 0x1e40fd82430646 0x2a42043c00700be))) (q (q (w 0x17c0fd8087009e 0x1a42bb84eb00f2 0x13e02f8a2500be 0xf2034c3331715) (w 0xa3c013403d80be 0x21243e980dd044e 0xda476e842106e2 0x544645825902b6)) (q (w 0x14241a281151aea 0xda4004862f0b66 0x2974027801502b6 0x29ec026855f0a72) (w 0x1e602f8a6d007a 0x15bc21383a318f1 0x1e45488a3d11fa 0x29b42af803d14f6))))) (q (q (q (q (w 0x1c9201ec00700be 0x9c57f83cf0c46 0xa3c35085930a3a 0x29dc4788f83008e) (w 0xda433386850dea 0x13c0958a910c0e 0x1c5483f912d14ba 0x540ad803d0aee)) (q (w 0x1c452805f0a72 0x1e602f80091916 0xa3c1d187a10a39 0xda44788f83008e) (w 0x4ac548857702b6 0x29740278015007a 0x1c03c805f0a72 0xf6004805f1916))) (q (q (w 0xf41d2839d1449 0xf2c16d4015802a 0x99412282690532 0x53c03d403d800e) (w 0x11e034804d028e 0x283449b810915f1 0x13e003805f002a 0x2d7c01e81fb09d5)) (q (w 0x4ec01382a100d3 0xcec121824500fe 0x1c02f8015141a 0x29b4023807c80f3) (w 0x289402f8015141a 0x21d40b3404780be 0x1c643fa87f912ba 0x1f6241866f0242)))) (q (q (q (w 0x1b5403e82ad12f5 0x1cc19283cd048e 0x120c0278ce100f2 0x2a4429c8a5d008e) (w 0x54506800b01b2 0x1c02f807514f6 0x17c023857709d6 0x1fa023c05f144a)) (q (w 0x2834023804f0a82 0x1a203cc01500be 0xecc121813b004e 0xcec02383910542) (w 0x545068079009e 0x17c512800700be 0x11e0308920802b 0xf5c03088311255))) (q (q (w 0x1efc49a404f802a 0xd5403d813500c3 0x11c1eb804f0666 0x24032804d16e6) (w 0x52027c0150ede 0xf242b7406987ae 0x168c0ae89790bd2 0x9642af81f90f92)) (q (w 0x394470407980e6 0x30c186806b0ade 0x2fc03c800514f2 0x157c0ad876f04b2) (w 0x1e63df8a8e80d7 0x1e403587c11401 0x147c385406b8126 0xccc1e480c11de2))))))))) (q (q (q (q (q (q (q (q (w 0x134034806b00fb 0x540048b7305f2 0x540df82ec80d7 0x1a439b407f800e) (w 0x13e027806b0012 0x1f2035c0b70011 0x13600a804d16e6 0x1a4026806b1431)) (q (w 0x1360278a17009e 0x2d02027c7c104e1 0x584050406b800e 0x54237869d07c2) (w 0x208c00a407d800e 0x1a40048061000e 0x243c8808e80c3 0x3652043c007002a))) (q (q (w 0x21c0c74089957e 0x18409580690012 0x1a403c807f009a 0x18600a80930012) (w 0x24030806913d1 0x240348e1680c3 0x287203cc06100d3 0x208c49040878256)) (q (w 0x21c047c007002a 0x24c0898a1500fe 0x1f450c409d802a 0x23c04e812b142a) (w 0x18403c807f009a 0x18400a8093143a 0x1ea026c06113ee 0x90c09d8027007a)))) (q (q (q (w 0x541df833b0542 0xf600a81f1000e 0x1c0268b050029 0x2a3c5598978809b) (w 0xcec3b7800c80c3 0x1a2006c007077e 0xe6c500406980ea 0x1a4026807f0772)) (q (w 0x1fc1dc8a1880eb 0x1d6026806900ea 0xee400483b3009d 0xe4419d82a1001a) (w 0x5403a803d009a 0x1a450c4009800e 0x1d401e83b90012 0x20403d4009809a))) (q (q (w 0x1c207400d80ee 0xf6003835e802b 0xd92026c00706c5 0x1c452404f800e) (w 0x1d600380fe80d3 0x44203cc00706b1 0x1c1ad407d800e 0x206003833a80ff)) (q (w 0x23b2047c0070679 0x1c4b0409d800e 0x2a60038980813f 0x26fa055c0071345) (w 0x1c1b540b1800e 0x2fe00387a0816f 0xdf2060c007139d 0x1c32140c3800e))))) (q (q (q (q (w 0xe0038002818f 0xe62064c00701e9 0x1c10d40cb800e 0x346003882a819b) (w 0x28aa069c0071119 0x1c42c40d7800e 0x3760038aca81b3 0xf0a06fc0071321)) (q (w 0x1c1c140e1800e 0x3ae003871081d3 0x2c22077c007078d 0x1c58840f1800e) (w 0x3d6003856a81e7 0x2caa07bc0071635 0x1c4ef40f9800e 0x3f6003899681f7))) (q (q (w 0x42207fc0070b61 0x1c1de4101800e 0x42600383be820f 0x6fa085c007061d) (w 0x1c133410d800e 0x10e00380428223 0x2a089c0070479 0x1c582400b800e)) (q (w 0xce0038032822f 0x7a208dc0070489 0x1c182411d800e 0x4160038104823f) (w 0x6ea091c007026d 0x1c1124125800e 0x25c4014815c800f 0x161ce800502b6)))) (q (q (q (w 0xa649380f714b9 0x29b207bc9e51549 0x17c53d412f8d8a 0x4de05a86c6826b) (w 0x40e062853f0205 0x1ea09ccb3f04f1 0x1ea068c0f301a2 0x132079c07500fa)) (q (w 0x3d203ec07d0226 0x1f403d8075028e 0x44e040811b024a 0x44b2092c2bb0625) (w 0x2ac126413b86da 0x4f602b89268157 0x4c20a0c05f150d 0x4c60bf81850106))) (q (q (w 0x28920a1c11107c5 0x3cc1bb414780ae 0x52e50483388293 0x4c20a3c147126d) (w 0x2262098c2030202 0x42c804820f014a 0x331c0a48b011676 0x30406c8a5d0a9a)) (q (w 0x296004802501c2 0x13600480ab0099 0x148c0158103041d 0xde423d87f30bb6) (w 0x15bc2ba86d70e3e 0x1e430185f915aa 0x6cc3b980c10046 0x243bb80d9119a)))))) (q (q (q (q (q (w 0x3f409d831e8057 0xedc00e40ab81fe 0x2642a680aa803b 0x17c55040ab8012) (w 0xe1c09c80d08183 0x4240408093019a 0x240128a4e819b 0x434088893681a3)) (q (w 0x40e004814081c3 0x42e03281fd1541 0x4e607d801900be 0x3c6088891701e1) (w 0x1eac89680dd055d 0x9f41298dbd166a 0x4463e4813481bb 0x7f409dc1a11542))) (q (q (w 0x50602f8a6d154a 0x502061c0c301b9 0x37602f8aa50032 0x4fc0a0c7c10269) (w 0xb54062414d94da 0x8845c2872b017a 0x264107808b015e 0x372045c0090a9a)) (q (w 0x372057c05f029a 0x306c1a240bd8f82 0x4d4057862f0abe 0x2be02f8a6d017a) (w 0x31600485070d01 0x155c5dc85bf0b15 0x15bc45785f9029b 0x18bc4d386eb1356)))) (q (q (q (w 0x53e52e84830046 0x2f409a80ab0aa9 0x37402f89370f22 0x8ec04780d28157) (w 0x53c3908727050e 0x3fc070862f0046 0x4b42aa8009126e 0x4c4078897b018a)) (q (w 0x181408080bd026a 0x283405780dd0f22 0x2974330893701c2 0x23e081805f0156) (w 0x2cdc5ab8ac51601 0x3b04879806900f6 0x405c23487828157 0x2c0404c81a70116))) (q (q (w 0x1e440558b690a9a 0x177458085548117 0x1f040458a7a8133 0x26453d408b82b6) (w 0x3743c8808b0f82 0x33a045c05f011e 0x69400191090b7e 0x112c41b81248007)) (q (w 0xc4ac84011306 0x59448786e50f7e 0x1fd444e801b098a 0x1f042608a7b10ae) (w 0x181400081e30852 0x18bc4d380dd0eba 0x81c12e812711ce 0x23c00e8ce10906))))) (q (q (q (q (w 0x22c52e8661015e 0xe02f8a0d0206 0x7d4037857f0a15 0x29ea00dc4830cc2) (w 0x243c5c386e51ea6 0x3384001897b0036 0x74093808b14ba 0x2bc02f8a0d011e)) (q (w 0xe000810301ba 0x6e03d80bf1869 0x46c040843b003d 0x6e079801a803f) (w 0xd5c08e82330139 0x9941c583870096 0x20403e80cb0036 0x1afc001801f0236))) (q (q (w 0x2902001c0090c5e 0x73200dd12d0142 0x1bcc41680231142 0x2de200fc0090402) (w 0x4c09a86f304fa 0xc02f8a9114da 0x4e02f8a6d0276 0x3c2037c05f170e)) (q (w 0x1bcc01187af05ee 0x1f607f81010402 0x8540468b370035 0x3a8200dc0ff0202) (w 0x2a8400d8a5d004a 0x50c08080bf00fa 0x2a4450680e1126e 0x29ec00985770006)))) (q (q (q (w 0x6e004805f00de 0x4428984290595 0xa04670822112f6 0xfc00f82010de6) (w 0x56c00e80190dca 0xc5488a0d0036 0x17c0378a7b0026 0x20c11981048027)) (q (w 0x8ca00dc11b0266 0x9c01e807b0096 0x44c638811b0102 0xd5c21e811d0036) (w 0x2a44131838b070e 0x4c040811b00be 0x1efc07d40038006 0x6e08687768027))) (q (q (w 0xe00d80670006 0x4f478280571269 0x504033401b8272 0x3c14230401d8036) (w 0x6c3c8801d027a 0x2b40288a5a8037 0x149a00ec0ff0412 0x1ba42618727030e)) (q (w 0x13a456186150152 0x3ab47a08edd0df2 0x3f489685d90142 0xdd4004800301fe) (w 0x1a34091401f8202 0x2a841ba84e9003e 0xa407e912d00ae 0x40407f801d00be))))))) (q (q (q (q (q (q (w 0x6e00480030036 0x3b0414787530099 0x76001806900d6 0x249c49a8f0500a9) (w 0xc2c2fb401b8036 0x321c064401f8006 0x9e001800901f2 0x6c0138f05170d)) (q (w 0x386201ecf05144a 0xf4550803f816a 0x17c00d80270aee 0x12e0ab8a7a807b) (w 0x2a9201ec05f007a 0x2a8a028cf050232 0x1f040288aa101d2 0x289201ec03d00be))) (q (q (w 0x12a028ca231e0a 0xf602f8051007a 0x24001801901d5 0x6c50a8dfd0097) (w 0x31c201ec03d14a2 0x10ec75f802f033e 0x1a4065804d01ea 0xc084808101ae)) (q (w 0x13609f810e805f 0x70445b818b0fd9 0xcb4288857b0de2 0x212c45688071aae) (w 0x2a443318ebb1092 0xbec18182fd105e 0x10a40938a871532 0x2c2028c0090006)))) (q (q (q (w 0x6a434683db01e6 0x1b3c75d832f1522 0x1442258857157e 0xee44bd820f0852) (w 0x10040d381d70a9a 0x4fc0ad80a5154a 0x1460018f0512b2 0x172037c5dd1601)) (q (w 0x3374443407b9e0a 0x3cc81780770fea 0x144214807b01ca 0x2834037897b041e) (w 0xa3c00e804d00be 0x56c78281a717e6 0xf409f83b90036 0x32e4267401d8006))) (q (q (w 0x58c225847d0506 0x22b43fd88571aae 0x21244258abf113e 0x10a411b80772172) (w 0x49c0ad8979041e 0x75c12c8a850c0a 0x722026c0090006 0x1944486805180da)) (q (w 0x2b0411b406d8006 0x2bbc4bc804d205e 0xb43ae840100da 0x255c57b825903ae) (w 0x2a3c0d3865b0142 0x39403480f300f2 0x24c3bb87730db2 0x26c02f8aa116ae))))) (q (q (q (q (w 0x745428a0b006e 0xf409f83b90036 0x19a00ec0090006 0x7600e8a231e0a) (w 0x1ac59b8d1306f1 0x45c02e403780d2 0x1662348058809b 0x405c3d5831b05ad)) (q (w 0x10d41ab807900fe 0x31a42398c891602 0x134079807700b2 0xdc01d820f00be) (w 0x20400d815b034e 0x30401e801d022e 0xafa00ec01d022e 0x16cc0b681790a12))) (q (q (w 0xde06387730abe 0xee0018c7f0251 0x364c41489830089 0x1bc436188b7117a) (w 0x112c17d82fd0e4e 0x82c4a68ced00e2 0x122c375803b0aa6 0x215c6ab832d0a22)) (q (w 0x200444f87d3115a 0x302c4238849157e 0xee44b68d1903c6 0x198c5148a5714b6) (w 0x1d744fe876b04b2 0x116004800314a6 0x20641b882e31aed 0x22407680e70916)))) (q (q (q (w 0x10bc2bc8095157e 0x7c40e881b0392 0x240401d894d0616 0x75c102864518fe) (w 0x293c0938097008a 0x9643b5875d006e 0x10401686050cc6 0x56c02f8a5d0056)) (q (w 0x295c52983b90036 0x27f401e8a5b1452 0x6e0048003003a 0x285200fc05f14b9) (w 0x7a00dc01d0036 0x6e00e801b022e 0x3ea00ec14101f5 0x2e1c085801f8f82))) (q (q (w 0x7a01bc057026a 0x9640cc80650186 0x24dc04986bf125e 0x24b4495891f122a) (w 0xde0048003006e 0xdec07d80570281 0xf62f483428077 0xdec07d803b0469)) (q (w 0xde00d805f006e 0x47c02b80b70039 0x3a400f401d820e 0x17c00e892b126e) (w 0x2e1c075401d806e 0x38a00fc0090006 0xde075801f0126 0xee00180090036)))))) (q (q (q (q (q (w 0x29ec002809305b1 0x1cc01d80059402 0x1201dc0030036 0x17c039803b0096) (w 0x16001801d0036 0xde0018009006d 0xf4539812b14c1 0xdc5008a7b0126)) (q (w 0x6c02f800506f6 0x2a4a002c003003a 0x24c3e080431566 0xc07583b3003e) (w 0x3a408c40378012 0xdc08b8a7a8077 0xbc06640378076 0x3ac2bb801f005f))) (q (q (w 0xdc21e803b02b6 0xba00fc0090006 0x10f400f8a7b00c6 0x1402f803b006e) (w 0x6c255801d02b6 0x15c49040058006 0x1400ec05f028e 0xc04389f6803f)) (q (w 0x9c017ca250126 0x6c00f8a1900be 0x45c512401f800a 0x1400f803780be) (w 0xc09580f8800b 0x24c149401f8012 0x17c550803b813e 0x12ac0018009126a)))) (q (q (q (w 0x106002801b007b 0x2a3c04989bb1541 0x6c02080f9003e 0x24001800514f2) (w 0x2a8c4bb8b16803f 0x4240748a8f00c2 0x3ac02f8aa10126 0x2a1452180070766)) (q (w 0x1cc0ad8a0b0102 0x1453c801f007a 0x288c00480030036 0xc740324005800a) (w 0x8c440a400780be 0x112c49f88570456 0x4b421489590802 0x75c104867b0616))) (q (q (w 0x2fcc552890f12f6 0x180c54c8a87141a 0x3ab402483750046 0xee408080ff00ae) (w 0x7e00480030aee 0x814475898716fd 0x2134605891501aa 0x96421884831162)) (q (w 0x247c49b8093125e 0x1c02f801f125a 0x141dc801b0956 0x152003c0090006) (w 0x1e00381170066 0x1ecc3a484210109 0x7200fc6f31da2 0x154c4014007800e))))) (q (q (q (q (w 0x12b437589031b26 0x355c19682fb0616 0x227c3e988ad0512 0x57411b88471092) (w 0x26c03983b903c6 0x843ae82590cc2 0x76004800314c6 0xcb4019c2eb0895)) (q (w 0x206c3e98b7710ba 0x814481830b11c6 0x191406a856503ae 0x198412c801d12de) (w 0x27fc0978a630042 0x24001831d0772 0x16fc55f801e803b 0x25ec0b481930fea))) (q (q (w 0x1cc0ad8a910022 0xc09581270b3e 0x22cc32d814a8023 0x2afc3e986cf0e86) (w 0x1fdc3fa87f9113e 0x78c0ae8d0d0eba 0x24c3b9897514fe 0x167c03983b90022)) (q (w 0x24001812b05de 0x108455f80848023 0x5a477687490fea 0x2a4400b86f31da2) (w 0x1774093815b0772 0x10841cf40178006 0x1fec185885f0896 0x75c10281691212)))) (q (q (q (w 0x24c3b980d519d6 0x442ee8039002e 0x49c095802501ee 0x167c03983b90bde) (w 0x26c2008c0090006 0x3d3c64040178172 0x112c0d8842108be 0x22c4457886110ee)) (q (w 0xee415880e5002e 0xc18585dd0b3e 0x217c01989b0802f 0x5c3fa87fb16ee) (w 0x339c10288f90616 0x142c0a2803901aa 0xac01680db140a 0x445018a0d0126))) (q (q (w 0x12ac02f831d003a 0x4039815b0772 0x1c00d80090006 0xbec0294001800a) (w 0x2ec00782788023 0x28c21e84e71cee 0x25ec7a982a50552 0xc9408a8121079a)) (q (w 0x1abc241850b09d2 0x1cc1dc84ab1522 0x17bc06f80f70102 0xc08b8a87148e) (w 0x441e9400f8012 0x3014128827314b2 0x44b42df87490e96 0xee476e87b31626)))))))) (q (q (q (q (w 0xc41686f30102 0x13c28a890e8023 0xee403480152212 0x240018a870cf6) (w 0x9dc079804e802b 0x1c9c89682d105a6 0x100422582fb00a6 0x3b443a4801512b2)) (q (w 0x45c00580810772 0x1bcc2f780df01ee 0x56001882d0046 0x9441bf805b01e5) (w 0x2964048809d009e 0xbec18d8b5b0796 0x70c029847d014e 0x542df9017064a))) (q (q (w 0x44210843506ae 0x201455b87d310be 0x34343fa87f90ff6 0x1bcc7b1897b0242) (w 0xc7453684a3001e 0x45c02f8a870cf6 0x1cc0ad83b90956 0x204002801b000e)) (q (w 0x2400180010016 0x285c02f802e8003 0x1c002801b063a 0x600080370002) (w 0x24002c09307ed 0x406080078006 0x4a000c01b0956 0x2972005c707006a)))) (q (q (w 0xc00489270076 0x17c01887070016 0x24c53f400b8002 0xc6a386750cd2) (w 0x127c3c1400f8012 0x5243c28b332132 0x248a008c00915b2 0x2407d8c5d0202)) (w 0xa409f80650f7e 0x4383800b00be 0x17 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,112),(1,40),(2,1121528263913046057),(3,16712073416),(4,229),(5,4832370712),(6,110510717673609),(7,925801),(8,139104328941769),(12,2072663),(19,819721109389361177),(26,139104328802505),(31,136905305538657),(35,14428930072),(40,17282053248811273806551123588829839377),(43,2039961),(47,121),(51,2031680),(58,1220755),(60,12685090965),(73,2040039),(80,123709689569481),(91,139100905996471),(104,9335065928874358128695),(108,2072733),(117,8412152194058772881433),(119,16980590766),(121,1220742),(123,138546787582048),(136,136354475155521),(139,2039991),(155,1121513962543513665),(159,15101255881),(164,1646726),(166,129665522351850251847516182),(170,963870386419859607),(208,1843415),(211,15101141152),(220,1121528263711727764),(330,9150666052579048063017),(423,118210989654080),(480,139103322136735),(808,131951059410985),(876,136905305628891),(882,136355548954711),(909,139102583849032),(1378,123710025072775),(1403,2072764),(1451,1080987619117138040),(1588,8301940165559205372040),(1679,139104328909010),(1707,886400735277397602011667947561),(1869,123709957988553),(2198,14631420108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2742959 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x2944530803514f9 0x4e001800901d6 0x17c552803f14f9 0x438380130aee) (w 0x1c1c00980190016 0x43df800b0002 0x126c006805a8027 0x83c0aa82750166)) (q (w 0x69c1e080ef052a 0x5243c2801100ea 0x3dc5ab8d1f01b2 0x24001813f0bde) (w 0x4dc0ad870700be 0x342008c5ef027e 0x297c4fe81a10032 0x1e405b40118022))) (q (q (w 0x17bc07b8b5715ee 0x4c008870700be 0x1c6a005c0010016 0x4c0058a5f0342) (w 0x2005c0010f7e 0x438380050222 0xc004800b0956 0x17c0d08a6c800b)) (q (w 0x17c3724005800a 0x1600080050e0e 0x12ac0008707000d 0x19c002c0050016) (w 0x140238a168017 0x9c1a780068023 0x43838a17022e 0x44005876f000a)))) (q (q (q (w 0x1c1c01f8a188023 0x2c00885770002 0x14447d4013800a 0x400787070ca2) (w 0x2c0498a1d0022 0x22ba00ac003000a 0x355c2fc856d029a 0x286c0078c6908fa)) (q (w 0x2840498a1d0ed2 0x3400881270db2 0x69c0eb80e5002a 0x1d408b89f71242) (w 0x2c02b80070372 0x43838013000a 0x3a6a001c0090006 0xc234912d158a))) (w 0x1b6400381b901e6 0x2c00087070026 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h64 h96 h106 h108 h110 h122 h123 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742959 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3452,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z808,Z4056,Z808,Z808⟩,Z1516,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z180,Z3668,Z180,Z180⟩,⟨Z992,Z4142,Z992,Z992⟩,Z1771,Z2666⟩,⟨⟨Z497,Z3906,Z497,Z497⟩,Z1190,(R u101 Z1938 101),(R u127 Z2850 127)⟩,⟨⟨(R Z615 u108 108),Z3982,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1375,Z2191,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4074 u96 96),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1553,Z2579⟩,⟨⟨Z293,Z3778,Z293,Z293⟩,⟨(R u21 Z1057 21),Z4162,(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z1810,Z2689⟩,⟨⟨Z519,(R Z3925 u96 96),Z519,Z519⟩,Z1224,(R u101 Z1998 101),(R Z2906 u128 128)⟩,⟨⟨(R Z669 u69 69),Z4000,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1402,Z2233,(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3569,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z923,Z4093,Z923,Z923⟩,(R Z1600 u96 96),Z2619⟩,⟨⟨Z400,Z3829,Z400,Z400⟩,(R u21 Z1085 21),Z1844,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z548,Z3943,Z548,Z548⟩,(R u121 Z1274 121),Z2048,(R u57 Z2926 57)⟩,⟨⟨Z747,(R Z4019 u96 96),Z747,Z747⟩,Z1428,Z2383,(R u64 Z3280 64)⟩⟩,⟨⟨⟨Z148,Z3619,Z148,Z148⟩,⟨Z957,Z4124,Z957,Z957⟩,Z1724,Z2650⟩,⟨⟨(R u65 Z450 65),Z3876,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1142 21),(R u101 Z1890 101),Z2799⟩,⟨⟨Z583,Z3963,Z583,Z583⟩,(R Z1337 u122 122),(R u121 (R u106 Z2096 106) 121),(R u57 Z2955 57)⟩,⟨⟨Z782,Z4037,Z782,Z782⟩,(R u85 Z1475 85),Z2421,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z816,Z4060,Z816,Z816⟩,Z1532,Z2537⟩,⟨⟨Z184,Z3718,Z184,Z184⟩,⟨Z1014,Z4146,Z1014,Z1014⟩,Z1782,Z2676⟩,⟨⟨(R u106 Z501 106),Z3911,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1196,(R u37 Z1959 37),(R u64 Z2861 64)⟩,⟨⟨Z619,Z3986,Z619,Z619⟩,(R Z1390 u123 123),Z2195,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,Z4079,Z894,Z894⟩,Z1559,(R Z2591 u122 122)⟩,⟨⟨Z305,Z3784,Z305,Z305⟩,(R u85 Z1062 85),Z1817,Z2693⟩,⟨⟨Z528,Z3930,Z528,Z528⟩,(R Z1232 u96 96),Z2011,(R Z2910 u128 128)⟩,⟨⟨Z678,Z4004,Z678,Z678⟩,Z1406,(R u37 Z2287 37),(R u127 Z3253 127)⟩⟩,⟨⟨⟨Z113,Z3577,Z113,Z113⟩,⟨Z929,Z4098,Z929,Z929⟩,(R u64 Z1626 64),Z2626⟩,⟨⟨Z404,Z3839,Z404,Z404⟩,(R u85 Z1105 85),Z1856,Z2766⟩,⟨⟨Z555,Z3947,Z555,Z555⟩,Z1309,Z2052,(R u121 Z2939 121)⟩,⟨⟨Z757,Z4024,Z757,Z757⟩,Z1435,Z2400,(R u64 Z3284 64)⟩⟩,⟨⟨⟨Z156,Z3639,Z156,Z156⟩,⟨Z969,Z4128,Z969,Z969⟩,(R u106 Z1749 106),Z2654⟩,⟨⟨Z462,Z3889,Z462,Z462⟩,(R u85 Z1158 85),(R u101 Z1896 101),Z2804⟩,⟨⟨Z590,Z3967,Z590,Z590⟩,Z1341,(R u121 Z2109 121),(R u57 Z3013 57)⟩,⟨⟨Z787,Z4042,Z787,Z787⟩,(R u85 Z1484 85),(R u127 Z2427 127),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3496,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z826 u96 96),(R Z4065 u96 96),(R Z826 u96 96),(R Z826 u96 96)⟩,Z1544,Z2562⟩,⟨⟨Z192,Z3735,Z192,Z192⟩,⟨Z1028,Z4151,Z1028,Z1028⟩,Z1796,Z2681⟩,⟨⟨(R u106 Z505 106),Z3916,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1202,(R u37 Z1970 37),(R u64 Z2879 64)⟩,⟨⟨Z645,Z3990,Z645,Z645⟩,Z1394,(R (R Z2220 u108 108) u123 123),Z3158⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3525,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,Z4085,Z899,Z899⟩,(R Z1577 u63 63),Z2604⟩,⟨⟨Z331,Z3792,Z331,Z331⟩,(R u85 Z1069 85),Z1828,Z2698⟩,⟨⟨Z539,Z3934,Z539,Z539⟩,(R u57 Z1239 57),Z2028,(R u57 Z2917 57)⟩,⟨⟨Z708,Z4009,Z708,Z708⟩,Z1410,(R u101 Z2317 101),(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z936,Z4105,Z936,Z936⟩,(R u37 (R u1 Z1672 1) 37),(R Z2641 u123 123)⟩,⟨⟨Z429,Z3859,Z429,Z429⟩,(R u85 Z1109 85),(R Z1868 u108 108),Z2790⟩,⟨⟨Z559,Z3952,Z559,Z559⟩,Z1313,Z2056,(R u121 Z2943 121)⟩,⟨⟨Z774,Z4028,Z774,Z774⟩,(R Z1443 u96 96),Z2412,Z3317⟩⟩,⟨⟨⟨Z160,Z3652,Z160,Z160⟩,⟨Z979,Z4133,Z979,Z979⟩,(R u106 Z1753 106),Z2658⟩,⟨⟨Z473,Z3898,Z473,Z473⟩,(R u85 Z1168 85),(R u37 Z1906 37),(R Z2830 u63 63)⟩,⟨⟨Z596,Z3972,Z596,Z596⟩,Z1362,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3076⟩,⟨⟨Z791,Z4046,Z791,Z791⟩,Z1496,(R u64 Z2441 64),Z3401⟩⟩⟩,⟨⟨⟨⟨Z35,Z3506,Z35,Z35⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4070 u96 96),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1548 u96 96),Z2566⟩,⟨⟨Z284,Z3762,Z284,Z284⟩,⟨Z1039,Z4156,Z1039,Z1039⟩,Z1800,Z2685⟩,⟨⟨Z515,Z3921,Z515,Z515⟩,Z1215,(R u101 Z1986 101),Z2889⟩,⟨⟨Z654,Z3994,Z654,Z654⟩,Z1398,Z2229,Z3183⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨Z906,Z4089,Z906,Z906⟩,Z1596,Z2613⟩,⟨⟨Z344,Z3821,Z344,Z344⟩,(R u21 Z1078 21),Z1840,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z544,Z3938,Z544,Z544⟩,(R u57 Z1251 57),Z2043,(R u57 Z2921 57)⟩,⟨⟨(R Z721 u110 110),Z4013,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1414,Z2339,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z945,Z4109,Z945,Z945⟩,(R u101 (R u65 Z1698 65) 101),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z441 65),Z3864,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1129,(R u37 Z1880 37),Z2794⟩,⟨⟨Z564,Z3958,Z564,Z564⟩,Z1326,(R u57 Z2076 57),(R u57 Z2948 57)⟩,⟨⟨Z778,Z4032,Z778,Z778⟩,(R u21 Z1449 21),(R u127 Z2416 127),Z3322⟩⟩,⟨⟨⟨Z175,Z3660,Z175,Z175⟩,⟨Z983,Z4137,Z983,Z983⟩,(R u106 Z1758 106),Z2662⟩,⟨⟨(R u106 Z489 106),Z3902,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1180,(R u101 Z1932 101),(R u127 Z2840 127)⟩,⟨⟨Z605,Z3977,Z605,Z605⟩,Z1366,Z2172,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z796,Z4051,Z796,Z796⟩,Z1507,(R (R (R Z2482 u108 108) u110 110) u128 128),Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3456,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z810,Z4057,Z810,Z810⟩,Z1517,(R (R (R Z2487 u108 108) u110 110) u128 128)⟩,⟨⟨Z181,Z3670,Z181,Z181⟩,⟨Z1001,Z4143,Z1001,Z1001⟩,Z1773,Z2667⟩,⟨⟨(R u106 Z498 106),Z3908,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1193,(R u101 Z1941 101),(R u127 Z2852 127)⟩,⟨⟨(R Z616 u108 108),Z3983,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1379,Z2192,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3514,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z4075 u96 96),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1554,Z2586⟩,⟨⟨(R Z294 u69 69),Z3780,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4163,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1811,Z2690⟩,⟨⟨Z520,Z3926,Z520,Z520⟩,Z1227,(R u101 Z1999 101),(R Z2907 u128 128)⟩,⟨⟨(R Z670 u69 69),Z4001,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1403,Z2241,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3570,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z924,Z4095,Z924,Z924⟩,Z1608,Z2620⟩,⟨⟨Z401,Z3830,Z401,Z401⟩,Z1102,Z1847,Z2753⟩,⟨⟨Z550,Z3944,Z550,Z550⟩,(R u121 Z1277 121),Z2049,(R u57 Z2927 57)⟩,⟨⟨Z749,Z4020,Z749,Z749⟩,Z1429,Z2387,(R u64 Z3281 64)⟩⟩,⟨⟨⟨Z149,Z3620,Z149,Z149⟩,⟨Z962,Z4125,Z962,Z962⟩,Z1728,Z2651⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,(R u21 Z1144 21),(R u101 Z1891 101),Z2801⟩,⟨⟨Z586,Z3964,Z586,Z586⟩,(R Z1338 u122 122),(R u121 (R u106 Z2100 106) 121),(R u57 Z3001 57)⟩,⟨⟨Z783,Z4038,Z783,Z783⟩,(R u85 Z1478 85),(R u127 Z2424 127),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z818,Z4061,Z818,Z818⟩,Z1533,Z2541⟩,⟨⟨Z186,Z3721,Z186,Z186⟩,⟨Z1015,Z4148,Z1015,Z1015⟩,Z1785,Z2678⟩,⟨⟨Z502,Z3912,Z502,Z502⟩,Z1199,(R u37 Z1960 37),(R u64 Z2868 64)⟩,⟨⟨Z621,(R Z3987 u96 96),Z621,Z621⟩,(R Z1391 u123 123),Z2196,(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z896,Z4080,Z896,Z896⟩,Z1561,(R Z2592 u122 122)⟩,⟨⟨Z308,Z3786,Z308,Z308⟩,(R u85 Z1064 85),Z1818,Z2695⟩,⟨⟨Z530,Z3931,Z530,Z530⟩,(R Z1233 u96 96),Z2016,(R Z2911 u128 128)⟩,⟨⟨Z697,Z4006,Z697,Z697⟩,Z1407,(R u37 Z2291 37),(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z930,Z4099,Z930,Z930⟩,Z1627,Z2627⟩,⟨⟨Z405,Z3841,Z405,Z405⟩,(R u85 Z1106 85),Z1860,Z2770⟩,⟨⟨Z556,Z3948,Z556,Z556⟩,Z1310,Z2053,(R u121 Z2940 121)⟩,⟨⟨Z763,Z4025,Z763,Z763⟩,Z1436,(R Z2406 u63 63),(R u64 (R Z3285 u63 63) 64)⟩⟩,⟨⟨⟨Z157,Z3641,Z157,Z157⟩,⟨Z970,Z4129,Z970,Z970⟩,Z1750,Z2655⟩,⟨⟨Z465,Z3895,Z465,Z465⟩,(R u85 Z1159 85),(R u101 Z1898 101),Z2806⟩,⟨⟨Z591,Z3968,Z591,Z591⟩,Z1349,(R u106 Z2152 106),(R u57 Z3014 57)⟩,⟨⟨Z788,Z4043,Z788,Z788⟩,(R u85 Z1487 85),(R u127 Z2428 127),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z827 u96 96),(R Z4066 u96 96),(R Z827 u96 96),(R Z827 u96 96)⟩,Z1545,Z2563⟩,⟨⟨Z193,Z3753,Z193,Z193⟩,⟨Z1036,Z4152,Z1036,Z1036⟩,Z1797,Z2682⟩,⟨⟨Z506,Z3918,Z506,Z506⟩,Z1205,(R u37 Z1971 37),Z2882⟩,⟨⟨Z647,Z3991,Z647,Z647⟩,Z1395,(R (R Z2221 u108 108) u123 123),(R u64 Z3160 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3528,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z901,Z4086,Z901,Z901⟩,Z1591,Z2607⟩,⟨⟨Z332,Z3810,Z332,Z332⟩,(R u85 (R Z1075 u69 69) 85),Z1833,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z541,Z3935,Z541,Z541⟩,(R u57 Z1242 57),Z2029,(R u57 Z2918 57)⟩,⟨⟨Z709,Z4010,Z709,Z709⟩,Z1411,(R u101 Z2320 101),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3610,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z941,Z4106,Z941,Z941⟩,(R u37 (R u1 Z1677 1) 37),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1111 85),(R Z1869 u108 108),Z2791⟩,⟨⟨Z560,Z3953,Z560,Z560⟩,Z1314,Z2057,(R u121 Z2944 121)⟩,⟨⟨Z775,Z4029,Z775,Z775⟩,(R Z1445 u96 96),Z2413,Z3318⟩⟩,⟨⟨⟨Z161,Z3653,Z161,Z161⟩,⟨Z980,Z4134,Z980,Z980⟩,Z1754,Z2659⟩,⟨⟨Z476,Z3899,Z476,Z476⟩,(R u85 Z1169 85),(R u37 Z1911 37),(R u127 Z2837 127)⟩,⟨⟨Z597,Z3973,Z597,Z597⟩,Z1363,(R (R (R u106 Z2168 106) u110 110) u122 122),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z793,Z4047,Z793,Z793⟩,Z1500,(R u64 Z2454 64),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3508,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z4071 u96 96),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1549 u96 96),Z2567⟩,⟨⟨Z287,Z3763,Z287,Z287⟩,⟨Z1040,Z4157,Z1040,Z1040⟩,Z1801,Z2686⟩,⟨⟨Z516,Z3922,Z516,Z516⟩,Z1218,(R u101 Z1987 101),Z2891⟩,⟨⟨(R Z665 u69 69),Z3997,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1399,Z2230,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z920,Z4090,Z920,Z920⟩,(R u127 Z1597 127),Z2615⟩,⟨⟨(R Z349 u69 69),Z3823,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1080 21),Z1841,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z545,Z3940,Z545,Z545⟩,(R u121 Z1265 121),Z2045,(R u57 Z2922 57)⟩,⟨⟨(R Z723 u110 110),Z4014,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1422,Z2344,(R u64 Z3277 64)⟩⟩,⟨⟨⟨Z139,Z3616,Z139,Z139⟩,⟨Z946,Z4110,Z946,Z946⟩,(R u101 (R u65 Z1703 65) 101),Z2647⟩,⟨⟨(R u65 Z443 65),Z3866,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1130 21),(R u37 Z1885 37),Z2795⟩,⟨⟨Z565,Z3959,Z565,Z565⟩,Z1328,(R u57 Z2080 57),(R u57 Z2950 57)⟩,⟨⟨Z779,Z4034,Z779,Z779⟩,(R u21 Z1452 21),Z2417,Z3323⟩⟩,⟨⟨⟨Z176,Z3661,Z176,Z176⟩,⟨Z985,Z4138,Z985,Z985⟩,Z1761,Z2663⟩,⟨⟨Z491,(R Z3903 u96 96),Z491,Z491⟩,Z1182,(R u101 Z1934 101),(R u127 Z2841 127)⟩,⟨⟨Z608,Z3978,Z608,Z608⟩,Z1367,Z2175,(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z797,Z4052,Z797,Z797⟩,Z1511,(R (R Z2483 u108 108) u110 110),Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z812,Z4058,Z812,Z812⟩,Z1518,(R u57 Z2490 57)⟩,⟨⟨Z182,Z3672,Z182,Z182⟩,⟨Z1011,Z4144,Z1011,Z1011⟩,Z1774,Z2674⟩,⟨⟨Z499,Z3909,Z499,Z499⟩,Z1194,(R Z1957 u110 110),Z2855⟩,⟨⟨(R Z617 u108 108),Z3984,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1384,Z2193,(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3515,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4076 u96 96),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1556,(R Z2588 u122 122)⟩,⟨⟨(R Z298 u69 69),Z3782,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1060 85),Z4165,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1813,Z2691⟩,⟨⟨Z521,Z3927,Z521,Z521⟩,(R Z1229 u96 96),(R u101 Z2000 101),Z2908⟩,⟨⟨Z671,Z4002,Z671,Z671⟩,Z1404,Z2242,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z926,Z4096,Z926,Z926⟩,(R u64 Z1610 64),Z2621⟩,⟨⟨Z402,Z3833,Z402,Z402⟩,(R u85 Z1103 85),Z1848,Z2764⟩,⟨⟨Z551,Z3945,Z551,Z551⟩,Z1282,Z2050,(R u57 Z2928 57)⟩,⟨⟨Z753,Z4021,Z753,Z753⟩,Z1430,Z2389,(R u64 Z3282 64)⟩⟩,⟨⟨⟨Z150,Z3632,Z150,Z150⟩,⟨Z967,Z4126,Z967,Z967⟩,(R Z1734 u42 42),Z2652⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,(R u85 Z1156 85),(R u101 Z1894 101),Z2802⟩,⟨⟨Z588,Z3965,Z588,Z588⟩,(R Z1339 u122 122),(R u121 Z2102 121),(R u57 Z3002 57)⟩,⟨⟨Z784,Z4040,Z784,Z784⟩,(R u85 Z1481 85),(R u127 Z2425 127),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z821,Z4062,Z821,Z821⟩,Z1536,Z2551⟩,⟨⟨Z187,Z3722,Z187,Z187⟩,⟨Z1016,Z4149,Z1016,Z1016⟩,Z1787,Z2679⟩,⟨⟨(R u106 Z503 106),Z3914,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1200,(R u37 Z1961 37),(R u64 Z2873 64)⟩,⟨⟨Z622,(R Z3988 u96 96),Z622,Z622⟩,(R Z1392 u123 123),(R (R Z2217 u108 108) u123 123),(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z4083,Z897,Z897⟩,Z1565,(R Z2593 u122 122)⟩,⟨⟨Z309,Z3789,Z309,Z309⟩,(R u85 Z1065 85),Z1820,Z2696⟩,⟨⟨Z531,Z3932,Z531,Z531⟩,(R Z1234 u96 96),Z2022,(R u57 Z2914 57)⟩,⟨⟨Z698,Z4007,Z698,Z698⟩,Z1408,Z2299,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z932,Z4100,Z932,Z932⟩,Z1659,Z2630⟩,⟨⟨(R u1 Z408 1),Z3854,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1107 85),(R Z1865 u108 108),Z2771⟩,⟨⟨Z557,Z3949,Z557,Z557⟩,Z1311,Z2054,(R u121 Z2941 121)⟩,⟨⟨Z772,Z4026,Z772,Z772⟩,Z1440,Z2409,(R u64 (R Z3286 u63 63) 64)⟩⟩,⟨⟨⟨Z158,Z3644,Z158,Z158⟩,⟨Z971,Z4130,Z971,Z971⟩,Z1751,Z2656⟩,⟨⟨Z470,Z3896,Z470,Z470⟩,(R u85 Z1166 85),(R u101 (R Z1904 u69 69) 101),Z2812⟩,⟨⟨Z592,Z3969,Z592,Z592⟩,Z1352,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R u57 Z3015 57)⟩,⟨⟨Z789,Z4044,Z789,Z789⟩,(R u85 Z1490 85),Z2430,Z3345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z830,(R Z4067 u96 96),Z830,Z830⟩,Z1546,Z2564⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,⟨Z1037,Z4154,Z1037,Z1037⟩,Z1798,Z2683⟩,⟨⟨Z512,Z3919,Z512,Z512⟩,Z1206,(R u37 Z1974 37),Z2886⟩,⟨⟨Z648,Z3992,Z648,Z648⟩,Z1396,(R Z2222 u123 123),(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3545,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z903,Z4087,Z903,Z903⟩,(R u127 Z1592 127),Z2610⟩,⟨⟨Z334,Z3817,Z334,Z334⟩,Z1076,Z1837,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z542,Z3936,Z542,Z542⟩,(R u57 Z1245 57),Z2030,(R u57 Z2919 57)⟩,⟨⟨Z718,Z4011,Z718,Z718⟩,Z1412,(R u101 Z2322 101),(R u127 (R Z3263 u123 123) 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z943,Z4107,Z943,Z943⟩,(R u37 (R u1 Z1678 1) 37),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z437 65),Z3862,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1112 85),(R Z1870 u108 108),Z2792⟩,⟨⟨Z561,Z3954,Z561,Z561⟩,Z1317,Z2060,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z776,Z4030,Z776,Z776⟩,(R Z1446 u96 96),(R u127 Z2414 127),Z3319⟩⟩,⟨⟨⟨Z173,Z3656,Z173,Z173⟩,⟨Z981,Z4135,Z981,Z981⟩,(R u106 Z1755 106),Z2660⟩,⟨⟨(R Z484 u42 42),Z3900,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1170 85),(R u37 Z1912 37),Z2838⟩,⟨⟨Z602,Z3974,Z602,Z602⟩,Z1364,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z794,Z4048,Z794,Z794⟩,Z1501,Z2457,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3509,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4072 u96 96),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1550 u96 96),Z2568⟩,⟨⟨Z288,Z3775,Z288,Z288⟩,⟨Z1041,Z4158,Z1041,Z1041⟩,Z1808,Z2687⟩,⟨⟨Z517,Z3923,Z517,Z517⟩,Z1220,(R u101 Z1995 101),Z2897⟩,⟨⟨(R Z666 u69 69),Z3998,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1400,Z2231,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z921,Z4091,Z921,Z921⟩,(R u127 Z1598 127),Z2616⟩,⟨⟨(R Z352 u69 69),Z3824,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1081 21),Z1842,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z546,Z3941,Z546,Z546⟩,(R u121 Z1268 121),Z2046,(R u57 Z2923 57)⟩,⟨⟨Z724,Z4017,Z724,Z724⟩,Z1423,Z2349,(R u64 Z3278 64)⟩⟩,⟨⟨⟨Z141,Z3617,Z141,Z141⟩,⟨Z954,Z4111,Z954,Z954⟩,(R u101 (R u65 Z1704 65) 101),Z2648⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1131 21),(R u37 (R Z1888 u5 5) 37),Z2796⟩,⟨⟨Z574,Z3961,Z574,Z574⟩,Z1331,(R u57 Z2083 57),(R u57 Z2951 57)⟩,⟨⟨Z780,(R Z4035 u96 96),Z780,Z780⟩,(R u21 Z1462 21),(R u127 Z2418 127),Z3325⟩⟩,⟨⟨⟨Z177,Z3663,Z177,Z177⟩,⟨Z988,Z4139,Z988,Z988⟩,Z1765,Z2664⟩,⟨⟨(R u106 Z492 106),Z3904,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1187,(R u101 Z1935 101),Z2842⟩,⟨⟨(R Z613 u108 108),Z3979,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1368,Z2179,Z3105⟩,⟨⟨Z805,Z4053,Z805,Z805⟩,Z1512,(R (R (R Z2484 u108 108) u110 110) u128 128),Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z814,Z4059,Z814,Z814⟩,Z1519,(R u121 Z2516 121)⟩,⟨⟨Z183,Z3716,Z183,Z183⟩,⟨Z1013,Z4145,Z1013,Z1013⟩,Z1775,Z2675⟩,⟨⟨(R u106 Z500 106),Z3910,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1195,Z1958,Z2859⟩,⟨⟨Z618,Z3985,Z618,Z618⟩,(R Z1389 u123 123),Z2194,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,(R Z4077 u96 96),Z883,Z883⟩,Z1558,(R Z2589 u122 122)⟩,⟨⟨Z300,Z3783,Z300,Z300⟩,(R u85 Z1061 85),Z1814,Z2692⟩,⟨⟨Z522,Z3928,Z522,Z522⟩,(R Z1230 u96 96),Z2009,(R Z2909 u128 128)⟩,⟨⟨Z677,Z4003,Z677,Z677⟩,Z1405,Z2243,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3574,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z927,Z4097,Z927,Z927⟩,(R u64 Z1615 64),Z2623⟩,⟨⟨Z403,Z3835,Z403,Z403⟩,(R u85 Z1104 85),Z1854,Z2765⟩,⟨⟨Z554,(R Z3946 u96 96),Z554,Z554⟩,Z1288,Z2051,(R u57 Z2929 57)⟩,⟨⟨Z756,Z4022,Z756,Z756⟩,Z1434,Z2395,(R u64 Z3283 64)⟩⟩,⟨⟨⟨Z155,Z3635,Z155,Z155⟩,⟨Z968,Z4127,Z968,Z968⟩,(R Z1737 u42 42),Z2653⟩,⟨⟨Z460,Z3888,Z460,Z460⟩,(R u85 Z1157 85),(R u101 Z1895 101),Z2803⟩,⟨⟨Z589,(R Z3966 u96 96),Z589,Z589⟩,(R Z1340 u122 122),(R u121 Z2106 121),(R u57 Z3003 57)⟩,⟨⟨Z785,Z4041,Z785,Z785⟩,(R u85 Z1482 85),Z2426,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z824 u96 96),Z4063,(R Z824 u96 96),(R Z824 u96 96)⟩,Z1543,Z2561⟩,⟨⟨Z190,Z3724,Z190,Z190⟩,⟨Z1021,Z4150,Z1021,Z1021⟩,Z1788,Z2680⟩,⟨⟨(R u106 Z504 106),Z3915,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1201,(R u37 Z1969 37),(R u64 Z2874 64)⟩,⟨⟨(R Z642 u5 5),Z3989,(R Z642 u5 5),(R Z642 u5 5)⟩,(R Z1393 u123 123),(R (R Z2219 u108 108) u123 123),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z898,Z4084,Z898,Z898⟩,Z1570,Z2594⟩,⟨⟨(R Z323 u5 5),Z3791,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1066 85),Z1822,Z2697⟩,⟨⟨Z532,Z3933,Z532,Z532⟩,Z1235,Z2024,(R u57 Z2916 57)⟩,⟨⟨Z700,Z4008,Z700,Z700⟩,Z1409,(R u101 Z2313 101),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,Z4104,Z934,Z934⟩,(R u37 (R u1 Z1666 1) 37),Z2639⟩,⟨⟨(R u1 Z411 1),Z3858,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1108 85),(R Z1866 u108 108),Z2777⟩,⟨⟨Z558,Z3951,Z558,Z558⟩,Z1312,Z2055,(R u121 Z2942 121)⟩,⟨⟨Z773,Z4027,Z773,Z773⟩,(R Z1441 u96 96),(R u127 Z2411 127),(R u64 Z3290 64)⟩⟩,⟨⟨⟨Z159,Z3651,Z159,Z159⟩,⟨Z972,Z4131,Z972,Z972⟩,(R u106 Z1752 106),Z2657⟩,⟨⟨Z471,Z3897,Z471,Z471⟩,(R u85 Z1167 85),Z1905,Z2813⟩,⟨⟨Z594,Z3971,Z594,Z594⟩,Z1358,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3052⟩,⟨⟨Z790,Z4045,Z790,Z790⟩,(R u85 Z1493 85),Z2435,Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3505,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4069 u96 96),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1547 u96 96),Z2565⟩,⟨⟨Z262,Z3758,Z262,Z262⟩,⟨Z1038,Z4155,Z1038,Z1038⟩,Z1799,Z2684⟩,⟨⟨Z513,Z3920,Z513,Z513⟩,Z1214,(R u101 Z1985 101),Z2888⟩,⟨⟨Z651,Z3993,Z651,Z651⟩,Z1397,Z2228,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z904,Z4088,Z904,Z904⟩,(R u127 Z1595 127),Z2612⟩,⟨⟨Z335,Z3820,Z335,Z335⟩,(R u21 Z1077 21),Z1839,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z543,Z3937,Z543,Z543⟩,(R u57 Z1248 57),Z2042,(R u57 Z2920 57)⟩,⟨⟨(R Z719 u110 110),Z4012,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1413,(R Z2325 u110 110),(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z944,Z4108,Z944,Z944⟩,(R u101 (R u65 Z1692 65) 101),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z440 65),Z3863,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1128,(R u37 Z1874 37),Z2793⟩,⟨⟨Z563,Z3957,Z563,Z563⟩,Z1325,Z2064,(R u57 Z2947 57)⟩,⟨⟨Z777,Z4031,Z777,Z777⟩,Z1447,Z2415,Z3321⟩⟩,⟨⟨⟨Z174,Z3658,Z174,Z174⟩,⟨Z982,Z4136,Z982,Z982⟩,(R u106 Z1756 106),Z2661⟩,⟨⟨Z488,Z3901,Z488,Z488⟩,(R u85 Z1171 85),Z1931,Z2839⟩,⟨⟨Z603,Z3976,Z603,Z603⟩,Z1365,Z2170,(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z795,(R Z4050 u96 96),Z795,Z795⟩,Z1506,Z2470,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3510,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4073 u96 96),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1552 u96 96),Z2573⟩,⟨⟨Z289,Z3776,Z289,Z289⟩,⟨(R u21 Z1052 21),Z4159,(R u21 Z1052 21),(R u21 Z1052 21)⟩,Z1809,Z2688⟩,⟨⟨Z518,Z3924,Z518,Z518⟩,Z1221,(R u101 Z1996 101),Z2898⟩,⟨⟨(R Z668 u69 69),Z3999,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1401,Z2232,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3568,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z922,Z4092,Z922,Z922⟩,(R u127 Z1599 127),Z2618⟩,⟨⟨Z395,Z3825,Z395,Z395⟩,(R u21 Z1083 21),Z1843,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z547,Z3942,Z547,Z547⟩,(R u121 Z1271 121),Z2047,(R u57 Z2925 57)⟩,⟨⟨Z740,Z4018,Z740,Z740⟩,Z1424,Z2382,(R u64 Z3279 64)⟩⟩,⟨⟨⟨Z147,Z3618,Z147,Z147⟩,⟨Z956,Z4112,Z956,Z956⟩,Z1712,Z2649⟩,⟨⟨(R u65 Z449 65),Z3875,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1133 21),(R u101 Z1889 101),Z2797⟩,⟨⟨Z580,Z3962,Z580,Z580⟩,(R Z1336 u122 122),(R u121 (R u106 Z2093 106) 121),(R u57 Z2953 57)⟩,⟨⟨Z781,Z4036,Z781,Z781⟩,Z1470,(R u127 Z2420 127),Z3327⟩⟩,⟨⟨⟨Z178,Z3665,Z178,Z178⟩,⟨Z989,Z4141,Z989,Z989⟩,Z1770,Z2665⟩,⟨⟨(R u106 Z495 106),Z3905,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1189,(R u101 Z1937 101),(R u127 Z2849 127)⟩,⟨⟨(R Z614 u108 108),Z3981,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1373,Z2181,(R u57 Z3111 57)⟩,⟨⟨Z807,Z4055,Z807,Z807⟩,Z1513,(R (R Z2485 u110 110) u128 128),Z3447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
