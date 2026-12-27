import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2752634 : Store4 := (node (node (node (node (node (lf 57349) (lf 136901614297257) (lf 61029808136231) (lf 3457393)) (node (lf 1220629) (lf 125908377247941) (lf 132507191861423) (lf 138550679928886)) (node (lf 6509830173) (lf 15101206735) (lf 14020088509751603462204) (lf 6509830173)) (node (lf 7315234853) (lf 139103322218709) (lf 3473717) (lf 7315234853))) (node (node (lf 13221601413) (lf 8389107765) (lf 66528037642281) (lf 3391869)) (node (lf 30238650327059) (lf 1035945575865442438) (lf 9445818464107209818288) (lf 131956697071716)) (node (lf 10773348923201055662084) (lf 5839151123) (lf 141304224751857) (lf 10773348923201055662084)) (node (lf 4228243471) (lf 69825364451415) (lf 3506497) (lf 4228243471))) (node (node (lf 1122313) (lf 4228341791) (lf 9150666052579048063144) (lf 1294366)) (node (lf 87421711769747) (lf 7315529805) (lf 8121131061) (lf 87421711769747)) (node (lf 10847144912193109417990) (lf 52232641470535) (lf 3547567) (lf 10847144912193109417990)) (node (lf 132503030849705) (lf 122610245099679) (lf 3391829) (lf 132503030849705))) (node (node (lf 113809185431687) (lf 4228358193) (lf 1080994217999302828) (lf 125354795368476)) (node (lf 52229017165851) (lf 7449862223) (lf 1761463) (lf 52229017165851)) (node (lf 101716705222793) (lf 53332555816989) (lf 3375401) (lf 101716705222793)) (node (lf 103916265447589) (lf 59930430971941) (lf 3359079) (lf 103916265447589)))) (node (node (node (lf 1204359) (lf 136351858458792) (lf 13208364209916567142438) (lf 3539315)) (node (lf 46732801187861) (lf 56630687948871) (lf 1974385) (lf 126458065109076)) (node (lf 123705863954577) (lf 132505178595473) (lf 140754468700348) (lf 123705863954577)) (node (lf 15906250925) (lf 139103322218653) (lf 3408183) (lf 15906250925))) (node (node (lf 1543577607) (lf 68723570810925) (lf 15638257893) (lf 3506557)) (node (lf 47832447049751) (lf 127557309087940) (lf 958563) (lf 131956831289446)) (node (lf 810742502202318980) (lf 5704818709) (lf 1157564759124410608) (lf 810742502202318980)) (node (lf 11879702695) (lf 52232641437727) (lf 3227973) (lf 11879702695))) (node (node (lf 9731907717) (lf 8523341879) (lf 62129722662957) (lf 1736788)) (node (lf 837756402579759250) (lf 14832771277) (lf 7852564565) (lf 837756402579759250)) (node (lf 1035927981531652230) (lf 122060220711062) (lf 3178773) (lf 1035927981531652230)) (node (lf 3691421747) (lf 53332690051105) (lf 3211609) (lf 3691421747))) (node (node (lf 44533509398541) (lf 1441185969645944864) (lf 69826572574823) (lf 100066161770526)) (node (lf 52231030431771) (lf 16040730831) (lf 8523849851) (lf 52231030431771)) (node (lf 385069) (lf 53332555702301) (lf 3522857) (lf 385069)) (node (lf 103366442524820) (lf 107598382910851810972958756) (lf 3539303) (lf 103366442524820)))) (node (node (node (lf 4630585349) (lf 12685107355) (lf 66527500755045) (lf 3424633)) (node (lf 117108525670547) (lf 14430101703) (lf 13577312605488510795824) (lf 139652204838996)) (node (lf 29140078370853) (lf 132506252353741) (lf 1720444884832075870) (lf 29140078370853)) (node (lf 12684992653) (lf 139103053652125) (lf 3522871) (lf 12684992653))) (node (node (lf 2617434119) (lf 139100906021021) (lf 132506789388457) (lf 3408255)) (node (lf 118208171532435) (lf 127557309071496) (lf 1007667) (lf 136355548954736)) (node (lf 30239724216359) (lf 14765695172) (lf 3195139) (lf 30239724216359)) (node (lf 3288719377) (lf 123710025195735) (lf 3227975) (lf 3288719377))) (node (node (lf 15944059559941) (lf 34638576148511) (lf 68726792429613) (lf 1884262)) (node (lf 33537319477269) (lf 13758931085) (lf 2040039) (lf 33537319477269)) (node (lf 10920940892388331929636) (lf 8120967253) (lf 3359007) (lf 10920940892388331929636)) (node (lf 3691405331) (lf 1153045214564942032) (lf 3318163) (lf 3691405331))) (node (node (lf 7674638256168252850312) (lf 55531042021381) (lf 69826572574767) (lf 126455112319016)) (node (lf 88521357615255) (lf 16040845519) (lf 8523833403) (lf 88521357615255)) (node (lf 1532079) (lf 68725718491165) (lf 3260715) (lf 1532079)) (node (lf 1396149973036711974) (lf 130307497435301) (lf 3309933) (lf 1396149973036711974)))) (node (node (node (lf 9463472261) (lf 68723570860085) (lf 66527500754985) (lf 3539321)) (node (lf 117110136348821) (lf 14430036103) (lf 141303419314353) (lf 131955757547606)) (node (lf 55528088969221) (lf 132506252353681) (lf 14093884496544365527102) (lf 55528088969221)) (node (lf 7449485359) (lf 53332690001999) (lf 3375425) (lf 7449485359))) (node (node (lf 13355786375) (lf 139100905906333) (lf 16712081641) (lf 1179664)) (node (lf 819742003734659206) (lf 1794255) (lf 13651140117477859147826) (lf 139654889193596)) (node (lf 56628540203047) (lf 1761367) (lf 3326211) (lf 56628540203047)) (node (lf 7583703081) (lf 123710025162911) (lf 3244363) (lf 7583703081))) (node (node (lf 112710479126669) (lf 69823216672799) (lf 139104396091621) (lf 2080894)) (node (lf 88521223397525) (lf 6376005711) (lf 2089175) (lf 88521223397525)) (node (lf 97318121824421) (lf 14967087323) (lf 3309861) (lf 97318121824421)) (node (lf 11363716799950764785700) (lf 1153045214564843680) (lf 3391845) (lf 11363716799950764785700))) (node (node (lf 10134659219) (lf 15369609413) (lf 13503584176538181550126) (lf 125356540198966)) (node (lf 2214846493) (lf 62128917192781) (lf 14020088513050675347548) (lf 2214846493)) (node (lf 4094042157) (lf 139103053766869) (lf 3211569) (lf 4094042157)) (node (lf 11437260579116744491030) (lf 127558718357668) (lf 3244399) (lf 11437260579116744491030))))) (node (node (node (node (lf 155655) (lf 136901614280873) (lf 13208364209916567371846) (lf 3482023)) (node (lf 29139004465171) (lf 125908377182341) (lf 1144046262788341934) (lf 139650191573046)) (node (lf 6509830161) (lf 16174948559) (lf 139104127525053) (lf 6509830161)) (node (lf 7315365933) (lf 123709890928797) (lf 3506485) (lf 7315365933))) (node (node (lf 11074183301) (lf 4094009373) (lf 13282196226605860044900) (lf 3416479)) (node (lf 47832446984211) (lf 14027382981) (lf 9445818464106941382832) (lf 136354743648356)) (node (lf 99517145063557) (lf 6107586579) (lf 141304224751841) (lf 99517145063557)) (node (lf 7449600047) (lf 52232909938719) (lf 3522881) (lf 7449600047))) (node (node (lf 1188959098322862084) (lf 8523341883) (lf 1941613) (lf 1376296)) (node (lf 120407194837147) (lf 6241755205) (lf 8389566565) (lf 120407194837147)) (node (lf 96218610196615) (lf 52232641372183) (lf 3383707) (lf 96218610196615)) (node (lf 132503030849681) (lf 140202699612319) (lf 3359063) (lf 132503030849681))) (node (node (lf 96217938927759) (lf 1441185969645944864) (lf 1135039063399170220) (lf 126454307012636)) (node (lf 34636831121431) (lf 7449731087) (lf 2039929) (lf 34636831121431)) (node (lf 8560118009301034123428) (lf 68725718605909) (lf 3408169) (lf 8560118009301034123428)) (node (lf 103916265447573) (lf 59930162274341) (lf 3408231) (lf 103916265447573)))) (node (node (node (lf 9798992004) (lf 4228358203) (lf 1071984270166769830) (lf 3252619)) (node (lf 46732801122309) (lf 56630687883271) (lf 62129856946225) (lf 131955623329876)) (node (lf 123705863938193) (lf 15101206733) (lf 139104060407996) (lf 123705863938193)) (node (lf 12684992677) (lf 139103053717709) (lf 3424567) (lf 12684992677))) (node (node (lf 4764803079) (lf 68723570810909) (lf 16175145191) (lf 3539325)) (node (lf 47832446984199) (lf 114362498449544) (lf 958515) (lf 136354877866086)) (node (lf 1026915284316102788) (lf 7852433429) (lf 1157564759124345056) (lf 1026915284316102788)) (node (lf 16040468655) (lf 69825364418591) (lf 3293509) (lf 16040468655))) (node (node (lf 11342520453) (lf 4228243487) (lf 68727060930637) (lf 1753174)) (node (lf 1286173) (lf 15906513101) (lf 7852564533) (lf 1286173)) (node (lf 1384489) (lf 6510272597) (lf 3211543) (lf 1384489)) (node (lf 3959857203) (lf 6510321697) (lf 3227993) (lf 3959857203))) (node (node (lf 7674566190327676371080) (lf 175926021586976) (lf 62129856897103) (lf 126454441230366)) (node (lf 86441664369572614550798358) (lf 14966972615) (lf 8389615707) (lf 86441664369572614550798358)) (node (lf 163831125229612) (lf 68725987057693) (lf 3162411) (lf 163831125229612)) (node (lf 101167217803412) (lf 107598678058756990325784612) (lf 3178857) (lf 101167217803412)))) (node (node (node (lf 2483200005) (lf 1548349) (lf 57731273498665) (lf 3449251)) (node (lf 117110136283283) (lf 15503843527) (lf 13577312605488242360368) (lf 123159664394326)) (node (lf 55528357437477) (lf 16175079633) (lf 1720444884832075838) (lf 55528357437477)) (node (lf 15906349229) (lf 9298167940976811278492) (lf 3391803) (lf 15906349229))) (node (node (lf 4764917767) (lf 103915996946589) (lf 16712016101) (lf 3441023)) (node (lf 100615985488007) (lf 181425459019852) (lf 811091) (lf 139654083887216)) (node (lf 56628003282983) (lf 14765695124) (lf 3227907) (lf 56628003282983)) (node (lf 3288703017) (lf 140202833862875) (lf 3342663) (lf 3288703017))) (node (node (lf 24740957921293) (lf 69823216705591) (lf 13429734148748914294828) (lf 1966192)) (node (lf 51129505521685) (lf 15906611405) (lf 2040023) (lf 51129505521685)) (node (lf 10920940888539839889416) (lf 189124053745748) (lf 3178789) (lf 10920940888539839889416)) (node (lf 1482805) (lf 1013431976714698912) (lf 3408225) (lf 1482805))) (node (node (lf 7674638256168252833928) (lf 1459212463857246212) (lf 69826438291535) (lf 131952670539816)) (node (lf 8191210140077751713934) (lf 8781650092566125265038) (lf 8255135803) (lf 8191210140077751713934)) (node (lf 12483674284) (lf 123709890978005) (lf 3309867) (lf 12483674284)) (node (lf 1396149973036711958) (lf 129757943210180) (lf 3342701) (lf 1396149973036711958)))) (node (node (node (lf 10000343173) (lf 68723570860061) (lf 66528037642341) (lf 3187075)) (node (lf 117110136283269) (lf 15503777927) (lf 9445818464107210014928) (lf 136353804124246)) (node (lf 55528894341157) (lf 5839167571) (lf 1153061708313116862) (lf 55528894341157)) (node (lf 4228243495) (lf 69825498701911) (lf 3408193) (lf 4228243495))) (node (node (lf 10134610055) (lf 851282596235411612) (lf 136905372803241) (lf 116557896908816)) (node (lf 32437673631771) (lf 14631420108) (lf 8389599349) (lf 32437673631771)) (node (lf 56628540137479) (lf 6376054855) (lf 3350935) (lf 56628540137479)) (node (lf 62125695639569) (lf 140202833862863) (lf 3293515) (lf 62125695639569))) (node (node (lf 918828892453707908) (lf 96114251522628260181950494) (lf 132507057823949) (lf 86871887822876)) (node (lf 103914654638235) (lf 7449747535) (lf 2089143) (lf 103914654638235)) (node (lf 101716168335497) (lf 122060556427418) (lf 3211559) (lf 101716168335497)) (node (lf 11363716799950764785684) (lf 1153045214430625952) (lf 3424613) (lf 11363716799950764785684))) (node (node (lf 10403094675) (lf 15369674949) (lf 132507192058063) (lf 126456051843126)) (node (lf 2214846481) (lf 53331750395921) (lf 14020088513050675347516) (lf 2214846481)) (node (lf 3288702989) (lf 121510733455517) (lf 3375413) (lf 3288702989)) (node (lf 855785096552431766) (lf 1892455) (lf 3285391) (lf 855785096552431766))))) (node (node (node (node (lf 141838207991812) (lf 101717040857256) (lf 13208364209916567371814) (lf 3539313)) (node (lf 46732801122323) (lf 1026937276964839556) (lf 1144046262788145326) (lf 123159530176596)) (node (lf 88521357631633) (lf 14027448465) (lf 140754468831452) (lf 88521357631633)) (node (lf 11879686309) (lf 139103322218701) (lf 3522869) (lf 11879686309))) (node (node (lf 13221666949) (lf 8389107757) (lf 13282196226605860044840) (lf 3441021)) (node (lf 30238650327047) (lf 15638077639) (lf 9445818463007429755056) (lf 138553766936676)) (node (lf 125906229469349) (lf 1744981) (lf 141304224686305) (lf 125906229469349)) (node (lf 7449468943) (lf 69825364451359) (lf 3547567) (lf 7449468943))) (node (node (lf 9731907719) (lf 4228309039) (lf 68727060930661) (lf 1474612)) (node (lf 120407194820755) (lf 7315497029) (lf 8389566549) (lf 120407194820755)) (node (lf 100616656707719) (lf 12617996332616565440534) (lf 3178761) (lf 100616656707719)) (node (lf 132503030833321) (lf 122609976598687) (lf 3490135) (lf 132503030833321))) (node (node (lf 113810124972175) (lf 175926021685296) (lf 1135037413527748780) (lf 139648446742556)) (node (lf 52229017165847) (lf 14027448519) (lf 206716307144808) (lf 52229017165847)) (node (lf 8560081976655523119240) (lf 68725718605853) (lf 3424553) (lf 8560081976655523119240)) (node (lf 101716973625493) (lf 107598678076773038304280644) (lf 3424615) (lf 101716973625493)))) (node (node (node (lf 1409359877) (lf 4228341787) (lf 1908841) (lf 3375481)) (node (lf 10182981046450943836164) (lf 1468220762757849094) (lf 13577312605488510992464) (lf 136353669906516)) (node (lf 88521290514576) (lf 16174948557) (lf 1153060608667254972) (lf 88521290514576)) (node (lf 11611185293) (lf 121510330736797) (lf 3473719) (lf 11611185293))) (node (node (lf 1543626759) (lf 103916399665309) (lf 15638257833) (lf 3359103)) (node (lf 10256777031044682629126) (lf 127556637982856) (lf 1007715) (lf 138553901154406)) (node (lf 1026919682631049348) (lf 102762974726246480931749908) (lf 3162371) (lf 1026919682631049348)) (node (lf 1450033) (lf 69825364353055) (lf 3342661) (lf 1450033))) (node (node (lf 11342585993) (lf 8523341871) (lf 68727060930605) (lf 1835104)) (node (lf 51129505521691) (lf 14832738501) (lf 7852433461) (lf 51129505521691)) (node (lf 26940786663461) (lf 8120885333) (lf 3162395) (lf 26940786663461)) (node (lf 3557187603) (lf 12986944728738600452128) (lf 3277145) (lf 3557187603))) (node (node (lf 7674638247921714299016) (lf 175925887369248) (lf 62129856897071) (lf 139648580960286)) (node (lf 86441664369572614550798350) (lf 16040714439) (lf 8389615675) (lf 86441664369572614550798350)) (node (lf 1433773) (lf 68725718556749) (lf 3195179) (lf 1433773)) (node (lf 103366241058964) (lf 107598678076773038304034852) (lf 3260777) (lf 103366241058964)))) (node (node (node (lf 4630683653) (lf 4094124061) (lf 66528037642343) (lf 3473785)) (node (lf 99516339626117) (lf 13893165191) (lf 13577312604388730732592) (lf 125358687682646)) (node (lf 29139809902597) (lf 15101206673) (lf 1720444884831944766) (lf 29139809902597)) (node (lf 3288719399) (lf 1826911) (lf 3522875) (lf 3288719399))) (node (node (lf 4765048839) (lf 139100905971885) (lf 136904835899561) (lf 3473791)) (node (lf 118208171532423) (lf 1695949) (lf 811059) (lf 138555109113976)) (node (lf 30239321546759) (lf 14295793812) (lf 3252619) (lf 30239321546759)) (node (lf 7583703085) (lf 123710025195679) (lf 3162443) (lf 7583703085))) (node (node (lf 42333143965709) (lf 69823216705567) (lf 13429788193594314162220) (lf 2031736)) (node (lf 85837127663781805736280084) (lf 1695823) (lf 2039991) (lf 85837127663781805736280084)) (node (lf 10920940892388331929608) (lf 1794139) (lf 3195173) (lf 10920940892388331929608)) (node (lf 29140480991253) (lf 1153045214564941984) (lf 3490145) (lf 29140480991253))) (node (node (lf 1543675923) (lf 1459221259950268420) (lf 69826438291503) (lf 116560447045686)) (node (lf 1318945) (lf 1712209) (lf 2072701) (lf 1318945)) (node (lf 1417261) (lf 139103322218715) (lf 3326251) (lf 1417261)) (node (lf 1396146124410372118) (lf 129757943210148) (lf 3162479) (lf 1396146124410372118)))) (node (node (node (lf 11074084997) (lf 4094074925) (lf 62129454227497) (lf 3219847)) (node (lf 810733704834072708) (lf 127008023109831) (lf 9445818464107210014896) (lf 139652339056726)) (node (lf 55528894275589) (lf 6107603027) (lf 141304359002337) (lf 55528894275589)) (node (lf 3154436111) (lf 69825498701903) (lf 3440961) (lf 3154436111))) (node (node (lf 13356032135) (lf 1564735) (lf 16175145129) (lf 117657408552976)) (node (lf 50029859676187) (lf 5436448837) (lf 8121131109) (lf 50029859676187)) (node (lf 10846928735012546469894) (lf 6376054807) (lf 3416479) (lf 10846928735012546469894)) (node (lf 7583703057) (lf 123710025097375) (lf 3342667) (lf 7583703057))) (node (node (lf 9961593105863934074886) (lf 105015911309471) (lf 139104396091597) (lf 98966515908636)) (node (lf 103914654638229) (lf 6375989319) (lf 1892567) (lf 103914654638229)) (node (lf 101716705222821) (lf 1810525) (lf 3227943) (lf 101716705222821)) (node (lf 11363716796102272647188) (lf 6913040483) (lf 3457381) (lf 11363716796102272647188))) (node (node (lf 10403111059) (lf 14295801989) (lf 132507192058031) (lf 131953610063926)) (node (lf 6509830175) (lf 62128917192721) (lf 14020088513050675216444) (lf 6509830175)) (node (lf 7315267629) (lf 139103053766813) (lf 3391797) (lf 7315267629)) (node (lf 101717107974313) (lf 61029942616103) (lf 3342703) (lf 101717107974313))))) (node (node (node (node (lf 1106053) (lf 136351858475176) (lf 13208337187768711561254) (lf 3391859)) (node (lf 29139004465157) (lf 1630279) (lf 1144045712428351662) (lf 125358553464916)) (node (lf 123705863954589) (lf 132506252353743) (lf 140754468831420) (lf 123705863954589)) (node (lf 11879686285) (lf 123709890863261) (lf 3359031) (lf 11879686285))) (node (node (lf 1105927) (lf 8389107741) (lf 13282196226605860028456) (lf 3473789)) (node (lf 47830836371463) (lf 14027382921) (lf 1007733) (lf 139653278580836)) (node (lf 125906229436549) (lf 6241820693) (lf 141303956250849) (lf 125906229436549)) (node (lf 91277957943850287122137102) (lf 69825364418639) (lf 3178821) (lf 91277957943850287122137102))) (node (node (lf 11342520455) (lf 4228309023) (lf 62129722662989) (lf 1490998)) (node (lf 120409073901723) (lf 7315628109) (lf 8389566517) (lf 120409073901723)) (node (lf 127004935774343) (lf 14967038103) (lf 3244303) (lf 127004935774343)) (node (lf 132503030800529) (lf 1843297) (lf 3178841) (lf 132503030800529))) (node (node (lf 1187857) (lf 175926021685280) (lf 1957999) (lf 92369580261406)) (node (lf 52231030448159) (lf 14966989007) (lf 140754200363192) (lf 52231030448159)) (node (lf 8560118009301034123400) (lf 68725987057741) (lf 3457321) (lf 8560118009301034123400)) (node (lf 103366442524836) (lf 107598678076773038304280612) (lf 3457383) (lf 103366442524836)))) (node (node (node (lf 2483101701) (lf 94905178124558541550665754) (lf 62129454243941) (lf 3408249)) (node (lf 99516339626131) (lf 1468229558850871302) (lf 13577312605488510992432) (lf 138552693194836)) (node (lf 1351717) (lf 14027432081) (lf 2089087) (lf 1351717)) (node (lf 15906218149) (lf 139103053717661) (lf 3506487) (lf 15906218149))) (node (node (lf 4764852231) (lf 139100906021045) (lf 16175145189) (lf 3383707)) (node (lf 100615985488019) (lf 127557309087880) (lf 1007699) (lf 139653412798566)) (node (lf 1368103) (lf 121510330671253) (lf 3187075) (lf 1368103)) (node (lf 3288719401) (lf 105785658228184424664121374) (lf 3211591) (lf 3288719401))) (node (node (lf 756683911430455428) (lf 8523341855) (lf 68726792429645) (lf 1867876)) (node (lf 51129237069845) (lf 15906480325) (lf 2089209) (lf 51129237069845)) (node (lf 57727112241189) (lf 8120967255) (lf 3490077) (lf 57727112241189)) (node (lf 3959873587) (lf 123710025212065) (lf 3211615) (lf 3959873587))) (node (node (lf 7674638256168252850316) (lf 1613893) (lf 69826572574799) (lf 125355600674856)) (node (lf 86441664369572614550765582) (lf 13893165199) (lf 8523833435) (lf 86441664369572614550765582)) (node (lf 1532077) (lf 68725718556701) (lf 3244331) (lf 1532077)) (node (lf 1499191) (lf 130307766132933) (lf 3178861) (lf 1499191)))) (node (node (node (lf 4630814725) (lf 8389107771) (lf 62129454243881) (lf 3506553)) (node (lf 117108525670533) (lf 15503909063) (lf 141303419347153) (lf 126458199326806)) (node (lf 55528894308389) (lf 16174948497) (lf 1720444884026638398) (lf 55528894308389)) (node (lf 4228259887) (lf 69825498701915) (lf 3277119) (lf 4228259887))) (node (node (lf 10134560903) (lf 139100905971869) (lf 15638241449) (lf 3539327)) (node (lf 118209782210711) (lf 1794253) (lf 679987) (lf 139654620758136)) (node (lf 56628540153895) (lf 120960574849172) (lf 3293443) (lf 56628540153895)) (node (lf 3288670225) (lf 123710025162959) (lf 3195211) (lf 3288670225))) (node (node (lf 86321394720901) (lf 69823216672815) (lf 13429788191944442740780) (lf 2064508)) (node (lf 85837127663781805736230924) (lf 5436465223) (lf 2089191) (lf 85837127663781805736230924)) (node (lf 10920940892388331913224) (lf 6376104027) (lf 3227941) (lf 10920940892388331913224)) (node (lf 11363464594523139899412) (lf 9445746397716005126304) (lf 3514795) (lf 11363464594523139899412))) (node (node (lf 1812111379) (lf 14295867589) (lf 13503521126143398363182) (lf 117659958689846)) (node (lf 18144022470673) (lf 62128917192783) (lf 68726792364093) (lf 18144022470673)) (node (lf 3288703013) (lf 123709890977949) (lf 3457327) (lf 3288703013)) (node (lf 1396149973036613654) (lf 1062977070777794724) (lf 3211631) (lf 1396149973036613654)))) (node (node (node (lf 13221568645) (lf 4094074909) (lf 66527500738601) (lf 3375485)) (node (lf 1237015) (lf 118211393151111) (lf 8892402629997261095088) (lf 126459138850916)) (node (lf 10773132750418941878276) (lf 5704933395) (lf 141304358904033) (lf 10773132750418941878276)) (node (lf 7449468967) (lf 69825498701855) (lf 3473729) (lf 7449468967))) (node (node (lf 7305658333200028598407) (lf 4228341815) (lf 16712016041) (lf 1277980)) (node (lf 10404369013426366930962) (lf 6241787981) (lf 8121131093) (lf 10404369013426366930962)) (node (lf 10847144907794660253702) (lf 5839052823) (lf 3514795) (lf 10847144907794660253702)) (node (lf 91882494582086001678942224) (lf 140202833862815) (lf 3211601) (lf 91882494582086001678942224))) (node (node (lf 87420906365063) (lf 105015642808479) (lf 139104127590573) (lf 100066027552796)) (node (lf 1302559) (lf 7449731143) (lf 1892535) (lf 1302559)) (node (lf 101716168319113) (lf 68725987057755) (lf 3309863) (lf 101716168319113)) (node (lf 11363716799950764670996) (lf 1876069) (lf 3539301) (lf 11363716799950764670996))) (node (node (lf 84672462880915) (lf 15369543813) (lf 140203907735759) (lf 136351656640566)) (node (lf 2214830097) (lf 12396644407632502292496) (lf 14020088513050138345532) (lf 2214830097)) (node (lf 4094009381) (lf 123709890928845) (lf 3424565) (lf 4094009381)) (node (lf 136901614297269) (lf 56631493189671) (lf 3375473) (lf 136901614297269))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aee07c824704cd 0x96435ec4e90a29 0x12be25785148d7f 0x170a2ecc6230bb1) (w 0x12d40fa45c38c5e 0x18bc2c346c1880e 0x1b1631186208d87 0x1b2363c4690a25)) (q (w 0x18615d805b00c2 0x1b2606c807b0191 0x1b2e28a84b103e5 0x2a4366c1c903e5) (w 0x1b46317862c8d9f 0x57c0f446d38c3e 0xa441a446d583da 0x9f419a46d7876e))) (q (q (w 0x100a36dc09b0db3 0x18bc30646dd87ba 0x188c2cd46df8c5a 0x1b8e30e85b68dc3) (w 0x1b9628e82350a11 0x15ea2bfc6130afd 0x10fc27346e78d86 0x170631185c08dd3)) (q (w 0x1bae32784330ca9 0x192a376c43707e5 0x1bc632886ef89ba 0x15f22eac5d70ba9) (w 0x9dc19846f38dc2 0x1bde14c83488deb 0x1ba237cc2490a29 0x18bc2cc46fb8406)))) (q (q (q (w 0x1bfe28e85088dfb 0x139a380c6c30b31 0x152c05647038872 0x6840ce81f0815b) (w 0x68613b8336833b 0xf6a2a5c58703e1 0x7240ee45878626 0x77c25581d68e0b)) (q (w 0x133c269869c83af 0x1a7631785fe83bf 0x16ea29fc53f0a9d 0x5ac15985730ba2) (w 0x1c1e04981e88a9f 0x1422384c2990015 0x14ec2ba470b8426 0x12d41f5457582d6))) (q (q (w 0x1c3e11b85088e1b 0x15f2388c38f0665 0x117428647138c46 0x193a1c8c3910a1b) (w 0x18b238ac6530836 0x184c30846fd8dfa 0x139438cc59d0e2f 0x178238ec26b0e37)) (q (w 0x13bc28a45e18c5e 0x1c861c283d08e3f 0x18b22b9c57302d5 0x1a76289862d8d3a) (w 0x1c8e216814702cd 0x121a392c3890e1d 0xb3c24d472785da 0xd6416682ba8e53))))) (q (q (q (q (w 0x1cae1ec83db05d6 0x99a396c36b01ad 0x15fc31247018e02 0x1cc630986248e5f) (w 0x75c399c72f09f9 0x1cde1c681a08e6b 0x13f239cc0f504d9 0x1b0c30f473b86ba)) (q (w 0x19140ff86468e7b 0x1cfe12481f083ff 0x1c06124870103e1 0x99c370c6e10c41) (w 0x1d0e1a586488e83 0x19023a2c27b07f1 0x1b8c2fb40f381e6 0x43c0a845f78566))) (q (q (w 0x18cc309858a8dc7 0x1d1e28a81f10b17 0x15bc3a4c60b0a65 0x63c231474b800a) (w 0x5ca3a6c3f307f2 0x184c2b24235846a 0x8be11782348acb 0xacc00287490b71)) (q (w 0x1d260e481d8846b 0x152a3a7c4ad07cd 0xdf41ad45438a86 0x12d40f8454b8186) (w 0x1d4e0e481f08ea3 0x8c6118823902e5 0x171211cc53b0a71 0x13a427c45398bae)))) (q (q (q (w 0x171612487528a77 0x175e33c84450cf9 0x99a3aac74109f9 0x1d660ed87578de6) (w 0x119425181890935 0x1b8427d41898936 0x884263826d0eb7 0x1d7e22684fa8ebb)) (q (w 0x122c27d47618442 0x14d429980048ec7 0x14d616284f88a67 0x16422b4c5410ad1) (w 0x1d960f885918a82 0x5aa2a0c5410b09 0x15bc0b545858e96 0x1d2e25683e48adf))) (q (q (w 0x5ca2dcc5b90565 0x1402119c233045a 0x180c30047678dc2 0xf0c061835a8c03) (w 0x62e0c581e88787 0x1cfc3b4c4b10a29 0x14bc29680048ed7 0x14be30185668a5b)) (q (w 0x7d22b3c24703ed 0xd74199476d8392 0xa0c1fc476f8102 0x131c11084fa8507) (w 0x1dce25884fc8ee3 0x15f4310877583b6 0x186c2a6453d8a7a 0x244060807e8a9b)))))) (q (q (q (q (q (w 0x18a42c187748afb 0x1d5c0ec4583898e 0x18a612785148c43 0x123a3abc44509f1) (w 0x1be23bac5110c5a 0x1de61cd877789d2 0xf4a373c6e703b5 0x9bc19b477b8772)) (q (w 0x1dfe2b481508efb 0x18a200ec01d0561 0x12d41f346298756 0x123a3c1c1dd0f03) (w 0x11a4288469d8d3a 0x2ec05e854e8f0b 0x2f631684928177 0x176a3c3c6130c65))) (q (q (w 0x1e2e27d87898e62 0x1e360b7812b03cd 0x1e3e23984750a9d 0xd1235fc3ab0d7d) (w 0x12c40fc4791896e 0x180c319858d0a32 0x7e62f285e70c26 0xf6a28cc4ad0805)) (q (w 0x10123c9c3850616 0x184c2ed41f983f2 0x1e1e3c385e48bb7 0xf622f3c6030bcd) (w 0x13ea3cac307076e 0x180c2ee4797888a 0x1e661ae83368bbb 0x141a308c7310c21)))) (q (q (q (w 0x18c4289473188b2 0x10bc18984a28f37 0x8e611c80048f3b 0x35406b80530175) (w 0xec41a4405381ee 0x108420f86a08177 0x1e8602f80708f3f 0x145a3d1c2f507b1)) (q (w 0xf7420247a58dfa 0x62e0c581ea8f4f 0x1ea6097823d03f5 0x168a3d5c469091d) (w 0x13a427e45a38b4a 0x18e40dd86528f5b 0xcd413d812a8377 0x10ac15747af83d6))) (q (q (w 0x184c2f247b18626 0x184e1c083328bcb 0x18a23d9c29b0f61 0x89c32f462989d2) (w 0xeac35e465f8d02 0x1ede29387028f6b 0x1c8a382c4c10e09 0x2a42b34723808e)) (q (w 0x14de29b80048acf 0x5aa002c5310009 0x15b40b545318ad6 0x5ae2b8816a8ad7) (w 0x83a0d3c577034d 0x1654107456d8b26 0x15c62da82b2841f 0xaca2bbc5b70565))))) (q (q (q (q (w 0x16f415945938b76 0x165630384b88567 0x154225cc6090971 0x188c2b645518c5e) (w 0x165631185948adb 0x83a0d3c603034d 0x186c2fa420f8b4a 0x14c630d85308b4b)) (q (w 0x15522b8c61b0ae1 0x187400245558c3a 0x15ae30e856a800b 0x155a2bbc61d0aed) (w 0x182c2ae45578c16 0x16a630585a88abb 0x172a2d8c60b0b61 0x17ec2f645b58c16))) (q (q (w 0x5ae2fd816a8b6f 0x14da2d5c5d10b55 0x17442c945378ba2 0x18600380608b27) (w 0x9b22ddc1170f05 0x45c1f645bd8e36 0x45c38681d88b97 0x17b6127871c8ba3)) (q (w 0x17d60e681cb0b09 0x4560eb81db022a 0xc4c217827b0561 0x1c4c2ec85d08bf7) (w 0x14f42cd45d18996 0x133410f836f04da 0x1e040ec46038112 0x18ac31285410bb6)))) (q (q (q (w 0x45c20e844509f6 0x2a40f94607898e 0x130c3cb4609848e 0x18dc2c881f28c17) (w 0x2a40e482590d7e 0x11840c985088c37 0x188e38c82668c3b 0x13922dec21f0b79)) (q (w 0x18be12786238c46 0x1afe189843d055d 0x1a1e25f84bd0d0d 0xfac0be82c50a9d) (w 0xe8c2c9470d87ce 0x1c6c35d43a38752 0x48e09181ea8e33 0x1c6e33c841b0cf9))) (q (q (w 0x1c76208841b0d51 0x197611082270cb9 0x1a9230ec61d0a09 0xf423c0c4bb097a) (w 0xeee1dd8783860e 0x141419882cf0c39 0x1b3a3dcc3810f2f 0x1b9e12381c90dce)) (q (w 0x12b42c085dd07cd 0x132c20e860703b2 0x181c2588445022e 0x181e23385128b03) (w 0x79a3ddc4f10df1 0x9ca3c6c78d0046 0x12b427c47bd8b4e 0x130c2ec86c507ce))))))) (q (q (q (q (q (q (w 0xc7c18e82348f7f 0x1e363c681e88f83 0xf7423481370809 0x1c7e1cb871e8f87) (w 0x1f1617b82f90565 0x9b23e3c1370f4d 0xf042a547c98372 0x304058807e8a97)) (q (w 0x17c422b407f811e 0x7440f940c18b26 0x108420e86a288af 0xb46168805a8f97) (w 0xaaa3e6c137080d 0x26419947cf852a 0x1bd23e9c38f0fa3 0xf0415d47d58716))) (q (q (w 0xf7423484028783 0x1f6625881f08faf 0x1ca3edc13503e9 0x1e8202bc0570092) (w 0x95428a4073808a 0x1bde05a86f68f43 0xf92365c6d10d95 0x13b427e47dd888a)) (q (w 0x144a10dc21b0fbf 0x11523f0c1970332 0x1f823f1c5710bde 0x1f960cb81950fb2) (w 0x101a22ac17d08a9 0xcc20347e7896a 0x6640ca87a68067 0x1fa62ee8614832b)))) (q (q (q (w 0x9ca019c0310065 0xf741f247eb857a 0xb0c16383ec8fdb 0x90c27885148fdf) (w 0x1fce22185048fe3 0x13ea3fac24304cd 0x26c005474b8e96 0xa1c1ca83488fef)) (q (w 0x1fee27885128ff3 0xbca3fec5e70c29 0x194184847b053a 0x17c42294065878a) (w 0x17f423b429d8b26 0x17c610b87f48613 0x7da12dc59704b5 0x62c3d745978b22))) (q (q (w 0x99a3d7c6db0126 0x1fc42a747f58b46 0x20062ce82668fff 0x145a401c7a504d5) (w 0x1b0c36548058f0e 0x201e36885148d97 0x13e4404c78907c9 0x202e261844f057a)) (q (w 0x104c3e382df080d 0xd22406c13707ba 0xaba407c09f050e 0x1d043d64811852e) (w 0x17a2409c2490e83 0x89c3aa48158b22 0x1d6c133475586d6 0xe741cb85928eb7))))) (q (q (q (q (w 0xfa625483e8902f 0x1daa254c5430ac1 0xa4415d45438da2 0x166436181f28ed7) (w 0x11343b3826c9033 0x24c3fb4767844a 0x1b2e12486ca8fef 0x206e0228317055d)) (q (w 0x7e157801f0551 0xcd240ec2850551 0x1594371481f8126 0x1e9c0a6848e8dc7) (w 0x14420a6c60107ce 0x11fc0c4482189d2 0x11741c5850488ff 0x26411981e89047))) (q (q (w 0xa3601a828c8467 0x7c6122813903e1 0x16a412c13b03e9 0x6603780710032) (w 0xf62037c2fb0799 0x20a61de88278602 0x1dd2415c5950c61 0xa823bac46909d2)) (q (w 0x13a434e482d85d6 0x1494282469d888a 0x20c61c08336905f 0x1402419c4590a09) (w 0x132c11084451012 0x19bc20d86729013 0x20de2348516906b 0x7ea41cc24f073e)))) (q (q (q (w 0x130c3ee483b825e 0x18b424647dd87ba 0x20f613d83308c5b 0x144a41fc3130949) (w 0x103c1f348418f0e 0xc4c1ec484387ba 0x211e13e8330908b 0x144a2c0c2210b01)) (q (w 0xc4c1e847638ec6 0x25c13e83369093 0x13943f483e4812f 0x42c18a83d29097) (w 0x149418c83d6909b 0xedc18083d287af 0x214611387ac909f 0x76a429c27b0669))) (q (q (w 0x7c40e48558112 0x20fc189845d103b 0x1dfe3bf85de90af 0x216629183890a11) (w 0x99a392c5230e49 0x6dc13548199032 0x2176124851290b7 0xfe23d1c0f50f45)) (q (w 0xf6242fc12704fe 0xb3c23048618212 0x2d414f834890c7 0xa7e22c83f4816b) (w 0x7ca432c10707a9 0x21a60e488678492 0x1cfa435c1e107e9 0x20f2436c5e90b22)))))) (q (q (q (q (q (w 0x131c0ed486f8702 0x20419a48718392 0x204429487383b6 0x21de1dc86f690eb) (w 0xf4a43cc1c903b5 0x1834272487b8616 0x21fe1de83d290fb 0x992440c3b106b5)) (q (w 0x8943af48838492 0xe1c08383d28ebf 0x21861df8860910b 0x124a231c19308c5) (w 0x88428048878372 0x222e09781629113 0x10bc446c27b0551 0xaba447c2910606))) (q (q (w 0x40413348918526 0x225618982b09127 0x225e1c0851d0a09 0xf4a3f4c7e909c9) (w 0x7f40f44899872a 0x12602482aa83d3 0xaa400f82cf0509 0xad4183847e9137)) (q (w 0x6ac242447f8a3e 0xbb401c82a0890b 0xa1244ec2a90562 0xaca44fc025065e) (w 0x153a159c2c706ae 0x4f2450c25304ae 0x228e2018407033e 0x216042808b0471)))) (q (q (q (w 0xaea045c3751101 0x76a440c3010616 0xdfc37a45f58bea 0x2ac3ed81208deb) (w 0x15cc2b785370aae 0xb5e16b828e8fb7 0x188a091c09b0245 0x81a452c22701f2)) (q (w 0x201420248a78296 0x13a41cd8510900b 0x22ae21084e49153 0x1df2456c2cb07e5) (w 0xe3c284477d8102 0xb9e17383da915f 0x121a458c24f04cd 0xba624e84a505d2))) (q (q (w 0x127622e83110949 0x227a459c7870f09 0x147c1dd489f859a 0x1f0e20b87c28777) (w 0x172a3ebc40f0fad 0x14743dc45cb8996 0x1d5608087548f73 0x16f2405c2bf1015)) (q (w 0x132c2dd45bd8982 0x1d2e261874a8b77 0x215a3b3c1b50ecd 0x104c3e348578a4a) (w 0x106420f869e8f8f 0x45c26583ea916b 0xe3c38748b787ba 0x1d401985849173))))) (q (q (q (q (w 0x7740ec81970416 0x15043a981f502a2 0x4dc0e485910ad2 0x5440bc81d88417) (w 0x7242b485410416 0x12a40a8420b826e 0x4dc20981950346 0x1d429b41958f8e)) (q (w 0xfac0fa80150066 0x1c4c2ec86c303ba 0x72426585630ac2 0x4dc209811707ba) (w 0x82c00681dc8953 0x12e2105c1c90a82 0x14dc13984eb063e 0x44162848b08aa))) (q (q (w 0x177c1f583e70e1a 0x54c0a8802b0416 0x14c42d585ef0952 0x101c40684cb0ae6) (w 0x6541ee81370826 0x6563e381170392 0xc7e27983230971 0x13b413987c10971)) (q (w 0xb142dc87e30b52 0x14b418e87bc8647 0xc8c279831f0972 0xb14245817d032a) (w 0x82c2ef83eb07ce 0x5443e3880d0996 0x104c20381530056 0x1c3a015c3dd026e)))) (q (q (q (w 0xc541ed419586fa 0xc7e3a88404863b 0xeba191c199032e 0x7d21d7c5770b9e) (w 0x182a0fac0a303a2 0xb9c1ea44558e9e 0x12a62ec85ba85cf 0x12e601b80390691)) (q (w 0x145a279c6df09c9 0x11242a740bd817a 0x15861f583e7058a 0x158e12c80a903ed) (w 0x1442024c27d0091 0x153a277c4ef0742 0x14122bbc3a1074e 0x1d622c2c61d08be))) (q (q (w 0x1454253876901fa 0x4fa2d4c24f073e 0x67c1fe85370abe 0x1b2c2e28075014a) (w 0x19ea1fec6c3073e 0x192a2ddc6790822 0x17be32385cf89c2 0x1954272834f07fa)) (q (w 0xe7c28a84a70a2e 0x1c5c2cc80130296 0x93c2d482670b3a 0x15fc0ec43fd81fa) (w 0x1da428a84a707fa 0x3f4400824f073e 0x1d4c2f743fd849e 0x1954272834f029e)))))))) (q (q (q (q (q (q (q (w 0xe7c28a84a70c86 0x1c5c2cc86c3049e 0x166c38981d90b3a 0x1da407e83fd04ce) (w 0x93c1cf8515094e 0xff6269864a829f 0xd4c21385b70b99 0xd4c2da85b88aff)) (q (w 0x1dc07545ef85f2 0x15342a4407780ea 0xff205fc08d017e 0x12bc296802f068a) (w 0x3f407780770026 0xd4a2a6c39f049e 0xbec02e46df89c6 0xbc29985470b72))) (q (q (w 0x15342e386df068a 0xb8c05f80cf079a 0x12bc07580ef034a 0x3f403b85c30026) (w 0x13c428b871f0aa2 0xbe127839f0a2a 0x46c08884271145 0x1762fc856f08ee)) (q (w 0x3ae090842302a9 0xf92077c5eb0aa6 0x3bc0d2c117084a 0x5a423a8199033e) (w 0xb0417d804300ba 0xb6c3f587c50b72 0x1762f585a70a8a 0x33c2dc82e301d9)))) (q (q (q (w 0x157c02e83cd06d2 0x29c29985370472 0x145c3b48609067e 0x13c425684a70e3e) (w 0x1dc2a4808d0a2a 0x4c127839f01fa 0x17627185c706a6 0x11d40cc81a501d5)) (q (w 0x15fc01940eb82d2 0x15bc23b811b0222 0x16d42aa85b701d6 0xaf41a985c90b9a) (w 0xb6c2f785710582 0x3b405f80cf079a 0x29c0188029005a 0xbc02e85a50a5a))) (q (q (w 0x4c27184ad094e 0x1b0c07e80770bc2 0x13c428b871f0aa2 0xb6127839f0a2a) (w 0xb4017c34b07f9 0x16842ec85650baa 0x99c2cc859b0b3a 0x53c2d4824f01fa)) (q (w 0x129c3b480fd0c42 0xb6127839f0a2a 0x93c01687f50c6d 0x103c402402d81fa) (w 0x151202ec3dd08d2 0x14dc2ac40778a5a 0x157409e40a78242 0xe6c28b40bf8ade))))) (q (q (q (q (w 0x1174186849a819f 0x3b63fe87c681d7 0x29a077c11703b9 0x29e0ec81db0026) (w 0x4f60b681710475 0x21520a7c19908ed 0xaaa0b4c4cd043e 0x5c613e83370036)) (q (w 0x1d4a091c1fd0245 0x13a436341a5826e 0x8e6234869c83bb 0x144c35e83a50f1d) (w 0xb06226854e857b 0x552171c43309cd 0x1dfc1f342fb826e 0x108e190859486a7))) (q (q (w 0x1392212c0f90bd9 0x1ec00544278e2e 0x16442a14025804a 0x7da226c6190c1a) (w 0x60c1f343438686 0xe0c3e8417f82fe 0x11de37982648307 0xaca11cc40f0471)) (q (w 0x1eb409d8473010a 0x144c37c81db09f6 0x1b4438986c50ea6 0x9942cc859b0d86) (w 0x13a426682490392 0x1f9c39f40858442 0x178430c8591026e 0x1405642b38c1a)))) (q (q (q (w 0x1dc02140ad83a2 0x12be25e84e480ef 0x139425584a70e8d 0xd0a255c395089a) (w 0x1864159844d0b22 0x17f21a1c1370492 0x13a427d45438aea 0x7cc03a80a68a8f)) (q (w 0x4ec0e481a503b6 0x8842e2875f0c16 0x15042c884e9098e 0x77431886c50c6e) (w 0xd7c3c740758492 0x17842ed814c814f 0xf7430f86250c4e 0x123c13086c68277))) (q (q (w 0x1b142ff86350c16 0x11142f185e10bce 0x153a0a6c4e908d2 0x7622a6c449088e) (w 0x14422a8c1170996 0x15f22aac39d08e6 0x9c41f540af815e 0x90c3fd45598232)) (q (w 0x15bc09a85328abf 0x15f60dc84948acb 0x1e122bfc1b904c9 0x13cc35e459589d2) (w 0x6d413245a18976 0x15ac2ad45a5844a 0x13e415f848c8ab7 0x180430786c50896)))))) (q (q (q (q (q (w 0x156c09f42bf8c2a 0x15ca246c471027f 0x1b1a2adc24d0486 0x123428b45198a32) (w 0x169e2568404891b 0x14ca2d4c4690f0a 0x68c20245b58156 0x82c0a9419b8336)) (q (w 0x15ca0a9c11707ba 0x124a0d1c5930226 0x992105c2e105b2 0x114427d40d181a2) (w 0x16de27684fa85b3 0x171e10e811b03ad 0xaa216cc22505b1 0x12922e4c42b0626))) (q (q (w 0xaea2e6c459085e 0x85c2db45eb8766 0xa24099854e8b6f 0x3400981568bdf) (w 0x17e627887a0801b 0x16e201fc05f007d 0x15ba2fec36d06c6 0x102234ec2410496)) (q (w 0x28c22b4409826e 0x117e22f812888af 0x15ca059c0b303f5 0x9441d741fb848a) (w 0x123a128c8a10a9e 0xf741f343af8c02 0x13f425881d88d8f 0xfae1ee83ea8dbf)))) (q (q (q (w 0x1bce31f80890c89 0x5ca386c43d107d 0x98a12ec25f04ba 0x6ac117470f835a) (w 0xc340758507094a 0x254005474788ba 0x128a3a7c63f011e 0x2ca3a8c313087a)) (q (w 0x11c428940b3828a 0x144c2458264828b 0x88427d87610ab6 0x53c132448b89d2) (w 0x1f84132414f8a26 0x1d861da82ba8ea7 0xfd23bfc34d0ca9 0xd123d0c4590862))) (q (q (w 0x149c27347c1850e 0x168c30247c58876 0x1f8e29084e68c0b 0x222a0bbc177091d) (w 0x1fea3f3c1ad021e 0x1fae27881cf1056 0x1b440f984b10a25 0x9e423147f58b22)) (q (w 0x1ff61fc846387ea 0x49421f87b703ce 0xb0622582c09003 0x2f2406c5230dd1) (w 0xb6c247482b85ea 0xe2443242db892a 0x116c13c83f690ab 0x222e267865890cb))))) (q (q (q (q (w 0xa823a9c24d0ea5 0xb9615682b105ca 0x1de2450c8410f4d 0x18fa3bcc7ad0da6) (w 0xa2411a48a386de 0xbf424942358516 0x40c0de826a8927 0x7ee11f81fa8207)) (q (w 0xa1245dc24f106d 0x57c0b087a1093a 0xc4c35f801f0552 0x22f626886508f43) (w 0x20a245fc2310a11 0x11ec20548c181ea 0xfcc22f83f89187 0x1e7e3cf883488bf))) (q (q (w 0xaa41ac41f0c9d 0x176429785e70ab2 0xf7426485890b1a 0x14a015c1c9022e) (w 0x1732029c0d700aa 0x105434f40d78626 0xa4c461452f8d42 0xae01581a48b9b)) (q (w 0x191c32882490826 0x1b1e20986c6834b 0x99c37ec6fd0ed1 0x20ea461c2490e02) (w 0x142a12ec15104ba 0x90c3c7437d86fa 0x1be228ac5150a22 0xef41e8483b8da2)))) (q (q (q (w 0x812463c301118b 0x1872464c2e309aa 0x762165c5050596 0x1bf43ac48cb8222) (w 0x1c4c3b481da8dfb 0x9942cc859b0da2 0x92423b81da919b 0x8416844778392)) (q (w 0xb4621788648043 0x22da215c42b0b99 0x149424e45cd8826 0x14ee25d853a893b) (w 0x35a422c5271089 0x130443c40d78a4a 0x21e625d88aa90cb 0xbea455c4150f55))) (q (q (w 0x103c0a642fb8832 0x15662648558829b 0x1d5a444c4c71111 0x203440047578986) (w 0x35e06b88569003 0x1faa191c1390645 0x105c09d47eb84a6 0x1e8629287a08277)) (q (w 0x14240c9870308c1 0xcc416784e707de 0xfbe29183810a0a 0x1e82230c2031001) (w 0x131c24547a1887a 0x116443587308917 0x167c22183ae8e63 0xdd41e843af87ea))))))) (q (q (q (q (q (q (w 0x12d43b24801876a 0x11a441b88050c6e 0x7841d782648ecb 0x80432341e18426) (w 0x20161d588ba875f 0x1d8242bc34b0c99 0x41c42a82e70f26 0x13540d242e78712)) (q (w 0x696322864309a2 0x20123b0c89d0935 0x165a367c6cf0b16 0x165e3b285e9067a) (w 0x193a0d2c1a51115 0x148c0d288059192 0x9bc44a41a590ae 0x6b40aa832d0082))) (q (q (w 0x178c25185690b82 0xaec20382ed0bd2 0x226c1ae8375050e 0xf7c19285070a12) (w 0xc4c20983dd0992 0x7dc19f8406865b 0x126a203c5890bc6 0xaec46384810a06)) (q (w 0x128a264c3131002 0x1b0c23385990e1e 0xeac2b380f903f2 0x8bc26486410152) (w 0xc4c3a3832d0426 0x104c1ee81370636 0x165c3e1432d8492 0x165e1248413026e)))) (q (q (q (w 0x10e4392832d0c7d 0x194444585970ca6 0x148c26a864709a2 0x1022196c34b0c9a) (w 0xcf419d81f7102a 0x194c20b84690eca 0x1bac12482e30e62 0x4dc196888b0c9e)) (q (w 0x194429184d50c8e 0x190c1a5864d09a2 0x3d413141a5834a 0x166c3a88845035a) (w 0xaec38982ed05d6 0xdd41c2821f02d2 0x148c42c85090c7e 0x5a640683af0392))) (q (q (w 0x126c15d8503118d 0x200409e872701d6 0x84c373864105ce 0xc9418987a102d2) (w 0x92429184d1099a 0xebc21f84cf0cb2 0x230432040eb901a 0x87c15d86e70eb2)) (q (w 0x142431f8375070a 0x5a60e4852310b2 0x1b44434833d0a2d 0x84c0ed857b0d86) (w 0x3ac329846902d2 0x19440e486590492 0x203426883af099e 0xd2c322864d099a))))) (q (q (q (q (w 0x92436740eb834a 0x98e406864c82d3 0xd2c0d280eb0406 0x69620b815081d7) (w 0x99a196c54308f1 0x3ac32a44098dfa 0x11e6080863e81d7 0xd4a068c0d104d5)) (q (w 0x7b4283810f0886 0xd4c264822e86a7 0x20a40848639036e 0x1d1c18988010576) (w 0x7b21a9c5230872 0x3440f0859d0dc6 0x194c0dc841708d2 0xb8c32881370e62))) (q (q (w 0x148c04086eb09a2 0xaa068c24907be 0x104c26a864704b2 0x134417386510c82) (w 0x190c32786450de6 0x215c07585230cb2 0x119c0fc402b899e 0x110c1d580a90936)) (q (w 0x10e41a983e50c82 0x101c32985d90626 0xca419582490b2e 0x191c09b83dd0102) (w 0x1944209852309aa 0x190c327888b09a2 0xae07588570056 0xac1ef85231009)))) (q (q (q (w 0x34431f41e190ae 0x1354321888b0c8e 0x3ac01581e10e4a 0x1e82015c65510ae) (w 0x163c32985390f82 0xeac054860902d2 0x72426786410cb2 0x148c1d782e7117a)) (q (w 0xd2c42b864504c6 0x3ac18d83250de6 0xd2c13140d18056 0x195401580d10406) (w 0x19bc20886708057 0x106432840d1916a 0x20d432140eb8c86 0x105420c867283c3))) (q (q (w 0x98e180887e83f3 0x1aba18dc34d0055 0x1942194c6a70822 0x1422195c64f0822) (w 0x1c74297422f845e 0x101e04f886886a7 0x171c0eb811d0be9 0x1c4c25444c98996)) (q (w 0x117c01188308953 0x117e214827b0e8a 0x128a266c0910e21 0x22bc31f450388fa) (w 0x14be21487448a0f 0x1924272845f03c1 0x78632284c10636 0x142229cc4df0c8d)))))) (q (q (q (q (q (w 0x5ac12d45438702 0x96e10f863e82d7 0x19322bdc1cb03b5 0x135432a458f869e) (w 0x3be26580ee8b2f 0x3d407f831d0c71 0xb9c31f821f0812 0x18244348641067a)) (q (w 0x19341c084c10392 0x92418d8649069e 0x1c4c385886485cf 0x19341c082e70b12) (w 0xb9e18d8649069e 0x87610e81b508ed 0x1c5218ec7f10919 0x1c14272810f0a5e))) (q (q (w 0x18cc2a087170813 0xc72246c4c10c6e 0x21a42e280ab067a 0x1834204431d8492) (w 0xc742c486c30e26 0x1494329821d091a 0x19241fd814b05ce 0x193426b86590636)) (q (w 0x3ba10ec4c1069e 0x78432786190a82 0x193410e864308be 0x72418d8649069e) (w 0x3be32285390caa 0x786109821f0a0d 0x22fa077c4d101dd 0x42c1eb421d871e)))) (q (q (q (w 0xa0614082ba85cf 0xc7629685490119 0x19541a786130c99 0xc6c32480ef0102) (w 0xda42a740ef89a2 0xda62678654867b 0xf6c22182f50af9 0x17c03543d78a0a)) (q (w 0x17443be81d68813 0xc262ba830888bf 0x1902246c3790661 0x9bc2e545078152) (w 0x16261d988488a5b 0xaea2cec3810775 0x1964411859d0b12 0x136c32345898702))) (q (q (w 0x208c2f5459d8cb2 0x17061c088490cb2 0x71c28482310219 0x231c17887510382) (w 0x171e1c085871092 0x2722e5c30107a1 0xc2c1e845d180f2 0x178e18388c48617)) (q (w 0x54e2b4813702a5 0x62162c2c504e5 0x9aa00cc16d0386 0x22aa0e1c24d035e) (w 0x17ae30a86010fe6 0x11ae23582890db9 0x13ba00cc0630031 0x4c18e406388d2))))) (q (q (q (q (w 0x28e05185b48beb 0x100a2dac3051121 0x19421a0c4b30682 0x105432944b381de) (w 0x704281466f8ca2 0xd0c2724503845e 0x149446185888ce3 0x191c3218651026e)) (q (w 0x161c07a85090426 0x14941c08849072a 0x10bc3b046738b1e 0x22c2367c45904f6) (w 0x200415d46e38e16 0x178e32085e30dcf 0x139430c85a30dc6 0xe042ce864f097a))) (q (q (w 0x3443ea86e38a4a 0xc4c2c380f50d9e 0x7bc2c783810a4a 0x1ce2068c3390ce6) (w 0x6e437f83d70426 0x146c1df864083df 0x9b4233823d01f2 0x110c109848f04ca)) (q (w 0x18fc32c88970dfe 0x18642d188b90702 0xf5e0dc86150c02 0x196228dc55f0bdd) (w 0x168c30081ef0bd6 0x12f427286190c2a 0x193c1c086530372 0x344321858f03f2)))) (q (q (q (w 0x1124223851a83df 0x22ac3eb87a709de 0x1b44300865908d2 0x139430686150bc2) (w 0x147406881f9097a 0x193c32181b90b1e 0x34606881ef0ca6 0x7be15880390551)) (q (w 0x3440fcc86f0b1d 0x28c41240d18ca2 0x8fc0fd856f0a6e 0x14942e385c08147) (w 0xc4c46386e6847f 0xc2c30e44478faa 0x1964320851d077e 0x146e1c08249048e))) (q (q (w 0xeae1d580a90d95 0xcee3eb833b106d 0x1f5418983ab0bc5 0x17061c08525047e) (w 0x146c19d87b90cb1 0x178436885c10ca6 0x193c25e84e50c1a 0x111a28dc58f01a2)) (q (w 0x432223c5250702 0x1d440e081c7043a 0xe542c3851708ce 0x93c29283811092) (w 0x12f4223864109e6 0x163c068823f0c9e 0x167628d859c847f 0x2fc2a681b51155))))))))) (q (q (q (q (q (q (q (q (w 0x11ac3d384ef0516 0x178436886010fae 0x90c234860d0c2a 0x194c0a584e5049a) (w 0x1b4419d40bf897a 0x2fc43e81b58bc2 0x16743278653097a 0xcac068851b047e)) (q (w 0xc0c18682ba817f 0x19440fc80be81a3 0x162211fc0ef017f 0xf5a19dc58f0a4a) (w 0x190c32986590a3a 0xaac0c3802087af 0x1832035c07100d6 0x190419d84e50756))) (q (q (w 0x193c22386e3097a 0x161c07a87d50626 0x1c62c785250702 0xc5402f804500d5) (w 0x18fc07a80ff0c72 0x9ac124853880bf 0xa6c212864100be 0x26c04c800b0c7e)) (q (w 0xf5c2d186130126 0x12f40dc84e50c32 0x1c4321864f0ca6 0x17e2c7823f017e) (w 0x10b429283130a05 0x1c8c0f2816480d7 0x102c18087b9090a 0xa6c0a38047055e)))) (q (q (q (w 0x24c04d800b00d6 0x1ae21683810c26 0x163c05f823f00be 0x102c14d87f680bf) (w 0x11f430984a30352 0x1e7c2928313045e 0x8fc035840d0702 0x7e405f858f00be)) (q (w 0x87c080862080bf 0x1c630884e480d7 0x159204dc6d30ee1 0x110c3b840bf8262) (w 0x17f41b2831c828f 0xf4a0c3c5330b72 0x123a0d4c3b506e6 0x22820fcc445083a))) (q (q (w 0x322117c2570272 0x3c403e821101b6 0x2a11fc50900fb 0x21dc15282cb10be) (w 0x20f4165429b8626 0x8ea18ec3750626 0xd2428485850536 0x22c11f80c5018e)) (q (w 0xc4c1ea8107056e 0x1a3211fc37507a2 0x8fc34d429b863a 0xdd41e8829b0636) (w 0xa6e3028490847f 0x11a40de824904d6 0x1a6431e86970cee 0xc4c26984d503be))))) (q (q (q (q (w 0x141422182f509a2 0xa6c13441df86ea 0x1a4412481bd08d2 0x19d431d86890d16) (w 0xc4c26784d5063a 0x110c0ef802b09a2 0x8fc28485050426 0x4241e882f501ea)) (q (w 0x1922015c37507aa 0x8fe18d81df80be 0xfe4093c1270015 0x21dc1a482a3054a) (w 0x8fc18982cb0c96 0x3c406283d10056 0xf5408380c70476 0xdd428485050326))) (q (q (w 0x314045864a818b 0xf52015c02b047e 0x22e1e88315021a 0xd6c06d83150219) (w 0x14241e8802b07aa 0xedc2e5402b86ea 0x31e1db8826818b 0x140206dc3b10055)) (q (w 0xf0a078c4ff094e 0x8a4465419386f6 0x8fe25e84268477 0x189425e87e90e95) (w 0xc6c33a423f847e 0x201c2cc42698cee 0xa8e27582c08537 0xa961b5821b09fa)))) (q (q (q (w 0x992151c4ed0545 0x51c1fb42b78442 0x75c0ed810f0962 0x17c34241478442) (w 0x16c42b7431d8636 0xeae27985128677 0x3c21e1c4bb09d2 0x9bc1f1833706ba)) (q (w 0xf5e1c3887a87ab 0x1fea1f1c2dd0a9d 0xa3420143f784a6 0x111411f428d880a) (w 0x9243b18882847f 0xf0a205c4bb09d2 0x1e62213c41508d2 0x10cc3a644478102))) (q (q (w 0x1216456874c88fb 0x11bc41044918552 0x114204420b8416 0x3c437087c88813) (w 0x13be36286de89db 0x1c4c36287730aa1 0x13be38984ee89e7 0x5b40c2818f05d1)) (q (w 0xba609b876c830b 0x18820d2c1b90349 0xada27fc4c70442 0x12c430542b78372) (w 0x17742a0862703b2 0x131c22288430bbe 0x14061bf874c83b3 0x140e1c6837b0575)))))) (q (q (q (q (q (w 0x82282c3730665 0x3fc1364021831a 0x1b140a3418d844e 0x51e30c860f0a82) (w 0xf4a28dc37b0665 0x24c19945518706 0x1ddc17085128acb 0x20c01886d1030e)) (q (w 0x20641b885990026 0x204c13384ff0eb2 0x92427481c90e02 0x216a009c227098e) (w 0x1974276418781f6 0xad415c839289db 0x1626219888c8b0b 0x11f22b1c58b0ac5))) (q (q (w 0x1f1a23ec6f504f6 0x93c3a0458f9082 0x16c60a687d68b3b 0x163a02ec24900b9) (w 0x17a42c881370fb2 0x4dc3b2458f8f8e 0x1c0a2dcc4170492 0x148c2a145c18a42)) (q (w 0x171e003809c8a87 0xc7e2c885e5063d 0x18ca05fc1cf017d 0xc7e2898637063e) (w 0x146229dc0710a75 0x146623485e10da2 0x177625d80710f59 0x2182019c0331049)))) (q (q (q (w 0x64402d45df862a 0x646124862280b7 0x171a2f1c19f0ae5 0x941ad45c78012) (w 0x1ea42d440258662 0x12ec2a345a9906e 0x1764362874a8a8f 0x1d7c258823a8bd3)) (q (w 0xc3c204423b898e 0x460088272861f 0x90612582410a61 0x49e09382830015) (w 0x9ce324831b0c95 0x632140c28107e5 0xc341584283836e 0x17da2f5c2770813))) (q (q (w 0x177427d814f058e 0x13f41ab84e90976 0x1b1430c85a309d2 0x139430686d10c1e) (w 0xf0c2d082e10976 0x9940be84fa829f 0xdfc15d417d844a 0x1b843d6435786e6)) (q (w 0x13ee124822704ca 0xb9a185c37f0615 0x131c27742e78712 0x17be445865489df) (w 0x54a279c4c309e5 0x3dc02941538826 0x1ab420886a480a7 0x17de394818881ef))))) (q (q (q (q (w 0x1d22183c30705e5 0x12ec11485470302 0x183c36286190a82 0x181627487568bfb) (w 0xc7a02cc059061d 0x181c24f430f8492 0x166420684430da2 0x13a413386230eb6)) (q (w 0x24419946078976 0x187607f885a8c23 0xbc4232816d090d 0x16240b081890e1a) (w 0x1bd418984d10d7e 0x6b40b145898876 0x15342b0848f021e 0x1586234858e82c7))) (q (q (w 0x163e15482cd1039 0x25a310c4170f55 0x1784360463b8706 0x18f630c860d0b22) (w 0xd6a1ebc3d70ed5 0x20f2061c0c306ee 0x7c4051465d86e6 0x10441ee884a8147)) (q (w 0x5fc2a341f1897a 0x5fe36285d908a2 0x1ef2339c51f1091 0x4cc20245718ae2) (w 0x584386440588da 0xb3616682d3112a 0x11b6262836f09f5 0x145227dc2491125)))) (q (q (q (w 0x203c0fb46858aee 0x92409b84190566 0x1542159c6190b22 0x21922a8c3bf020e) (w 0x100a044c0890456 0xb0c29a42dd85ba 0x73c129856c8587 0x1494390425389e2)) (q (w 0x14d63c387cc8807 0x2a05fc1d1017d 0xe444a41d18122 0x15b6189872b105a) (w 0x69a061c3b50185 0x67423a81390646 0x14b419b419d84ae 0x1cca0d3c35d09ee))) (q (q (w 0x1304044822b06de 0x6861bf81a08113 0x108a12bc2950551 0x1c42a341cd839a) (w 0xa56169846480e3 0xb4e14883b705e5 0x192a179c22b0c7d 0x1722191c649069a)) (q (w 0xd641ed436f8526 0x119c1e143b587b2 0x151c0c081d687b3 0xd4432441818452) (w 0x108e00d800a83af 0x29a18ec31d0d25 0x12c43b840a786ce 0x12a404081a689ef))))))) (q (q (q (q (q (q (w 0x69e08b85d90f7e 0x12a604b86110015 0x15d2102c1d30409 0x13dc0ed452d844a) (w 0x151e1dc885489ef 0x117e08b871308bd 0x117e22f835d09e5 0x130c2ec86c508a9)) (q (w 0xddc15d4455888a 0x6e40fc4387870e 0x13ce110887083f3 0xcb22e4c7890c09) (w 0x7da308c249048a 0x115205fc1f3017e 0x1b1422285e907aa 0xf9c17c81a287ab))) (q (q (w 0x153425384ad092a 0x180438f86f90f76 0x11c423786d10bb2 0x200c2cc859b0b3e) (w 0x68e12481b904d6 0x191209fc13f0e7d 0x1d432844958406 0x1eb406981da8b3f)) (q (w 0x89c26381c90026 0x1a4e26a86468bd3 0x17442187e70471 0x176412484c3088a) (w 0x196434bc5950c62 0x1944101843f072a 0x134432284610c9e 0x167c4454699899e)))) (q (q (q (w 0x194c32b84d10d32 0x20f43cb459f8d26 0xc6c32483810d33 0x148c269869b8c96) (w 0xef4243459f8b3e 0x1340b0810d0ea2 0x171c09e882d0d7e 0xccc284858701ba)) (q (w 0x117414240dd8702 0x11c4178833112a 0x15b415083cf000e 0x134c06e87a105d6) (w 0x1bec3db843b09a2 0x13a43ae40dd8a4e 0xfc40b281ad0cb2 0x191406e86570886))) (q (q (w 0xf421d88950df6 0x133c29380470d7e 0x5741fa403d8b3e 0x1edc142803d094a) (w 0x225400385270626 0x1e2cf843b008e 0x17dc25281ab0e4d 0x1afc0038279059e)) (q (w 0x10ec2688047112a 0x167c06e83130a4e 0x26c2884007899e 0x19141ca888b09d2) (w 0x133c06e86570df6 0x119c221859f0a4e 0x1afc0b08751107e 0x1edc2688007105a))))) (q (q (q (q (w 0x167c21d852709a6 0x1afc0b0879c800f 0xad417582f1103a 0xb3415d403d8626) (w 0x1c07a83db076a 0x149c3db803d0626 0x20fa003c59f0876 0xf60d5816d08ca)) (q (w 0xc4c40e81890e4e 0x17dc0b088948137 0x121a09ec3130946 0x11c2fd813d007a) (w 0x162441682eb0dea 0x1edc06e800709a6 0x149c21d84cf09a2 0x1fac0b140078b3e))) (q (q (w 0xf7434b83410742 0x8bc3d3812f0986 0x17640a6840f08d6 0x217431a86010c62) (w 0x80c01ec4e908d2 0x191c32580750c8a 0x193c26a843f09a6 0x13d423e84d10ca2)) (q (w 0x172c15d40dd8912 0x148c1c0802b0616 0x37600380dd0cae 0x192a09ec4d304e5) (w 0x1184269864f007a 0x10fc03a86450406 0x195c34984d10ca2 0x1d0201ec0dd027a)))) (q (q (q (w 0x192432b84c50442 0x4c31f40dd827a 0x3741c083830cae 0xf44322824906ba) (w 0xc4c37d80f5075e 0x194c29388450f8a 0x2022003c007007a 0x196201ec3dd081e)) (q (w 0x1d62003c4cf000e 0x69206ec1c90492 0xe3c04b413d826e 0xde40128332829b) (w 0x58620787dc82bb 0xf9a0b1c0b10691 0x18320bbc44902ee 0x69612486190fea))) (q (q (w 0x19120c1c1830c89 0xc4420140998132 0xa16263853c8407 0x1d5408084b10eb1) (w 0x1912166c4c7043e 0x7ac32241e783ce 0x7b60f6864483d7 0x191204ec1d30139)) (q (w 0x23c3224095812a 0x24e0498644811f 0x19120f1c1e30c89 0x1b5432241e583ca) (w 0x7f60fe8644859f 0x1912116c22d0c89 0x74c1044125824a 0x4a60e981288413)))))) (q (q (q (q (q (w 0x1912096c1d30259 0x1b943224237846e 0x62e0c5864485e3 0x1912185c7d30c89) (w 0x1e34322407f80fe 0xd063d786448623 0x19121d7c6db0c89 0x1fdc32242338466)) (q (w 0xef63e88644876b 0x19120f4c1e90c89 0x48c3224195832a 0xf3e0e986f28247) (w 0x19121e8c74f0c89 0x74c25943db90be 0x3be0e980ee87e3 0x19121fac1d30ba1))) (q (q (w 0x207c32244038aca 0x117638386448893 0x1912230c1d309d9 0x74c2e34127824e) (w 0x1a34268868883a7 0xf74234828c88cb 0x1834368820a88fb 0x8fa105c6150c02)) (q (w 0x8fe32786530e2a 0x1114261822100e1 0x184c32b864f0ca6 0x12ce32c88530e2a) (w 0x12cc201835d0a75 0x194c22284c30e2a 0x195c32c88530c9e 0x4ec27c44b38c26)))) (q (q (q (w 0x19441ae864308d2 0x19542688333000e 0x130c32c84e90966 0x214c3278653088a) (w 0x2a09dc6130cae 0x166a024c0450092 0x7b2259c7c9050a 0xe4093422d845a)) (q (w 0xe622482a90562 0x13da093c2170a59 0x13b626387130d8a 0x7243ad83e109fd) (w 0x88427484c30492 0x1984048850487c3 0x3d407b83e10026 0x19cc1e9815d0652))) (q (q (w 0x2c1b983b10806 0x16ec13b82990ed6 0x17ec4088895055e 0x153207bc313081a) (w 0x1da40a283e5075a 0x7cc25884b5039e 0x18342c885d90da2 0x1aa425786190c1e)) (q (w 0x96434f84bd06a6 0x81c04e8310828b 0xf4c06c86c900fa 0x27c0a283130d7e) (w 0x12e414c866b0692 0x9bc012807b10ee 0xcc4199835b0d5e 0x134c35584d9108e))))) (q (q (q (q (w 0xd5426e83b10cf6 0x12ba03ec4e1107a 0xb4c2068467034a 0x2c25c803b055e) (w 0x1a7c33d833300f2 0x1aac357809f02e2 0xc041db84dd0522 0x20f426984d90dae)) (q (w 0x1f415d40d989c2 0xaea03ec6f501b2 0x211c1fa86d7004a 0x840f340258dea) (w 0x81c24c806d00b6 0xd2435f881b0076 0x8618982990972 0x16e35c844503e1))) (q (q (w 0xa6436b80bb0575 0xf4c010810c80db 0x1bd427083131092 0x22a010c331108e) (w 0x844431850b0a52 0x432045c0c902de 0x120c0b681ab00c2 0xaec440884f05a6)) (q (w 0xec010808b06b6 0x2c0368347006e 0x13644238331013a 0x1f41fd883d09a6) (w 0xec401240218dea 0x100c03c86d70576 0x2a004c6f50012 0x240108877108e)))) (q (q (q (w 0x1b0c30684ae8013 0x190432c82590d9a 0x1954195864f0c8e 0x1bd4036809f07f6) (w 0x60c26984d910ee 0x20f4270807d0012 0x2404880970016 0x1cf427e40098666)) (q (w 0x96411584e90d9a 0x1304320863f0cb2 0x8632a86470cae 0x960e784e90579) (w 0x195a030c4d30ca9 0x1992036c32b0bba 0x1b4194866d0e32 0x1e0435f82cf0426))) (q (q (w 0x27c058802100c2 0x1dac26984d909ba 0x1e4429835d0706 0x13841b982bb0dae) (w 0x1f6004838106fe 0x8403e82070681 0x134c26c809f0162 0x1b5c1ae838309c2)) (q (w 0xe041bf83730576 0x8627086470012 0x130c22283530a75 0x1aac357869f0d52) (w 0x16c359407d8d5a 0x17240b0405b8d4e 0x1a0c33c867d0d02 0x1e4010813a8117)))))))) (q (q (q (q (q (q (q (w 0xdcc15d84d90dae 0xcea010c00906fe 0x180423e83f702ee 0x189c2f086d10bb6) (w 0x130c117861f0c4a 0x11a41ee840f0c0a 0x124027409d89d2 0xaac21b84b90036)) (q (w 0x1a8c13d88530922 0x1ac435b86b5013a 0x136416a83390cfe 0xaac25c84228093) (w 0x2ee13d8853013b 0x139204ec32f0139 0x22c02d8781034a 0x2ec26c804906a6))) (q (q (w 0x119c03e833504de 0x9f4005803b05a6 0x138405d809d066a 0x1b5c1db84dd013e) (w 0x22043b584d309b2 0xdcc1c0835d0576 0x126010800906fe 0x3dc169825907b1)) (q (w 0x21dc01b803b0cd6 0x27419a827d0016 0x1ab435586af0cf6 0xc4c01080090702) (w 0x1b5c26c804909a6 0x138414883b709ba 0x1394076866680b7 0x195c3c083c304b2)))) (q (q (q (w 0x195432786470cb2 0xdc35f82af081a 0x8400483810172 0x223c26c84d30626) (w 0x138414886d70092 0x1b64005403780b6 0x21dc02dc291013a 0xc4c0108009006e)) (q (w 0x16a01bc3b70092 0xdc23383070076 0x1b5c18980210012 0xd5c0248291076e) (w 0xe143b540098012 0x5f42bb402186ea 0x195a01bc4e90d7a 0xac15d403b8636))) (q (q (w 0xfca015c0c70f26 0x12613c845b085e 0x16e0e4821f1031 0xcd4011818f0251) (w 0x1582011c3f907e6 0x344158407d8492 0x21b42d3408b885e 0x179c2d3409d8962)) (q (w 0x1714234858d063e 0x4dc18740b98492 0x8ac1b582848177 0x3261b0833c818f) (w 0xa0206cc3050f9d 0x192a076c39308b2 0x195407bc64d069e 0x125c0af86e90277))))) (q (q (q (q (w 0xc4c21786ed0e8a 0x13c1fa834904f6 0x3b41ac88530036 0xb2418983170606) (w 0x10bc13d82ad0552 0x3c43978704809f 0x114c09080e902d6 0x15402883cd102e)) (q (w 0x155c2bc81bf00d2 0x15d42b7856b0be6 0x65c0bd820d0ae6 0x9b4166872d01aa) (w 0x14fc272841908f2 0x160c2cd85d30c1e 0xf7c1158651018e 0x204260835d0912))) (q (q (w 0x1f5424680ec80a3 0x195c447842f04f6 0x214c14b863f00a2 0x13c1a7864b078e) (w 0x1561c0831c80a3 0x214a034c0510c99 0x8f4079401b8036 0x3fc0d8826700a6)) (q (w 0x3ac0268639031a 0xa14272853f0b36 0xbbc11581470b06 0x20416a836f05d6) (w 0x1e415d86570c7e 0x6c005885300f6 0x1a42fd865d06fe 0xd74217827b00aa)))) (q (q (q (w 0x14e02884c1009e 0x14402980090c99 0x1952029c06100a3 0x1c011405180a2) (w 0x126a003c42f04f6 0x1c2c284590a42 0xb9415082a705da 0x13c029805109a2)) (q (w 0x214a003c42f04f6 0x9ec198800703a6 0xaec1818256800f 0x8c0e888528047) (w 0x1c41e838d06f6 0x22a027c27b085e 0x20f41bd804f0036 0x2a003c27b000e))) (q (q (w 0x6e13d80070892 0x8e011830d03dd 0x1c1ed827b0036 0x12e4156401b885e) (w 0x125c381813b0532 0x7bc3a283f303ca 0x2c429833106b2 0x11241ed801b0cba)) (q (w 0x1e217827b000e 0x36200dc481093d 0xed44294045808a 0x12b42d7828c809f) (w 0x1463fd85130ad6 0x1922029c3850a19 0x129c41d4055879e 0x22cc3eb40698b32)))))) (q (q (q (q (q (w 0x195c11087c880f3 0x137c337407b8ca6 0x157c126857681ab 0x11a40ee8595057e) (w 0x1b143af860d0da2 0x194206cc4e90c1e 0x35427280d909be 0x35625d86590912)) (q (w 0x3a60d081a90575 0x168c0d78261006d 0x1b4430786c50c32 0x16b201bc2170c1a) (w 0x5440088133024e 0xfac161803702ae 0x7b40f4810f0c86 0x84c113863f0132))) (q (q (w 0x18642b4832509d2 0x4630786c50bb2 0xc4c04c826301d1 0x29c1b2864d0c7e) (w 0x90c2bb88210a2a 0x1904136826501ea 0xd7427487530c52 0x15c039800a806f)) (q (w 0x226202bc0af020a 0xd9432685150212 0xc5c02b863f06d6 0x1a1202bc35d09d2) (w 0x13a407f83650be2 0x2c12f80b280e7 0x1cc31f80af0466 0x6dc32181fd0246)))) (q (q (q (w 0xdc0d680570c72 0x1b40388753089e 0x1b4431486410022 0x183c30685a302fe) (w 0xcac1ee84e50c32 0x13a425d80070c9e 0x137c32986510cae 0x441a686488023)) (q (w 0x4632c865701aa 0xce4008805f04e5 0xde003832a8023 0x1bba008c0110b9d) (w 0xfec01b4057869a 0x1b63b784fc806f 0x19da039c4bb1149 0x812059c675069a))) (q (q (w 0x52c29084e709aa 0x18b428940d58872 0x103423383aa81d3 0xaaa075c4a50942) (w 0x49432140d181a2 0x3ce2f0815281db 0x21c2084c3a704a1 0x131c38986c500da)) (q (w 0x8ac1b580f080db 0xde444f80228243 0x48e17083088047 0x12c43b4812590ba) (w 0x18fc07c86408267 0x40407e865a8277 0x51623c864c81fb 0x462cb84db0021))))) (q (q (q (q (w 0x54e1d883b70575 0x8dc17385250722 0x14e292805282af 0x57633b805f04d1) (w 0x2d20afc43d0c85 0x103c23540b5878a 0x166082805882df 0x1012082c4c305b1)) (q (w 0x9fc0454171882e 0x35e00480d68117 0x1d4a0bbc22109d9 0x131c0a3417b89d2) (w 0x5fe0d3845e828f 0x190a0c6c43b0c85 0x10d43214197838a 0x6ae21f8642834f))) (q (q (w 0x190a0d8c4310c85 0x10b432141c5886e 0x74e100864283a3 0x190a0e3c1c70c85) (w 0x704321415982b2 0x13602686428383 0x190a023c0470c85 0x50c32141dd83fa)) (q (w 0x12e02586428287 0x190a0adc15b0c85 0x59c32141e5892a 0x5960b2864282cf) (w 0x4a2095c14b0255 0x52c22041298296 0x7c60a5820883d3 0x4a20a5c14b0409)))) (q (q (q (w 0x4a61f983f9031e 0x178423a819b0a25 0x88422f418f8da2 0x4ca0fec4af0c1e) (w 0x7cc0fb81cf033e 0x13a4124885d020a 0x67e18988108267 0x5ce0cb81c102e5)) (q (w 0x2224225844504e9 0x15040fd862b0b56 0x72427987670eb2 0x122a0cbc4c70442) (w 0x77c32b41cf8b26 0x574314868083bf 0x5fe222817e82bb 0x7f204bc503012d))) (q (q (w 0x183c43c41fb883e 0xe20bfc41f02fe 0x9ec21981fd890a 0x9e421784088403) (w 0x20dc3fc8518840b 0x1b4409942078da2 0x183c30685910d8a 0x6cc12e41338c32)) (q (w 0x53a088c1750222 0x15ea0bac2490816 0xcb415f41b38432 0x105c09b80b88413) (w 0x20840cd83e28173 0xf743c785130dba 0x46c1f3419b89d2 0x1e2c106c4c708a2))))))) (q (q (q (q (q (q (w 0x846263822908a2 0x3ce30c80f30c19 0xa7a114c3b70f05 0xaea117c1b101da) (w 0x6f4249423d8f2a 0x94626c8322849b 0x42c157837707ad 0x42e18a804d109a)) (q (w 0x191a12bc0f90b79 0x44323425d89c2 0x98616f888684bf 0x10040e682a3091d) (w 0x5041a283ff0512 0x1e42001c0030642 0x23429981db006a 0x40068114806b))) (q (q (w 0x15740018034801b 0xb5c130828e8007 0xea410483a2806b 0x15cc2d98035068a) (w 0x4c409b8135024e 0x18242b384b1096e 0x170c30c85910152 0x85c30a86010c1a)) (q (w 0x23610c87de806b 0x2a632085df0c71 0x59208ac3790575 0x2a093c0ed0362) (w 0x1f5432b40b18162 0x2de05b8640826b 0xc220a0c04d0c71 0x1a406e41998332)))) (q (q (q (w 0x1712034c21f09f6 0x101c1034209826e 0x99a130c2490d86 0xc4c3bd42678536) (w 0x36c11482ba84d3 0x3a2136c5250406 0x6ac27340e988d2 0x9e6451864884eb)) (q (w 0x9f415c829101a1 0x35a04bc0970096 0x149406d849d0ed6 0x86010858e81a3) (w 0x28605280a10a65 0x2a052c3970181 0x87c27d40c1816a 0xa241d3807881af))) (q (q (w 0x22042a8407989d2 0x18ec057800a84ff 0x14dc2f18516815f 0x20c01884f10da2) (w 0x99c2cc811d0236 0x1ac03488c300b6 0x724080821f01ae 0x99a018c4cb0492)) (q (w 0x88427487790796 0x5dc193888880b7 0x3fc009406b8d8a 0x46e030864a81af) (w 0x1ab208ec39b0cb1 0xa0632a84d107e2 0x11a412487a509f5 0x474140821f0cb2))))) (q (q (q (q (w 0x1a82140c6470236 0x1a4018808110a6 0xa04359867d0d16 0x40408d803b023a) (w 0x1b442d4406986d2 0x165c034411d8bc2 0x1964009864680d3 0xbf40a082b08027)) (q (w 0xa94090414185ea 0x15041e6862b0732 0xb3427985d3048a 0xdac11584c7018e) (w 0x6ac13d814110ea 0x20c0518892818f 0x18ac0cb85a30b22 0xf40ec8121002e))) (q (q (w 0x724063864f088a 0x13443b386470ca2 0x19241b5822b098e 0xf6329834b0caa) (w 0x105c11a87cd0bad 0x112c268865110a6 0x19d40b887da8147 0x12b427580a30d12)) (q (w 0x13bc27e821b03aa 0x166c36185e10d8a 0x20404180870b32 0x16043e487670c06) (w 0x131c0dc84b308c2 0xf432984d10456 0x195408d806906d6 0x193431f85970202)))) (q (q (q (w 0x148c030869a807b 0xf601e86570caa 0x194432380750bdd 0x194c01e865509a2) (w 0x11415d403d8b2e 0x162c0674045891a 0x11a40e4824910ce 0xa1c3eb864e80d3)) (q (w 0x164022803f04f6 0x40c39f8639025e 0x18cc2d185910bca 0x1904067809f0c6e) (w 0x11a40b4824900d2 0x11c32381c90cb2 0xe3c26784d50952 0x195401e864b117a))) (q (q (w 0xfe32b80610c9a 0x1a4a02cc8bd0ca9 0xfc02c86550172 0x1a3a01fc6551116) (w 0x192c01d803f04e6 0x1a6201fc65300c2 0x9cc32b85230712 0x1954030803f0cae)) (q (w 0x11c005403d807a 0x1d4323403f8096 0x19542f784d5117a 0x59201ec653007a) (w 0x5b40e08143025a 0x133410e803f0016 0x1d22025c007029a 0x1660e481db0bea)))))) (q (q (q (q (q (w 0x18fa034c0070c9d 0x148432c80310096 0xc632a803d031a 0x195401e80d50cad) (w 0x20407a80dc8097 0xe040f086130b0e 0x1d601e86550a4e 0x13a4233806d0f35)) (q (w 0x1d432b81890442 0xc4c26582490dea 0x6340348659000e 0x195401e864d0a4e) (w 0xf40a587b680db 0x195403ac4d50caa 0x92402d86568107 0x1a434984cb0062))) (q (q (w 0x193442b839b0c92 0x192c32a8659007a 0xf1c036403180c2 0x149c27381d30c8e) (w 0x195401e818d0062 0x1ac318885c80b7 0x20fc251844308ce 0x21427481ad0626)) (q (w 0x191c02d86490076 0xc429384e703a6 0x192c26886510cb2 0x195401e818d00c2) (w 0x1b1c00a82c48063 0x1cd431285db0b9a 0x156c05385ab0f5a 0x18c445486bd0486)))) (q (q (q (w 0xf74209845f0422 0x131c2748221022e 0xf41cd804b00d2 0x194401880610c96) (w 0x192432c865509a2 0x5403a864c802b 0x215a00ac0310caa 0x18432580150106)) (q (w 0x7bc15040158062 0x133c00a40318552 0xe7428840158caa 0x111c046403d88de) (w 0x150400a84c10366 0x12e30786c50c32 0x17e412a80e1041d 0x1b4430c82190396))) (q (q (w 0x183202dc4e90c1a 0x1ae26084e504c2 0x17c2036c38104d9 0xd7c3ff854f0792) (w 0x84203ac4e90aaa 0xe2c08a408387ba 0x133406082ba810b 0x21e2a587d5012e)) (q (w 0xb72046c19304fd 0x21740288517095a 0x94434840518492 0x98c06182ba8147) (w 0x1fb2053c3830342 0xaea063c2c3089e 0x33e01883b304ee 0xd5a053c107014d))))) (q (q (q (q (w 0x57c003867308fe 0x20f413d850081ab 0x10a400e812881bb 0x22412e401d8a5e) (w 0x136432c84e90c7e 0x22600a80090c92 0x1dac1a4801f0161 0x41c442826906ee)) (q (w 0xc4c1dc88770112 0x9e409d859c803f 0x22632080150982 0x138407d83e10c8d) (w 0x53c0cf804d0c72 0x7c320824f0ca2 0x136432c865302be 0x16c3c740b1802a))) (q (q (w 0x13941e1836d06c6 0x104410885dd0c5e 0x13a426080b107ba 0x190412780090c92) (w 0x1964329815f003e 0xa7202dc01509b2 0xeb438986c50302 0x166c1638363064e)) (q (w 0x22c43ad859d04ce 0x93c00a84e90982 0x42c10281528163 0x2c2070c15f009a) (w 0x193c070863901f6 0x224320864900b6 0x24329815f003e 0x7e11084d90cb2)))) (q (q (q (w 0x168c368818f00e9 0x20c1b386190c1a 0xcac1ee85dd09ca 0x1a400384dd0ca2) (w 0x194c26083510c92 0x5426c865909d2 0x192c110801f0c9a 0x15423b825c803f)) (q (w 0x136432c84c10a8e 0x6b42928009002a 0xe54015405b81a2 0x130402a810d119a) (w 0x1964320824f0012 0xaea015c01509b2 0xe24118822900a6 0xaa02ac52501b6))) (q (w 0x15431f821f00b6 0x3440d681c1038e 0xae32b815f0a4a 0x1374323832b0321) (w 0x1964260800709c2 0x5140eb801509b2 0x2ac64d002a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6329586595039975187723057745740819790021527044395490676103963738925183862695948107780),(2,216055242866692),(3,16175112405),(4,15101255893),(6,419277059835457252561782950781553643692037),(8,1499188),(9,9371765713299667419165),(10,983093),(12,596749970605233053198351302801),(13,72846488539933675336630447),(14,69823915650911676806897705),(15,563011531844263976),(16,626467785988668796629268725968),(17,626470506219350392933335605383),(18,63473212974265539158685126476071010335),(21,8892344071649984159784),(22,572010483016966175),(23,16710901845),(24,8560325195777231667396),(25,886458763716739102561779728391),(26,4203861993007491088624286702901666081084350495),(27,1085484616305680487),(28,8560320691627848400948),(29,8322211925),(30,14093884496544566878287),(31,9799016488),(34,9335011880181003591815),(35,9195020328),(36,16175112397),(37,13909804406058160447541),(38,9731907624),(39,125908376666164),(40,63477898215837859505081237746926075948),(41,1139543211977056444),(42,8892339568052504330293),(43,15503138901),(44,6247269385403484767722706250645510),(46,38387564200851427920633894),(47,139102516093015),(48,1761400),(49,14093884491596093415511),(50,8892371093253319286929),(52,16174981220),(53,532352604752107312460042002485),(54,9335137992517187461333),(55,106389051217826614702506001),(56,38388007003782237519675452),(57,4612231011161065381917),(59,81073589989720068),(60,38388006967746293205229647),(61,11807051246225162838048),(62,4685981958111746252841),(63,968361341596360756),(66,139103053717710),(67,76473450389659851848654888),(69,1085493418908516485),(70,1148541614333091997),(71,86321663205428),(73,117107988783156),(74,86321663090740),(75,8892299034556414074920),(76,117108525670452),(77,42540448221151261597998151962686292172),(78,38387933167259749374681126),(80,1787959290716413956),(81,116556689252436),(82,2576173061740423288364258709569580),(83,1013427024818315412),(84,1153061707439128592),(86,25993934493262710520725508),(87,8301994200505913680006),(89,963886880704634934),(90,118211392823431),(91,118209782145054),(92,4685981958108659228713),(93,38387896273771601955577897),(94,314470926191642825358326612016),(95,93694038664121072536961028),(96,968387730009636996),(97,123709756268701),(98,1153045214430683343),(99,7708197100479039342841568797958221),(100,29319882571365127322697757),(103,5172588922630941041648828059091150),(106,77078319244936979655860264),(107,4686035974915774193681),(108,933445177628157989863786602583),(109,1153060607929049303),(110,9298240004618901528789),(112,72846230253995290946314280),(116,314473646385435442613838282814),(117,42540184510202357164639385862770950206),(118,125905154768936),(119,139103723774005),(120,1711436585126035516),(121,113945538607230190979817513),(123,15034138745),(126,86871888371745),(130,1711436586065633325),(132,21103441779643301547947994440788197420),(136,6004048859929574453011395905953833),(141,983126),(142,8377090783556487747642057330319454),(145,33854018585813373099032620),(146,63473212966840619965446290012455157804),(147,72846230033291969760231464),(149,1026915284114505769),(153,933445177628139969417761447958),(154,14295867516),(157,10604478497),(158,10920981455022487576612),(159,51510160955242453305135406470371016710),(163,113949818819361076144414740),(167,314474553374966073163514363964),(171,76473450434696947499671604),(172,97317987590184),(173,101716033871912),(174,945850874260566779193022922783),(175,16175145000),(176,13134644792563942072388),(177,999917328065093779),(179,8560118009300832550952),(181,38083487868852574695555102),(183,13208377720165559361615),(184,13208377720165357707305),(185,132503634845736),(186,63478344906699133715565038659361538103),(187,1878069771338424340),(189,14094753694022233456687),(190,114859759342613977125863469),(191,64379912125495115038236713),(193,123709353599028),(194,77380624486820780614983845),(195,1441185968370737169),(196,633901471333153050184327495884),(197,101166680801332),(198,136905372803112),(202,1153060607525888052),(204,33854018585804027250221100),(205,520010942184180883266804128604303265316908),(206,8620910540316525224013882622099503),(209,2576145825548438628967520579952672),(210,1697926885889466390),(211,136904835899432),(212,8302021238599640678559),(213,16712015912),(216,132506789388328),(217,11363757363134139375636),(218,124826276857168574034927678),(221,131951059410985),(224,132503030849576),(225,1441221702901375008),(226,15638241320),(230,126035018222850515277357075),(231,63478344906699133715529002164150698037),(232,15638257704),(235,14228070497),(238,101717106917416),(239,68177841807444),(240,1153060607122448437),(241,103916265185332),(242,136901613223976),(243,103366442385460),(244,9150666052579048063017),(245,101166076821556),(246,103365100077108),(247,127557309071495),(248,136351857418281),(250,1396163716931960851),(252,13577366650333441073193),(253,7858875991880922210345),(254,76171182117838040518393908),(255,136901613240372),(256,9298280541413594275892),(257,1139543211977195725),(259,1022603457747123634779745738814),(260,11437553339481138307113),(261,113945944534685604750417968),(262,107599010100150317097590829),(278,842263300809064500),(279,1139543212244238376),(281,959367887377899572),(283,139100905775156),(284,38388006967746293205024816),(285,114859316620751256066301993),(286,77380144799409572540940448),(287,8855464044823222714428),(288,213859239821343),(294,13577312605488242499601),(296,17114497145),(297,15385156547615750807578),(299,4464580469339237638173),(301,10469482549),(302,1761334),(303,442420),(308,8892344074404871012511),(313,16980295892),(314,140754199969832),(316,116558702551133),(321,1441220602986995729),(330,1135037413527888044),(345,933473892936837314568285249577),(347,11806479219254102499369),(351,933444573054567718107344601165),(352,37783101318059662709833774),(353,14020088513050675093573),(357,9445872508401713119441),(360,132506520756388),(365,13577312604388730724400),(369,140754200338616),(372,11437445226701668032534),(376,9408979012007419551796),(377,85770296074293),(381,89464975227449398050234376),(388,33854018585804027250196524),(389,139102516387892),(397,16979255381),(401,14363033721),(405,126459139006569),(417,113945944440104513876451369),(427,123709890928846),(436,2089080),(446,1139540462795194525),(451,123709890871453),(456,9445872508949925167261),(471,14295277620),(474,117107988676660),(477,1148550411231920335),(478,120960574529588),(480,1004420928229703839),(481,4686036011203483729982),(488,81922609283100),(490,1032506373524700886170258415676),(500,107598714970261185723138084),(503,1139547610023633080),(510,2039894),(513,120960574447668),(530,38387859407305048609513501),(531,4686036011203685048382),(533,132506654990502),(550,13909417040410885677094),(554,126035128889807458127020068),(555,1396163717401862163),(558,959370087072161844),(561,76171182117838039444594852),(562,116556286443604),(566,4686035991408582983709),(575,77078319244940828349309135),(596,120960574529670),(597,67402300461503032393654310),(599,206716307046501),(612,93091014622874453569339398),(614,139102516387987),(641,121510330744989),(643,86867257516055),(653,120410818715796),(663,127008962683044),(664,213858904293420),(666,115758484614792717451845673),(668,1892406),(669,38388007003782237519675484),(672,3547445),(673,1139547610023633084),(675,9445872500154502996125),(679,3320765255823988736044),(684,107598235323386772274356229),(689,14130777965446639697951),(692,3547433),(693,216057927548972),(695,217707194990636),(696,3320792278522472734724),(697,222105241501740),(699,38386900045993434027507756),(702,13577312604388730732585),(703,1441214007326769193),(712,3547447),(713,222657145061452),(714,14093884498193834369118),(720,4686036011203080994878),(721,3547457),(722,1441220607819104301),(728,4686036006804967432262),(730,1044962121035686024),(731,1711436585663037499),(732,4685981958111276490793),(736,139104932995256),(737,3383639),(743,1499222),(746,3514721),(747,8855464076159572877366),(748,3416421),(752,3383655),(754,3449191),(756,114859316629765052525092893),(757,1085495067840979080),(758,38387859407305048609521695),(760,1441221708136013856),(763,633901471333153050184327495877),(766,113945944534689999508381741),(768,3481969),(771,4888575750733817389420529544822816),(773,14020088513050473963580),(776,33551454981412405790564396),(777,139103322153108),(781,4686035992508094652447),(782,1441185968370720785),(784,111225861386506744732450857),(785,4464634540573252354080),(788,1720444885033213983),(798,113945095885355379520225302),(814,125909182669013),(815,1135007172124975158),(823,131956831363177),(824,314473344264642988449462673449),(835,125358553636981),(841,2039862),(846,217707530518559),(861,1441184869798633501),(866,3416445),(872,3383679),(887,1892438),(888,835670),(890,15101239501),(891,122060220391559),(900,118210855846020),(906,131956697145449),(908,36574286156374983437443101),(909,8855464076159304409142),(911,1720444883154198590),(923,117111746961556),(925,14020520860264573075516),(927,1396185707164614694),(929,14227873879),(930,127558718496932),(938,4612235521360111583261),(948,1720444882952634419),(949,119861197504711),(952,1711436586065690677),(954,314474553079800153585719427120),(955,1720444885033271351),(959,16643711061),(960,138553766912117),(962,14093884496544566927454),(974,9445818464106740195504),(977,1153045214563803169),(982,14020097521899197399100),(984,1085494518890414216),(985,1085494518889906311),(986,14093884498192089202719),(987,136905372737720),(997,1117018059497611305),(1002,16980287693),(1003,13208440776058035019846),(1008,1720444884831576111),(1009,1139547611097530552),(1010,14094708658021262041135),(1015,107598678058756989990314020),(1022,9298240004618901233828),(1029,37783433336941040001228877),(1033,38388006981251042021662752),(1038,8560316187478465282246),(1044,1153045213557817503),(1045,517497323985521333182413652016),(1051,14093884491596093440062),(1052,14093884491596093464607),(1054,15369732309),(1057,107598678099293235598630948),(1060,1153054010859307228),(1064,14020097521899197399069),(1070,1720444884832075831),(1073,1080994217999245484),(1081,93095147306071149387358258),(1082,15369674773),(1083,123709487833223),(1084,1693422187489140777),(1088,15101280465),(1090,8302034746649542385821),(1091,13577312605488242360361),(1093,2039934),(1098,1085495068646211720),(1099,1148557009039925461),(1107,136351858475049),(1118,2039910),(1121,4685896366076239069216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752634,get4 s2752634 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752634 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x190402a808703ad 0x5426c8659005a 0x7c015864d0cae 0x96c016c64b0ca6) (w 0xdf424b81e080ab 0x1c2415783030576 0x4d404b84cd007e 0x57c00a83510c92)) (q (w 0x84c015864d0cae 0x194c00f802d00aa 0x1374337401f8c96 0x2d40b1800a8057) (w 0x21413e876b078a 0xb6199833506f2 0x191c244802b00d5 0x7c26e865109c2))) (q (q (w 0x5432584d90cb2 0x1ecc13e800a803f 0xae0af803f112a 0x1342da85eb0575) (w 0x35c07a86390352 0xc4c287815f0026 0xce419184df0c8e 0x5400f80ef0cae)) (q (w 0x18fc04880a68027 0x54191802b0026 0x4e326801f0672 0x4c320861b0a71) (w 0xd3c00f80ef0cae 0x1962009c01f002a 0x17c2009c01309ae 0xd940cd81b301a6)))) (q (q (q (w 0x132202ac0150982 0x2bc05380270102 0x190422780550c7e 0x8840bd87ad0ee2) (w 0x168c19c83230c52 0x178436286190a82 0x1764106860d0da2 0xf7426084e50c1e)) (q (w 0x541a681df09d2 0x8842f4805880ab 0x15432381c90066 0xd340ef84e9039a) (w 0x15042c8806907ba 0x178430786c50c32 0xc8c01b84e50c1a 0x5426083390c9a))) (q (q (w 0x35423f80ce8067 0x17c00380330cb2 0x5432683230626 0x19440af801f0672) (w 0x5400f834f0026 0xf5404081768027 0x51a019c221088a 0xcc327827b10ea)) (q (w 0xce419180130ca6 0x1394307834d03be 0xde00a801f0982 0xcc32740558cde) (w 0x17c06e4033838a 0x5400f83390646 0x1c5401b405983a2 0x5400981d100b2))))) (q (q (q (q (w 0x67415f8108806f 0x11a42ca80630bfa 0xd340ef842709d2 0x18642c886150392) (w 0x139430686d10bc2 0x5202cc0150982 0x4c326803700aa 0x19bc272860f0066)) (q (w 0xc8c1a681df006e 0x7c19c84c10c9a 0xd3c0098653002a 0x77a009c015003e) (w 0x1374328401f8076 0x82201bc0f30067 0x106427286190b22 0x4c26084dd0ca2))) (q (q (w 0x191c00a84d90cb2 0x7ec034405589c2 0xc8c325801f0026 0x7202dc01500aa) (w 0x193c32e888104f6 0x4c02d865302fe 0x154191864b003e 0x36200ec64d002a)) (q (w 0x194c43c84210982 0x4c325801f00b6 0x74328801500aa 0x20f4256873a80c7) (w 0x1784260816b02e2 0x183c362823b0c1a 0x193c13d804b0a82 0x18c00e865102fe)))) (q (q (q (w 0x18642d18221056e 0x4c00f865310f2 0x5402a864b0646 0x9c021404b80b6) (w 0xc1c181550952 0x4ec00685450a92 0x3ec12582410d3a 0x37c12b80e301ce)) (q (w 0x6e415b82210096 0x17c1a684c100f6 0x170c2b485a30842 0xc8c30a86010c1a) (w 0x183c362823b0c9a 0x194c43c86190a82 0x154325801f00b6 0x21ca001c0150026))) (q (q (w 0xbca006c0150982 0x141c32c800d011a 0xc17480590392 0x150413d801d0ca2) (w 0x5fc30c864f0b22 0x16c329842110f2 0x1543258323003e 0xe00a80130c9a)) (q (w 0x139427080370c8d 0x5400984c1083e 0x76325800d8c9e 0x194c00e800703ad) (w 0x541a780150006 0xafc0e7401d8006 0x19443c28469072e 0xf430c85a309ba)))))) (q (q (q (q (q (w 0x1b1430686d109d2 0x108426084e50c1e 0x19640018013003a 0x292013c01509b2) (w 0xbe417b811d0222 0x6e444381f10c42 0x15a4306800309c6 0x139430a86010c32)) (q (w 0x9c00984210982 0x1374328846907be 0x136432c801d001a 0x20e405b8641002a) (w 0x1b4400184dd0ca2 0x136432c84e50c1a 0x5400e84210982 0x1942006c64b0026))) (q (q (w 0x3432386ef0172 0x7432584d90cb2 0x54001834f0026 0x361a8864c8007) (w 0xaca009c7d50059 0x10a40fe4015872a 0x81a00ec00304f6 0x92430681a5013e)) (q (w 0x7143a2402788d2 0xc2a016c00301da 0xe7c05e40378006 0x190417e846904b2) (w 0x2d40dd86390ca2 0x214022842109ba 0x9ec02786530c9a 0x1a409a8009107a)))) (q (q (q (w 0x136432b83df0cb2 0x192c12e802d0006 0xb632a865700be 0x69c3a2403d89a6) (w 0x1a4a021c00301da 0x1344328839b0b72 0xfbc0f18542808b 0x194a025c0030c26)) (q (w 0x192c0218007008a 0x195c016804b0c9a 0xb6016888b007a 0x194201ec34f0ca9) (w 0x1c32984270a5e 0x3b401686550492 0x220401c40438006 0xc13d81c50cba))) (q (q (w 0x11623480ba8073 0x4c40a8810f03d9 0x84c10b81990612 0x15a4362814f02fa) (w 0x186430783430b46 0x92427483c309ca 0x1942025c0030976 0x194c2108045003a)) (q (w 0x13a427a8655000e 0x15fa021c043005a 0x168c12385a5006a 0x136407b40358c32) (w 0x13e32a80430cb2 0x2ac03b40398072 0x18fc14382830c7a 0x104007808d0556))))) (q (q (q (q (w 0xd409e82fb0c82 0x15a42d184bb0372 0x21e430c859103ea 0x196426c864b026e) (w 0x194433788810083 0x9ec00e865d0ca6 0xb427a83df00d2 0x10c32a8039009e)) (q (w 0xe604981ea803b 0xe2021c249084d 0x4943bb40398006 0x13e27481c30be2) (w 0x97a02ac2c10af9 0x7600e80598006 0x191c32880450ca5 0x1fc060850280b7))) (q (q (w 0x802031c003077a 0xc00e802d09ea 0xb60018182803b 0x1952003c0070039) (w 0x168200ec00703ae 0x92420c84e5002a 0x4dc25582b2802b 0x198a034c2490832)) (q (w 0x105c022406b8202 0x4dc20b809c808b 0x192203ac469008a 0xbc00e4077800e) (w 0xec325401d80ee 0x1ee001822e805f 0x7b2040c00303cd 0xc04c40838006)))) (q (q (q (w 0x21e0018092810b 0x47a044c00303c5 0xc11b40918006 0x25e00182f08127) (w 0x62a04cc00303fd 0xc03f409d8006 0x27e00183ae80ff 0xef2052c0030465)) (q (w 0xc0ca40ab8006 0x2c600183d0815f 0x117205bc0030805 0xc1da40b98006) (w 0x23e001808e817b 0x8b204ac0030129 0xc0f240c18006 0x34600180ec819f))) (q (q (w 0x42069c00302ad 0xc0ee40118006 0xe001812681af 0x1ee32b807b0ca5) (w 0x12fc20c806909c9 0x9cc269865501b3 0x1ec03b8657000e 0x9cc26c865880f7)) (q (w 0x1ee03d8657000e 0x23c3848047055d 0x11e06580950162 0xfc00583770115) (w 0x190403f887704d2 0x84c30380f501f6 0x11c06081730106 0x34407083130c72))))))) (q (q (q (q (q (q (w 0x195400382510cb2 0x6c400e864d09a6 0x640a48002808f 0x4ec31c8877009a) (w 0x204c0d680f501fe 0x18fc13c822708da 0x92418982d1008e 0x196406884c507f6)) (q (w 0x1934269865504a2 0x1dc03d8007003a 0x149c06782e28007 0xc325834d0caa) (w 0xe03b801d0c9a 0x1ed2023c01d0c99 0x36432c407f8ac6 0x1c269865504a2))) (q (q (w 0xaea045c00300ee 0x23e06181071052 0x18e44148019090d 0x6b40db80f50f3a) (w 0x9e4113846d1026 0xc4c024808f0c7e 0x190432c84c5000e 0x133c32c824900fe)) (q (w 0x1954293813707f6 0x1934045864b069a 0x1ec03b801d0006 0x663fe80808007) (w 0x48a001c0030ca5 0x16841e18217044a 0x15c32a401d829e 0xc03b865109a2)))) (q (q (q (w 0x12605080be8007 0x191a02bc0cf0f6d 0x9c27240038006 0xc24486510cde) (w 0x13740308077097e 0x184003832280c3 0x204291846280f7 0x71406784e707f2)) (q (w 0x1fe06880070d1a 0x71406880cf0031 0x184325831b0caa 0x1224023807b00fe) (w 0x1d423240198006 0x1ec32a4047800e 0xbc2748045117a 0x1ec0018019008e))) (q (q (w 0x28c346400380c2 0x1c12886588033 0xc44580030caa 0x91c07c826a8007) (w 0xe0018646800f 0x1dfc03b402f89c2 0xa017c02f0c96 0x6fa001c02f09aa)) (q (w 0x164c2bc80c900de 0x15cc2b5871f08e6 0x1b442ea813900a2 0x11340bc82150bc2) (w 0xe7c38c860d0c2e 0x92425e84af0bda 0xcac32088a70c7e 0x3f432386550c9e))))) (q (q (q (q (w 0xbe00183fb006e 0x4bc05c803f02cd 0x1a4226821302be 0x12bc1cf8719035a) (w 0x18fc12484bd0bda 0x1954327832b0c82 0xdc07e802f0c8e 0xbe019800307f6)) (q (w 0xcaa01fc4c310a1 0xe7c2d0804589ba 0xbc32b40478006 0x19543208249008e) (w 0x193432586530c8e 0x1bdc005402f8c92 0x2d41e0400b813e 0x1f5404380bd0016))) (q (q (w 0x27c031400b8026 0x195c27487550c7e 0x92432784bd0016 0x195432486470006) (w 0xfa41f6400b8c96 0x1934005802e8027 0xca005c64b09c2 0x122438a84af004e)) (q (w 0x2c32380030c9e 0x192c270864b0caa 0x192c2698655001a 0x193c03e86508017) (w 0xf4005400d8006 0x33c0c687e2805f 0xce01786570ca6 0x140c14a83030035)))) (q (q (q (w 0x294055809d0382 0x18fa00dc003010a 0xfc31f404786d6 0x1b1401fc0030c9e) (w 0x2c1cd87770c62 0x33c27a801b008e 0xcc0178653031a 0xce3a1800a8037)) (q (w 0x1a4c017401b8036 0x14d43b4401b8036 0x9240fb873f067e 0xc3274047826e) (w 0x20c0c2812a80a3 0x4dc461809f0426 0x194c32885210872 0x40400184d10a1e))) (q (q (w 0x1861cd80370c7e 0x170404480230a11 0x2f432985210872 0x170432940238006) (w 0x195c01180610132 0x186017801b0016 0x19441ee8413008d 0x18dc2c880030c9e)) (q (w 0xe6c34984d10eee 0x184017801b0016 0x7c32a401b8066 0xabc0d6882a808f) (w 0x1f5c026828702ce 0x18cc12685e50c72 0x6d441b812f0bfe 0x19440d5846900ba)))))) (q (q (q (q (q (w 0x92406784d10736 0xbc02888bd081e 0x68a026c00b0036 0x13420e807d00d6) (w 0xe6c32b803700a2 0xbc268801b0016 0x9d201bc02f0d26 0x1344006804d819e)) (q (w 0xdc27a852b005e 0x176287801b0912 0x19ec2eb840d0ee9 0x13426a84e70372) (w 0x1344244839b0132 0x13d4295805d0006 0x1224005850f006e 0x1934019802f0036))) (q (q (w 0x57c01088488017 0xc03685250626 0x207414883868037 0xc4c083888504d2) (w 0x106433840218006 0xce04280a6805f 0xde20884bd018d 0x13600580090c95)) (q (w 0x2bc1c880c50575 0x17629283890126 0x43429280db0479 0x15ac2bc81bf00ce) (w 0x84c111821500a6 0x37c00387190fca 0x1b4430c85910b46 0x194c02e863f0c1a)))) (q (q (q (w 0x14432b84bd09ca 0xee400d40078016 0x2c32980070c82 0x1e00180450cae) (w 0x8540d780490add 0x92438c84250446 0x6e27286190b22 0x4c256844301d5)) (q (w 0x6b413885590232 0xc6431f84250036 0x9240c3863901a6 0x183c2ec86190b46) (w 0x149425e841f09ca 0x187431c40138016 0x194415d863f00ca 0x1a406d85470406))) (q (q (w 0x149430c85a30492 0x4c320800b0772 0x107c27286530c92 0x13402884bd000e) (w 0x192c12e864b0cae 0x7401b854e800f 0x16843f082e1074a 0x176412785ed0786)) (q (w 0x168c2f8860d0da2 0x183c36281050c32 0x14427484bd09ca 0x3c01480ac8027) (w 0x3940aa81510e7e 0x13c09981af0262 0x92400a8777003a 0x18642b485910b46))))) (q (q (q (q (w 0x13a430786c5020a 0x139430686d1000e 0x3e02884bd083e 0x4cc0f980370049) (w 0x18642c8801301ca 0x183c36281050bb2 0x1b443bb824909d2 0x14425e84e50c1a)) (q (w 0x5613c803e8027 0x4c320815f0041 0x192c0058777072a 0x5430686d10ca6) (w 0x12f4272860f0d8a 0x974026800700a2 0xc32580450c96 0x1c007864a800f))) (q (q (w 0x1e08d864b04ba 0x2a007c0bd0c25 0xcc324401580ae 0x94a00dc00b069a) (w 0x53c0cd801d819a 0xfc11383710c46 0x1b440be801b0c7e 0xe842d186c50bc2)) (q (w 0x1864307860d0c82 0x12f427280130b42 0x35c323824900a2 0x4e003801f09d2) (w 0x10ac149815b0f61 0xcac01580b706ae 0x2c1a686490026 0x19a2009c003000e)))) (q (q (q (w 0x1902010c33902ba 0x1b4400f86290036 0x15da00dc4e50c1a 0x9243bb8623003a) (w 0x89c0bd83710c1e 0x183436886190b46 0x18fc01f805909ca 0x7c27481050036)) (q (w 0x12f4272860f0d8a 0x127a00dc00700a2 0xa5423d842b02b2 0x2dc01c809d06ae) (w 0x13d4189802b010e 0xd3400f86490656 0x4c00d8003081a 0x4e32a80070016))) (q (q (w 0x12a00dc01f000d 0x18343688777074e 0x14425e841f09ca 0x760428647000e) (w 0x18fc017822702e9 0x18642d1801d0c8e 0x1834368860f0d8a 0x14425e841f09ca)) (q (w 0x4c00d8011000e 0x1954003834d0c92 0x184a00ac0150027 0x119c05d401b8046) (w 0x6c32b818909d2 0x26432884130dea 0x1443db83130872 0x2c009852709a2)))))))) (q (q (q (q (q (w 0x17da00dc003002a 0xad405d803108ce 0xec209809b09d2 0x264324865104e6) (w 0x143c3db83130872 0x1344003833900a2 0x5400580130a4e 0x1e329801b0006)) (q (w 0x9c001868709c9 0x1c34a86a3082a 0x9c32540138006 0x1954003840f095e) (w 0x13437886470026 0x242009c3fd0b9e 0x4a00ac5310aa6 0x409f401b803e))) (q (q (w 0x1fbc1f28015096a 0x16442ec86c50586 0x186430784710aee 0xf0c2d08217044a) (w 0x106c29d807109ca 0x12ec2748013088a 0x92400d80070086 0x1e8c02a400180a2)) (q (w 0x18042bf826b042e 0x11c41ca83a10b46 0x168430c86150416 0x108443c81b90786) (w 0x4c00582490002 0x13d400384890a52 0x628784e30036 0x1b4404280a70041)))) (q (q (q (w 0x1394038860d0cbe 0x438d85d70166 0x12ec00983390016 0x6c27a80070912) (w 0x1952000c0110006 0xfbc32a4015819e 0x560058001002a 0xf9c2df80170009)) (q (w 0x176417f845702c2 0x18c40de880b0b22 0x217411c80e90c6e 0x13a400583c70492) (w 0x11a403c84450986 0x1c2d8828b07ba 0x14432380058026 0x195200ac0150cae))) (q (q (w 0x103c00a40018002 0x1440038001117a 0x162078004802b 0x1c268800d0131) (w 0x195c274805a801b 0x4268800d07de 0x5420e800b0912 0x1922005c051000e)) (q (w 0x1942006c0130076 0x340038051000a 0x4005864709a2 0x1426a8000800b) (w 0x192a002c6590003 0x11c003c00509b2 0xeec0b086528017 0xe0c19b865904de))))) (q (q (q (q (w 0x146c39b864d0576 0xd3400c8085069e 0x183c2ec800b0002 0x1c0288411095e) (w 0x91c039863e801b 0x13ac1b885708027 0x210c30580f1002e 0x8fc329844502de)) (q (w 0x18fc1df822701aa 0x13d400986590c82 0x1b142ec834d0986 0x12bc30685e10c1e) (w 0x193400080030822 0x64005800d069e 0x40288007069a 0x2e00886550c8e))) (q (q (w 0x1400584d70ca1 0x2c26780048017 0x193401e80068017 0x2a2006c005099e) (w 0x2c11382830d76 0x147c323802d0c7e 0x139430c85a3008e 0x192c32784bd083e)) (q (w 0x2c26786550012 0x1432984db0006 0x1a7a004c649001a 0x1f2c20e841709a2) (w 0x1a009c0030016 0x218c0f7401580be 0x225c00780970596 0x3e001851d0702)))) (q (q (q (w 0x15f413782f50081 0x193c323844502c2 0x183c30a85d90c02 0x4c007865710f2) (w 0x138c24483fb03d2 0x4400180010016 0x3e0068009000a 0x115413281130c21)) (q (w 0x1904046863f044e 0x7e401a85b705b6 0x18043278647088a 0x18542d186c5000e) (w 0x4c43c86190c1e 0x543c086570372 0x4400180010016 0x14007800d0012))) (q (w 0xc1b480048007 0x1952001c3250c92 0x222c001800504a2 0x2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h32 h44 h64 h76 h100 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2752634 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1429,Z2613,Z3829⟩,⟨Z459,Z1755,Z2842,Z4063⟩,⟨(R u32 Z793 32),(R u100 Z2042 100),(R Z3184 u64 64),(R u32 Z793 32)⟩,⟨(R u21 Z1083 21),Z2367,Z3568,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1513 32),Z2665,Z3874⟩,⟨Z524,(R Z1817 u97 97),Z2909,Z4144⟩,⟨(R Z906 u17 17),(R u57 Z2080 57),Z3301,(R Z906 u17 17)⟩,⟨(R u21 Z1143 21),Z2394,Z3618,(R u21 Z1143 21)⟩⟩,⟨⟨Z141,(R u32 Z1556 32),Z2695,(R (R Z3919 u12 12) u76 76)⟩,⟨Z645,(R u37 Z1908 37),(R u57 Z2950 57),Z645⟩,⟨(R Z962 u17 17),Z2181,Z3339,(R Z962 u17 17)⟩,⟨Z1215,Z2421,Z3708,Z1215⟩⟩,⟨⟨Z333,(R u32 Z1608 32),(R Z2802 u117 117),Z3953⟩,⟨Z728,(R u37 Z1972 37),(R u123 (R u121 Z3041 121) 123),Z728⟩,⟨Z1032,Z2333,Z3508,Z1032⟩,⟨Z1325,Z2554,Z3784,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1446 u76 76) u96 96),(R Z2619 u59 59),Z3841⟩,⟨Z478,Z1782,Z2859,Z4117⟩,⟨Z812,Z2047,(R (R Z3207 u122 122) u125 125),Z812⟩,⟨(R u85 Z1106 85),Z2371,Z3574,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1518,(R u100 Z2676 100),Z3878⟩,⟨Z531,(R (R u100 Z1865 100) u108 108),(R u57 Z2916 57),Z4150⟩,⟨(R Z930 u81 81),(R u44 Z2132 44),(R Z3312 u96 96),(R Z930 u81 81)⟩,⟨(R u85 Z1156 85),Z2400,Z3635,(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u32 Z1560 32),Z2766,(R (R Z3929 u12 12) u76 76)⟩,⟨(R Z665 u69 69),(R u101 Z1933 101),(R u57 Z2954 57),(R Z665 u69 69)⟩,⟨(R Z988 u81 81),(R (R Z2218 u105 105) u108 108),Z3412,(R Z988 u81 81)⟩,⟨(R u57 Z1239 57),Z2439,Z3726,(R u57 Z1239 57)⟩⟩,⟨⟨Z369,(R (R u32 Z1630 32) u64 64),Z2811,Z3965⟩,⟨Z740,(R u101 Z1987 101),(R u57 Z3106 57),Z740⟩,⟨(R u21 Z1044 21),Z2344,Z3515,(R u21 Z1044 21)⟩,⟨(R (R Z1337 u89 89) u122 122),Z2564,Z3792,(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1481 85),Z2649,Z3860⟩,⟨Z492,(R u100 Z1796 100),(R Z2883 u64 64),Z4123⟩,⟨Z894,Z2051,(R (R Z3232 u59 59) u64 64),Z894⟩,⟨(R u85 Z1110 85),Z2375,Z3579,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1536,Z2686,Z3882⟩,⟨Z551,(R (R u100 Z1870 100) u108 108),(R u57 Z2925 57),Z4162⟩,⟨Z941,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3319,Z941⟩,⟨(R u32 Z1190 32),Z2409,Z3645,(R u32 Z1190 32)⟩⟩,⟨⟨Z258,Z1565,Z2771,(R (R Z3933 u12 12) u76 76)⟩,⟨Z683,(R u101 Z1938 101),(R u123 (R u121 Z3027 121) 123),Z683⟩,⟨(R Z1011 u28 28),(R u44 Z2235 44),Z3460,(R Z1011 u28 28)⟩,⟨(R u57 Z1251 57),(R Z2482 u108 108),Z3756,(R u57 Z1251 57)⟩⟩,⟨⟨Z404,Z1732,Z2815,Z4027⟩,⟨Z751,(R u101 Z1998 101),(R u57 Z3118 57),Z751⟩,⟨(R u85 Z1066 85),Z2349,Z3522,(R u85 Z1066 85)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2586,Z3816,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1507,Z2656,Z3864⟩,⟨Z504,(R u100 Z1800 100),Z2903,Z4129⟩,⟨Z899,Z2057,(R Z3237 u59 59),Z899⟩,⟨(R u21 Z1133 21),Z2387,Z3614,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1546,(R u100 Z2690 100),(R (R Z3895 u12 12) u76 76)⟩,⟨(R Z559 u76 76),(R u101 Z1895 101),(R (R u57 Z2929 57) u59 59),Z4167⟩,⟨Z954,Z2170,Z3327,Z954⟩,⟨(R u32 Z1200 32),Z2415,Z3665,(R u32 Z1200 32)⟩⟩,⟨⟨Z288,Z1572,Z2790,(R (R Z3939 u12 12) u76 76)⟩,⟨Z698,(R u37 Z1960 37),(R u123 (R u121 Z3037 121) 123),Z698⟩,⟨Z1016,(R u101 Z2304 101),Z3495,Z1016⟩,⟨(R Z1310 u28 28),(R Z2486 u108 108),Z3776,(R Z1310 u28 28)⟩⟩,⟨⟨(R u65 Z434 65),(R u100 Z1750 100),(R Z2832 u53 53),Z4057⟩,⟨(R u32 Z780 32),Z2025,(R Z3179 u64 64),(R u32 Z780 32)⟩,⟨(R u21 Z1078 21),Z2361,Z3546,(R u21 Z1078 21)⟩,⟨(R Z1367 u59 59),(R (R Z2591 u113 113) u122 122),Z3821,(R Z1367 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1435,(R Z2615 u59 59),Z3830⟩,⟨Z465,Z1758,(R Z2854 u117 117),Z4064⟩,⟨(R u32 Z797 32),(R u100 Z2043 100),Z3204,(R u32 Z797 32)⟩,⟨(R u21 Z1085 21),Z2368,Z3569,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1514 32),(R Z2668 u36 36),Z3875⟩,⟨Z528,(R u100 Z1845 100),Z2910,Z4145⟩,⟨Z923,(R u57 Z2083 57),Z3302,Z923⟩,⟨(R u21 Z1144 21),Z2395,Z3619,(R u21 Z1144 21)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u32 Z1557 32),Z2753,(R (R Z3922 u12 12) u76 76)⟩,⟨Z648,(R u37 Z1910 37),(R u57 Z2951 57),Z648⟩,⟨Z968,Z2188,Z3341,Z968⟩,⟨Z1218,Z2424,Z3716,Z1218⟩⟩,⟨⟨Z334,(R u32 (R Z1627 u28 28) 32),(R Z2803 u117 117),Z3954⟩,⟨Z730,(R u37 Z1974 37),Z3052,Z730⟩,⟨Z1037,Z2335,Z3509,Z1037⟩,⟨Z1326,Z2560,Z3786,Z1326⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1449 21),(R Z2643 u113 113),Z3854⟩,⟨Z479,Z1785,Z2863,Z4120⟩,⟨Z818,(R u100 Z2048 100),(R (R Z3209 u122 122) u125 125),Z818⟩,⟨(R u85 Z1107 85),Z2372,Z3575,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1519,(R u100 Z2679 100),Z3879⟩,⟨Z532,(R (R u100 Z1866 100) u108 108),(R u57 Z2918 57),Z4151⟩,⟨(R Z932 u81 81),(R u44 Z2133 44),(R Z3314 u96 96),(R Z932 u81 81)⟩,⟨(R u85 Z1159 85),Z2401,Z3639,(R u85 Z1159 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u32 Z1561 32),Z2767,(R (R Z3930 u12 12) u76 76)⟩,⟨Z671,(R u101 Z1934 101),(R u57 Z2955 57),Z671⟩,⟨Z989,(R u44 Z2224 44),Z3424,Z989⟩,⟨(R u57 Z1242 57),(R u44 Z2448 44),Z3727,(R u57 Z1242 57)⟩⟩,⟨⟨Z401,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2812,Z3974⟩,⟨Z747,(R u101 Z1995 101),(R u57 Z3111 57),Z747⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2345,Z3517,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1338 u89 89) u122 122),Z2565,Z3793,(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1500,Z2651,Z3861⟩,⟨Z495,(R u100 Z1797 100),(R Z2884 u64 64),Z4124⟩,⟨Z896,(R u100 Z2054 100),(R (R Z3233 u59 59) u64 64),Z896⟩,⟨(R u85 Z1111 85),Z2379,Z3591,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1543,(R u100 Z2687 100),Z3883⟩,⟨Z555,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2926 57),Z4164⟩,⟨Z943,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3321,Z943⟩,⟨(R u32 Z1193 32),Z2411,Z3651,(R u32 Z1193 32)⟩⟩,⟨⟨Z261,Z1566,(R Z2776 u53 53),(R (R Z3936 u12 12) u76 76)⟩,⟨Z684,(R u101 Z1939 101),(R u123 (R u121 Z3028 121) 123),Z684⟩,⟨(R Z1013 u28 28),(R u44 (R (R Z2247 u12 12) u36 36) 44),Z3488,(R Z1013 u28 28)⟩,⟨Z1288,(R Z2483 u108 108),Z3759,Z1288⟩⟩,⟨⟨Z405,(R (R Z1734 u33 33) u36 36),Z2823,Z4030⟩,⟨Z776,Z2009,(R u57 Z3124 57),Z776⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2356,Z3524,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z2588 u113 113) u122 122),Z3817,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1510,Z2658,Z3866⟩,⟨Z505,(R u100 Z1801 100),Z2906,Z4130⟩,⟨Z901,(R u57 Z2067 57),(R Z3261 u125 125),Z901⟩,⟨(R u21 Z1140 21),Z2388,Z3615,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1547 u96 96),Z2691,Z3907⟩,⟨Z621,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2947 57),Z621⟩,⟨Z956,(R u44 Z2175 44),Z3328,Z956⟩,⟨Z1201,Z2416,Z3668,Z1201⟩⟩,⟨⟨(R Z298 u69 69),Z1579,Z2791,Z3940⟩,⟨Z700,(R u37 Z1961 37),(R u123 (R u121 Z3038 121) 123),Z700⟩,⟨Z1023,(R (R Z2325 u105 105) u125 125),Z3500,Z1023⟩,⟨(R Z1311 u28 28),(R Z2487 u108 108),Z3778,(R Z1311 u28 28)⟩⟩,⟨⟨(R u65 Z437 65),(R u100 Z1752 100),Z2838,Z4058⟩,⟨(R u32 Z785 32),Z2026,(R Z3180 u64 64),(R u32 Z785 32)⟩,⟨(R u21 Z1079 21),Z2362,Z3563,(R u21 Z1079 21)⟩,⟨(R Z1388 u89 89),Z2594,Z3823,(R Z1388 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1441 u76 76) u96 96),(R Z2616 u59 59),Z3832⟩,⟨Z469,(R Z1763 u97 97),(R Z2856 u117 117),Z4115⟩,⟨Z805,(R u100 Z2044 100),(R (R Z3205 u122 122) u125 125),Z805⟩,⟨(R u85 Z1103 85),Z2369,Z3570,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1515 32),(R Z2672 u36 36),Z3876⟩,⟨Z529,(R u100 Z1850 100),Z2911,Z4146⟩,⟨Z924,Z2117,Z3304,Z924⟩,⟨(R u21 Z1145 21),Z2398,Z3620,(R u21 Z1145 21)⟩⟩,⟨⟨(R u100 Z174 100),(R u32 Z1558 32),Z2764,(R (R Z3923 u12 12) u76 76)⟩,⟨Z657,(R u37 Z1911 37),(R u57 Z2952 57),Z657⟩,⟨Z970,(R Z2196 u59 59),Z3351,Z970⟩,⟨Z1221,Z2426,Z3722,Z1221⟩⟩,⟨⟨Z335,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2804 u117 117),Z3960⟩,⟨Z731,(R u101 Z1985 101),(R (R (R Z3074 u28 28) u59 59) u64 64),Z731⟩,⟨Z1038,Z2339,Z3510,Z1038⟩,⟨Z1328,Z2562,Z3787,Z1328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1461 21),Z2647,Z3858⟩,⟨(R Z481 u12 12),(R (R Z1787 u33 33) u36 36),(R Z2880 u64 64),Z4121⟩,⟨(R (R Z824 u76 76) u96 96),(R u100 Z2049 100),(R Z3210 u122 122),(R (R Z824 u76 76) u96 96)⟩,⟨(R u85 Z1108 85),Z2373,Z3577,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z99 1),Z1532,(R u100 Z2683 100),Z3880⟩,⟨(R Z534 u12 12),(R (R u100 Z1868 100) u108 108),(R u57 Z2923 57),Z4152⟩,⟨(R Z934 u81 81),Z2142,Z3317,(R Z934 u81 81)⟩,⟨Z1182,Z2402,Z3641,Z1182⟩⟩,⟨⟨(R u100 Z186 100),(R u32 Z1562 32),Z2768,(R (R Z3931 u12 12) u76 76)⟩,⟨Z675,(R u101 Z1936 101),(R u57 Z2956 57),Z675⟩,⟨Z990,(R u44 Z2226 44),Z3441,Z990⟩,⟨(R u57 Z1245 57),(R Z2459 u64 64),Z3729,(R u57 Z1245 57)⟩⟩,⟨⟨Z402,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2813,Z3980⟩,⟨Z748,(R u101 Z1996 101),(R u57 Z3112 57),Z748⟩,⟨(R u85 Z1060 85),Z2346,Z3519,(R u85 Z1060 85)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2567,Z3797,(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1503 32),Z2652,Z3862⟩,⟨Z502,(R u100 Z1798 100),(R Z2885 u64 64),Z4125⟩,⟨Z897,(R u100 Z2055 100),(R (R Z3234 u59 59) u64 64),Z897⟩,⟨(R u21 Z1130 21),Z2382,Z3596,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1544,Z2688,Z3884⟩,⟨Z556,(R u101 Z1889 101),(R u57 Z2927 57),Z4165⟩,⟨Z944,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3322,Z944⟩,⟨(R u32 Z1197 32),Z2412,Z3661,(R u32 Z1197 32)⟩⟩,⟨⟨Z262,Z1569,(R Z2777 u53 53),(R (R Z3937 u12 12) u76 76)⟩,⟨Z694,Z1958,(R u123 (R u121 Z3029 121) 123),Z694⟩,⟨(R Z1014 u28 28),Z2276,Z3489,(R Z1014 u28 28)⟩,⟨Z1296,(R Z2484 u108 108),Z3762,Z1296⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1735 u33 33) u36 36),Z2824,Z4054⟩,⟨Z777,Z2011,Z3158,Z777⟩,⟨Z1076,Z2358,Z3525,Z1076⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R Z2589 u113 113) u122 122),Z3818,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1511 32),Z2660,Z3868⟩,⟨(R Z506 u76 76),Z1808,Z2907,Z4132⟩,⟨Z903,(R u57 Z2070 57),Z3293,Z903⟩,⟨(R u21 Z1141 21),Z2390,Z3616,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1553,(R u100 Z2692 100),Z3908⟩,⟨Z622,(R u37 Z1906 37),(R u57 Z2948 57),Z622⟩,⟨(R Z957 u17 17),(R u44 Z2177 44),Z3331,(R Z957 u17 17)⟩,⟨(R u32 Z1202 32),Z2417,Z3670,(R u32 Z1202 32)⟩⟩,⟨⟨(R Z323 u5 5),Z1591,Z2793,Z3944⟩,⟨Z709,(R u37 Z1969 37),(R u123 (R u121 Z3039 121) 123),Z709⟩,⟨Z1026,Z2329,Z3501,Z1026⟩,⟨(R Z1312 u28 28),(R u57 Z2490 57),Z3780,(R Z1312 u28 28)⟩⟩,⟨⟨(R u65 Z443 65),(R u100 Z1753 100),Z2839,Z4061⟩,⟨(R u32 Z787 32),Z2031,(R Z3181 u64 64),(R u32 Z787 32)⟩,⟨(R u21 Z1080 21),Z2365,Z3564,(R u21 Z1080 21)⟩,⟨Z1422,Z2601,Z3825,Z1422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1445 u76 76) u96 96),(R Z2618 u59 59),Z3835⟩,⟨Z476,Z1765,(R Z2858 u117 117),Z4116⟩,⟨Z807,Z2045,(R (R Z3206 u122 122) u125 125),Z807⟩,⟨(R u85 Z1105 85),Z2370,Z3572,(R u85 Z1105 85)⟩⟩,⟨⟨Z88,(R u32 Z1516 32),(R Z2673 u36 36),Z3877⟩,⟨Z530,(R u100 Z1851 100),(R u57 Z2915 57),Z4147⟩,⟨Z929,(R u44 Z2130 44),Z3307,Z929⟩,⟨Z1154,Z2399,Z3632,Z1154⟩⟩,⟨⟨(R u100 Z177 100),(R u32 Z1559 32),Z2765,(R (R Z3924 u12 12) u76 76)⟩,⟨Z660,(R u37 Z1913 37),(R u57 Z2953 57),Z660⟩,⟨Z972,(R u123 Z2215 123),Z3385,Z972⟩,⟨Z1227,Z2435,Z3725,Z1227⟩⟩,⟨⟨Z353,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2806,Z3963⟩,⟨Z734,(R u101 Z1986 101),(R (R Z3104 u108 108) u122 122),Z734⟩,⟨Z1040,Z2343,Z3512,Z1040⟩,⟨(R (R Z1336 u89 89) u122 122),Z2563,Z3789,(R (R Z1336 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1470,Z2648,Z3859⟩,⟨Z491,(R (R Z1788 u33 33) u36 36),(R Z2881 u64 64),Z4122⟩,⟨Z883,(R u100 Z2050 100),Z3211,Z883⟩,⟨(R u85 Z1109 85),Z2374,Z3578,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z101 1),Z1533,(R u100 Z2685 100),Z3881⟩,⟨Z550,(R (R u100 Z1869 100) u108 108),(R u57 Z2924 57),Z4153⟩,⟨Z936,Z2161,Z3318,Z936⟩,⟨(R u32 Z1187 32),Z2406,Z3644,(R u32 Z1187 32)⟩⟩,⟨⟨(R Z188 u76 76),(R u32 Z1563 32),Z2770,(R (R Z3932 u12 12) u76 76)⟩,⟨Z678,(R u101 Z1937 101),(R u123 (R u121 Z3026 121) 123),Z678⟩,⟨Z993,(R u44 Z2229 44),Z3456,Z993⟩,⟨(R u57 Z1248 57),Z2465,Z3752,(R u57 Z1248 57)⟩⟩,⟨⟨Z403,Z1712,Z2814,Z4026⟩,⟨Z749,(R u101 Z1997 101),(R u57 Z3117 57),Z749⟩,⟨(R u85 Z1062 85),Z2348,Z3521,(R u85 Z1062 85)⟩,⟨Z1341,Z2579,Z3810,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1504 32),Z2654,Z3863⟩,⟨Z503,(R u100 Z1799 100),Z2899,Z4126⟩,⟨Z898,(R u100 Z2056 100),(R (R Z3236 u59 59) u64 64),Z898⟩,⟨(R u21 Z1131 21),Z2385,Z3610,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1545,(R u100 Z2689 100),Z3886⟩,⟨Z557,(R u101 Z1891 101),(R u57 Z2928 57),Z4166⟩,⟨Z945,(R (R Z2169 u108 108) u122 122),Z3325,Z945⟩,⟨(R u32 Z1199 32),Z2413,Z3663,(R u32 Z1199 32)⟩⟩,⟨⟨Z284,Z1571,(R Z2778 u53 53),(R (R Z3938 u12 12) u76 76)⟩,⟨Z697,(R u37 Z1959 37),(R u123 (R u121 Z3036 121) 123),Z697⟩,⟨(R Z1015 u28 28),(R u37 Z2278 37),Z3491,(R Z1015 u28 28)⟩,⟨(R Z1309 u28 28),Z2485,Z3763,(R Z1309 u28 28)⟩⟩,⟨⟨(R u1 Z411 1),(R u100 Z1749 100),(R Z2829 u53 53),Z4055⟩,⟨Z779,Z2019,Z3178,Z779⟩,⟨(R u21 Z1077 21),Z2359,Z3540,(R u21 Z1077 21)⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z2590 u113 113),Z3820,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 Z1512 32),Z2662,Z3873⟩,⟨Z512,Z1809,Z2908,Z4141⟩,⟨(R Z904 u17 17),(R u57 Z2074 57),Z3298,(R Z904 u17 17)⟩,⟨(R u21 Z1142 21),Z2392,Z3617,(R u21 Z1142 21)⟩⟩,⟨⟨Z139,(R u32 Z1554 32),(R u100 Z2693 100),(R (R Z3918 u12 12) u76 76)⟩,⟨(R Z643 u5 5),(R u37 Z1907 37),(R u57 Z2949 57),(R Z643 u5 5)⟩,⟨(R Z959 u17 17),(R u44 Z2179 44),Z3337,(R Z959 u17 17)⟩,⟨Z1205,Z2418,Z3690,Z1205⟩⟩,⟨⟨Z331,Z1596,Z2797,Z3945⟩,⟨Z724,(R u37 Z1970 37),(R u123 (R u121 Z3040 121) 123),Z724⟩,⟨Z1029,Z2332,Z3505,Z1029⟩,⟨(R Z1314 u28 28),Z2541,Z3783,(R Z1314 u28 28)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u100 Z1754 100),Z2840,Z4062⟩,⟨(R u32 Z791 32),(R Z2033 u36 36),(R Z3182 u64 64),(R u32 Z791 32)⟩,⟨(R u21 Z1081 21),Z2366,Z3566,(R u21 Z1081 21)⟩,⟨Z1424,Z2610,Z3826,Z1424⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
