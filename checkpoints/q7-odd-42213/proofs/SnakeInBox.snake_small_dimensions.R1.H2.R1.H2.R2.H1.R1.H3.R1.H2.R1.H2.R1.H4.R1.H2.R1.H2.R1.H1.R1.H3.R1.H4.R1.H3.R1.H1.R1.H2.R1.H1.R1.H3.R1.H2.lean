import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2711946 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13423018056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064430754) (lf 5839151123) (lf 9372026984762365821102)) (node (node (lf 7379454313395251101828) (lf 15435874339) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 94905178124558541550665754) (lf 14832853147) (lf 1153060608667254972)) (node (node (lf 87421443301511) (lf 117661166649416) (lf 87421443301511) (lf 87421443301511)) (lf 125908377182341) (lf 140202833862815) (lf 3309867)) (node (lf 6509830175) (lf 15906513101) (lf 62129454243913) (lf 3359079))) (node (node (node (lf 9463472261) (lf 10469531676) (lf 9463472261) (lf 9463472261)) (lf 1433647) (lf 120960574849172) (lf 8892402629997261095088)) (node (node (lf 113811198713999) (lf 14228455508) (lf 113811198713999) (lf 113811198713999)) (lf 139100905971885) (lf 51132995575837) (lf 141304224751841)) (node (node (lf 972865490711134344) (lf 131955623329876) (lf 972865490711134344) (lf 972865490711134344)) (lf 127008023060679) (lf 123710025212065) (lf 3227975)) (node (lf 1335331) (lf 7449862223) (lf 136905372803241) (lf 3506545))) (node (node (node (lf 9597689991) (lf 11275583518) (lf 9597689991) (lf 9597689991)) (lf 3288719377) (lf 53332287348809) (lf 8389566549)) (node (node (lf 1812111379) (lf 15302295652) (lf 1812111379) (lf 1812111379)) (lf 139650796044446) (lf 139103053717709) (lf 3416479)) (node (node (lf 33537051025429) (lf 15772418144) (lf 33537051025429) (lf 33537051025429)) (lf 99135754491495030974873608) (lf 106993846205060452603936802) (lf 3391829)) (node (lf 8412490009117514285188) (lf 53331750395977) (lf 68727060930605) (lf 3539325))) (node (node (node (lf 92918464454791) (lf 1376419) (lf 92918464454791) (lf 92918464454791)) (lf 12617949332) (lf 119311307448473) (lf 8523833435)) (node (node (lf 99516339658901) (lf 15301640259) (lf 99516339658901) (lf 99516339658901)) (lf 1614019) (lf 53332689936415) (lf 3522845)) (node (node (lf 1302559) (lf 138553901154406) (lf 1302559) (lf 1302559)) (lf 1794253) (lf 127558718357668) (lf 3318163)) (node (lf 128104447385737) (lf 114912724066449) (lf 62129856897071) (lf 109960827043856)))) (node (node (node (node (lf 1597573) (lf 15302066276) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 102762974726248130400632900) (lf 62129856716849)) (node (node (lf 86321394720901) (lf 16107044899) (lf 86321394720901) (lf 86321394720901)) (lf 104466222637210) (lf 68725987057755) (lf 1720444884831944766)) (node (node (lf 118208171532423) (lf 13422649416) (lf 118208171532423) (lf 118208171532423)) (lf 1630279) (lf 9371954918371161194702) (lf 3506487)) (node (lf 10625756950164884652048) (lf 13758931085) (lf 128108608659625) (lf 3506535))) (node (node (node (lf 10000375941) (lf 117658213859356) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 48934106488855) (lf 1007733)) (node (node (lf 927837190414786694) (lf 15436415078) (lf 927837190414786694) (lf 927837190414786694)) (lf 8523341883) (lf 123709890978005) (lf 1157564759124410592)) (node (node (lf 50029859676187) (lf 123159664394326) (lf 50029859676187) (lf 50029859676187)) (lf 8486466157489772093634) (lf 123710025113761) (lf 3424585)) (node (lf 811043) (lf 14966989007) (lf 8855486620552901755048) (lf 3424627))) (node (node (node (lf 10134610055) (lf 109961766567966) (lf 10134610055) (lf 10134610055)) (lf 7583703057) (lf 136903762043093) (lf 2040023)) (node (node (lf 10403111059) (lf 16107602032) (lf 10403111059) (lf 10403111059)) (lf 4228358177) (lf 9298167940976811344076) (lf 3383707)) (node (node (lf 51129505521685) (lf 139653010145376) (lf 51129505521685) (lf 51129505521685)) (lf 114912455614601) (lf 59930430971973) (lf 3539285)) (node (lf 6912532487) (lf 62128917192777) (lf 110016824881924623630434348) (lf 3441023))) (node (node (node (lf 110512261111943) (lf 1335363) (lf 110512261111943) (lf 110512261111943)) (lf 417831) (lf 136904298930329) (lf 14020088513050675347516)) (node (node (lf 117110136316053) (lf 1925187) (lf 117110136316053) (lf 117110136316053)) (lf 55530505183301) (lf 69825364418639) (lf 3490079)) (node (node (lf 105014166282391) (lf 2031723) (lf 105014166282391) (lf 105014166282391)) (lf 1925327) (lf 57731273482279) (lf 3473761)) (node (lf 1044931881915957384) (lf 132506252353737) (lf 69826438291503) (lf 125353990062096)))) (node (node (node (node (lf 1335443) (lf 16107372656) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 102762974726246480931749908) (lf 13577312605488242360368)) (node (node (lf 1171471) (lf 16912449571) (lf 1171471) (lf 1171471)) (lf 68723570860061) (lf 68725718605853) (lf 1153061708313116862)) (node (node (lf 963857191810515078) (lf 138551887888456) (lf 963857191810515078) (lf 963857191810515078)) (lf 47833655336967) (lf 53332287299617) (lf 3375425)) (node (lf 123705863954585) (lf 1695823) (lf 128108608430249) (lf 3211631))) (node (node (node (lf 13221666949) (lf 10469859356) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 12617969311018801217558) (lf 1007715)) (node (node (lf 6493974569610265067656) (lf 16912810108) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8523341855) (lf 121510733455517) (lf 3162371)) (node (node (lf 87421711769747) (lf 15772336214) (lf 87421711769747) (lf 87421711769747)) (lf 1646665) (lf 141302345375905) (lf 3195211)) (node (lf 1315075282931302404) (lf 16040714439) (lf 1007723) (lf 3187075))) (node (node (node (lf 13356032135) (lf 125354929586206) (lf 13356032135) (lf 13356032135)) (lf 97318390276241) (lf 123709622509721) (lf 139654621610198)) (node (node (lf 46731190509573) (lf 13422362691) (lf 46731190509573) (lf 46731190509573)) (lf 499745) (lf 9298167940976408625308) (lf 3522833)) (node (node (lf 85837127663781805736230924) (lf 131956697071716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 7969930299079227113608) (lf 107598678058756990325784612) (lf 3473751)) (node (lf 127004935774343) (lf 101553901283135817486237712) (lf 139104396091565) (lf 10201726992))) (node (node (node (lf 92919001325701) (lf 14227767331) (lf 92919001325701) (lf 92919001325701)) (lf 319511) (lf 1794139) (lf 14020088509751603462204)) (node (node (lf 7822122132367603810436) (lf 16107724912) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 55531042086981) (lf 105785658228184424664121374) (lf 3227941)) (node (node (lf 8191210140627843104910) (lf 17046683755) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 5436448837) (lf 13208337187768711561254) (lf 3228003)) (node (lf 1433773) (lf 8855446076609906966728) (lf 132507192058063) (lf 139647641436176)))) (node (node (node (node (lf 2483101701) (lf 86871887822876) (lf 2483101701) (lf 2483101701)) (lf 15906218149) (lf 121510330671253) (lf 141303419314353)) (node (node (lf 87420906365063) (lf 1474728) (lf 87420906365063) (lf 87420906365063)) (lf 68723570745373) (lf 68725987057741) (lf 141304358969585)) (node (node (lf 720660063086346376) (lf 125358553464916) (lf 720660063086346376) (lf 720660063086346376)) (lf 98531217785703672605851654) (lf 12986944728738600452128) (lf 3506497)) (node (lf 123705863938193) (lf 5436465167) (lf 136904835899593) (lf 3408241))) (node (node (node (lf 4764803079) (lf 138548935098396) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 999917878962077846) (lf 811059)) (node (node (lf 7674638256168252850312) (lf 13423247432) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8523341855) (lf 123709890928797) (lf 3252619)) (node (node (lf 120409073901723) (lf 139652339056726) (lf 120409073901723) (lf 120409073901723)) (lf 57729796874311) (lf 9445746397716005126304) (lf 3342667)) (node (lf 125906229469349) (lf 1712209) (lf 68727060930661) (lf 3416479))) (node (node (node (lf 40133315338245) (lf 16644292638) (lf 40133315338245) (lf 40133315338245)) (lf 483379) (lf 123709622493385) (lf 140754200363224)) (node (node (lf 117108257235091) (lf 14362001475) (lf 117108257235091) (lf 117108257235091)) (lf 565315) (lf 53332690001999) (lf 3293467)) (node (node (lf 121508719763613) (lf 15435915366) (lf 121508719763613) (lf 121508719763613)) (lf 8560262142083443753096) (lf 130307766132901) (lf 3440987)) (node (lf 92919941079177) (lf 132506252353743) (lf 9298226494919463764140) (lf 11275468816))) (node (node (node (lf 110511187435657) (lf 15033172003) (lf 110511187435657) (lf 110511187435657)) (lf 1396149972701069334) (lf 8255168603) (lf 140754468831452)) (node (node (lf 5838725143) (lf 16913031292) (lf 5838725143) (lf 5838725143)) (lf 125908377215173) (lf 123710025162959) (lf 3326247)) (node (node (lf 18144022470673) (lf 139654083887216) (lf 18144022470673) (lf 18144022470673)) (lf 7315628109) (lf 1071984270166769830) (lf 3424613)) (node (lf 1532079) (lf 5839167571) (lf 132507191861423) (lf 1376408))))) (node (node (node (node (node (lf 1106053) (lf 14228324436) (lf 1106053) (lf 1106053)) (lf 3288703013) (lf 1744981) (lf 9372022478413690945710)) (node (node (lf 15944059559941) (lf 15436374118) (lf 15944059559941) (lf 15944059559941)) (lf 12819341499) (lf 122060556427418) (lf 2089087)) (node (node (lf 118208171548823) (lf 123158724870216) (lf 118208171548823) (lf 118208171548823)) (lf 7822338331541218279556) (lf 122610245099679) (lf 3326251)) (node (lf 2214830097) (lf 14027432077) (lf 62129454227529) (lf 3408231))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 10000343173) (lf 10000343173)) (lf 3288719399) (lf 990910679573102740) (lf 9445818464107209818288)) (node (node (lf 96217938911367) (lf 14362673238) (lf 96217938911367) (lf 96217938911367)) (lf 139100905971869) (lf 68725718556701) (lf 141304224686305)) (node (node (lf 972865490711117960) (lf 16644735060) (lf 972865490711117960) (lf 972865490711117960)) (lf 118210990497927) (lf 123710025179345) (lf 3342663)) (node (lf 303139) (lf 7449731087) (lf 132506789159081) (lf 3539313))) (node (node (node (lf 10134560903) (lf 12080889886) (lf 10134560903) (lf 10134560903)) (lf 7583703087) (lf 53332287332425) (lf 7852564565)) (node (node (lf 1812127763) (lf 15436513382) (lf 1812127763) (lf 1812127763)) (lf 139650795946142) (lf 121510330736797) (lf 3449251)) (node (node (lf 51129237069845) (lf 131956428636256) (lf 51129237069845) (lf 51129237069845)) (lf 99135754527523827993837576) (lf 1876069) (lf 3424597)) (node (lf 8412526040113556504708) (lf 62127843418185) (lf 68726792429645) (lf 3359103))) (node (node (node (lf 110510650499207) (lf 1474595) (lf 110510650499207) (lf 110510650499207)) (lf 12148048020) (lf 136903762026649) (lf 8523833403)) (node (node (lf 117108525703317) (lf 15302418532) (lf 117108525703317) (lf 117108525703317)) (lf 1630403) (lf 69825498701855) (lf 3359007)) (node (node (lf 86441664369572614550798358) (lf 139653412798566) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1925325) (lf 129757741613220) (lf 3375457)) (node (lf 792726454291169416) (lf 132506252353741) (lf 69826572574799) (lf 116557896908816)))) (node (node (node (node (lf 1204359) (lf 15436284006) (lf 1204359) (lf 1204359)) (lf 7315234829) (lf 102762089264516544363790356) (lf 13577312605488510992464)) (node (node (lf 112710479126669) (lf 16107462768) (lf 112710479126669) (lf 112710479126669)) (lf 1548349) (lf 53332555816989) (lf 1720444884026638398)) (node (node (lf 711652314142883974) (lf 15772221512) (lf 711652314142883974) (lf 711652314142883974)) (lf 47834058006599) (lf 9371950412022486253726) (lf 3522871)) (node (lf 88521357631641) (lf 15906611405) (lf 136905372803303) (lf 3539303))) (node (node (node (lf 11074117765) (lf 123155772080156) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 52232641470535) (lf 958563)) (node (node (lf 82209907429036952849072140) (lf 1925288) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 516143) (lf 139103322218715) (lf 1157564759124345056)) (node (node (lf 10404224882845128286226) (lf 125358687682646) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 7896134315035445444742) (lf 141302345490593) (lf 3457353)) (node (lf 1351843) (lf 16040730831) (lf 893035) (lf 3506547))) (node (node (node (lf 11208351879) (lf 116558836432926) (lf 11208351879) (lf 11208351879)) (lf 97318524493969) (lf 119311441764505) (lf 2089191)) (node (node (lf 84672462880915) (lf 2031796) (lf 84672462880915) (lf 84672462880915)) (lf 516145) (lf 8265136760400524181660) (lf 3211529)) (node (node (lf 51131384569877) (lf 126459138850916) (lf 51131384569877) (lf 51131384569877)) (lf 128107132035269) (lf 59930162274341) (lf 3359063)) (node (lf 10847144907794593103878) (lf 53331750363153) (lf 139104396091621) (lf 3473791))) (node (node (node (lf 84122371432581) (lf 1597603) (lf 84122371432581) (lf 84122371432581)) (lf 417815) (lf 136903761928345) (lf 14020088513050675216444)) (node (node (lf 99516339626117) (lf 1597547) (lf 99516339626117) (lf 99516339626117)) (lf 55531042054213) (lf 52232641437727) (lf 3522847)) (node (node (lf 7010483411371519295630) (lf 2031851) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1794243) (lf 61029942616135) (lf 3490145)) (node (lf 1044931881915941000) (lf 123709085524113) (lf 110620845065368920025317422) (lf 126453501706256)))) (node (node (node (node (lf 1597587) (lf 2031768) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 102762974726248130400518164) (lf 13577312604388730732592)) (node (node (lf 17043571204103) (lf 16912769148) (lf 17043571204103) (lf 17043571204103)) (lf 4094009373) (lf 53332555767885) (lf 141304359002361)) (node (node (lf 119307280507017) (lf 139651399532616) (lf 119307280507017) (lf 119307280507017)) (lf 56630687948871) (lf 12986944728738600517712) (lf 3408193)) (node (lf 123705863954577) (lf 5436465223) (lf 136905372803301) (lf 3285391))) (node (node (node (lf 13221798021) (lf 15771861020) (lf 13221798021) (lf 13221798021)) (lf 11879702671) (lf 12617996333166656798742) (lf 1007699)) (node (node (lf 7674566190327676371080) (lf 17047027838) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8523341883) (lf 139103053766813) (lf 3187075)) (node (node (lf 120407194837147) (lf 131955757547606) (lf 120407194837147) (lf 120407194837147)) (lf 48933166964805) (lf 9445746397716005191888) (lf 3244363)) (node (lf 99517413531813) (lf 13893165199) (lf 1941739) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 126454441230366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833321) (lf 136903762043081) (lf 17249018089)) (node (node (lf 1243008891726479364) (lf 13423370312) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 401441) (lf 1826911) (lf 3178773)) (node (node (lf 88521223397525) (lf 16644866148) (lf 88521223397525) (lf 88521223397525)) (lf 8560226109437932765320) (lf 107598678076771388835266596) (lf 3490135)) (node (lf 1035923583082487970) (lf 123709085573321) (lf 139104127590605) (lf 85771570872336))) (node (node (node (lf 110511187370117) (lf 14228414548) (lf 110511187370117) (lf 110511187370117)) (lf 4228276263) (lf 6376104027) (lf 141304224653501)) (node (node (lf 7822230220957683957892) (lf 2031683) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 55531042021381) (lf 123710025195735) (lf 3309861)) (node (node (lf 8191210140627843072142) (lf 17047576702) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 6241787981) (lf 13208364209916567142438) (lf 3342691)) (node (lf 1417379) (lf 8265082710607389065360) (lf 132507192058031) (lf 10470227996)))) (node (node (node (node (lf 4630585349) (lf 10940022812) (lf 4630585349) (lf 4630585349)) (lf 12684992653) (lf 120960776315076) (lf 141303419117745)) (node (node (lf 113809185431687) (lf 1376323) (lf 113809185431687) (lf 113809185431687)) (lf 103916399665309) (lf 53332555702301) (lf 141304358969569)) (node (node (lf 7969714099905612644488) (lf 126458065109076) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 118211393167559) (lf 12986944728738332016672) (lf 3522881)) (node (lf 123705863905425) (lf 6375989319) (lf 136904835899561) (lf 3441009))) (node (node (node (lf 2617434119) (lf 139648446742556) (lf 2617434119) (lf 2617434119)) (lf 12819226767) (lf 1777753) (lf 679987)) (node (node (lf 7674638256168252833928) (lf 14228553812) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 140200551866527) (lf 139103322218701) (lf 3293443)) (node (node (lf 837756402579759250) (lf 125359358771296) (lf 837756402579759250) (lf 837756402579759250)) (lf 57729796874309) (lf 9445746397715736690848) (lf 3359055)) (node (lf 125905424130181) (lf 53331750412361) (lf 62129722662989) (lf 3441021))) (node (node (node (lf 1188959098322862084) (lf 138549069316126) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 417811) (lf 136904298930389) (lf 8523849851)) (node (node (lf 99516339626131) (lf 14362894422) (lf 99516339626131) (lf 99516339626131)) (lf 581699) (lf 69825498701911) (lf 3326235)) (node (node (lf 121506572181645) (lf 15772467302) (lf 121506572181645) (lf 121506572181645)) (lf 12175328519692063703106) (lf 128108474179749) (lf 3490139)) (node (lf 128104984289447) (lf 123709085573265) (lf 1957999) (lf 12080775184))) (node (node (node (lf 110512261177481) (lf 15033720928) (lf 110512261177481) (lf 110512261177481)) (lf 1531963) (lf 8255135771) (lf 140754468831420)) (node (node (lf 5838659591) (lf 17046683715) (lf 5838659591) (lf 5838659591)) (lf 117111478853765) (lf 123710025162911) (lf 3162411)) (node (node (lf 2214846493) (lf 16913465468) (lf 2214846493) (lf 2214846493)) (lf 7315496973) (lf 1908841) (lf 3457381)) (node (lf 1925295) (lf 6107603027) (lf 140203773255855) (lf 1474712))))) (node (node (node (node (node (lf 1204357) (lf 14362542166) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 51133264076869) (lf 1974385)) (node (node (lf 24740957921293) (lf 1335403) (lf 24740957921293) (lf 24740957921293)) (lf 12685107355) (lf 1810525) (lf 1720444884832075870)) (node (node (lf 118207768879239) (lf 125357748158536) (lf 118207768879239) (lf 118207768879239)) (lf 8412634141899923931268) (lf 140202699612319) (lf 3359031)) (node (lf 6509830173) (lf 14832738501) (lf 132506789404901) (lf 3424615))) (node (node (node (lf 11074084997) (lf 109961632350236) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 1761367) (lf 9445818464106941382832)) (node (node (lf 113810124955783) (lf 15033761888) (lf 113810124955783) (lf 113810124955783)) (lf 1135011022429847708) (lf 68725718491165) (lf 141303956250849)) (node (node (lf 1269787) (lf 138552693194836) (lf 1269787) (lf 1269787)) (lf 127007083520135) (lf 141302345490649) (lf 3375433)) (node (lf 319523) (lf 100949364644900102929432590) (lf 136904835670185) (lf 3359091))) (node (node (node (lf 11208302727) (lf 10603749406) (lf 11208302727) (lf 11208302727)) (lf 3288702993) (lf 123709622509781) (lf 2089209)) (node (node (lf 10134659219) (lf 1474667) (lf 10134659219) (lf 10134659219)) (lf 516157) (lf 139103053717661) (lf 3482023)) (node (node (lf 51131384569883) (lf 16644833376) (lf 51131384569883) (lf 51131384569883)) (lf 99135754527527676485877768) (lf 59930162520133) (lf 3473749)) (node (lf 1368103) (lf 62128917192781) (lf 68726792429613) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 1474723) (lf 92919001325703) (lf 92919001325703)) (lf 103366241058964) (lf 136904298930377) (lf 2072701)) (node (node (lf 99516071190661) (lf 15435874371) (lf 99516071190661) (lf 99516071190661)) (lf 1613893) (lf 69825364451415) (lf 3408159)) (node (node (lf 86441664369572614550765582) (lf 16107044971) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1695939) (lf 1062977070777794724) (lf 3408225)) (node (lf 1044931881915957412) (lf 123709085556881) (lf 69826572574767) (lf 117657408552976)))) (node (node (node (node (lf 1335431) (lf 1245291) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 102762974726248130400632852) (lf 13577312605488510992432)) (node (node (lf 918828892453732493) (lf 2031651) (lf 918828892453732493) (lf 918828892453732493)) (lf 4094124061) (lf 68725718605909) (lf 14093884496544365527102)) (node (node (lf 963857191877664914) (lf 131954818023496) (lf 963857191877664914) (lf 963857191877664914)) (lf 56630151028807) (lf 1843297) (lf 3391803)) (node (lf 123705863954589) (lf 14832738445) (lf 132506789404841) (lf 3178861))) (node (node (node (lf 13221601413) (lf 125354795368476) (lf 13221601413) (lf 13221601413)) (lf 7449468943) (lf 12617996333166656897094) (lf 958547)) (node (node (lf 82209907429036952849072136) (lf 16107503728) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 516127) (lf 123709890977949) (lf 1157564758855909600)) (node (node (lf 10404368998033204142098) (lf 126458199326806) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8486430125394151096454) (lf 141302345474257) (lf 3490121)) (node (lf 1368227) (lf 14027448463) (lf 909419) (lf 3252619))) (node (node (node (lf 11208417415) (lf 117658348077086) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 123709622509769) (lf 2089175)) (node (node (lf 1220629) (lf 16912908412) (lf 1220629) (lf 1220629)) (lf 516129) (lf 9298167940976811344028) (lf 3211535)) (node (node (lf 51131384569869) (lf 15301697636) (lf 51131384569869) (lf 51131384569869)) (lf 128107668971721) (lf 107598678076773038304280644) (lf 3408215)) (node (lf 96218610196615) (lf 62127843385361) (lf 132507057823949) (lf 3506559))) (node (node (node (lf 92918464454789) (lf 13422362659) (lf 92918464454789) (lf 92918464454789)) (lf 516135) (lf 9150593986187843240136) (lf 14020088513050138345532)) (node (node (lf 117110136348821) (lf 1925315) (lf 117110136348821) (lf 117110136348821)) (lf 46734143692805) (lf 69825364418591) (lf 3326241)) (node (node (lf 8191075032088930599054) (lf 16912449643) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1925339) (lf 13208364209916567371846) (lf 3514795)) (node (lf 385069) (lf 132505178546321) (lf 110621361578709332567638062) (lf 16644177936)))) (node (node (node (node (lf 873787397950718084) (lf 16912679036) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 121510599237829) (lf 132507057856721)) (node (node (lf 43432789811215) (lf 17046683683) (lf 43432789811215) (lf 43432789811215)) (lf 8389107757) (lf 68725987057749) (lf 141304359002353)) (node (node (lf 119307817394325) (lf 117661971955796) (lf 119307817394325) (lf 119307817394325)) (lf 56630687883271) (lf 106389051217826615441096736) (lf 3440961)) (node (lf 88521223381137) (lf 6376005711) (lf 132506789388489) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 131951865233436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 12617996332616565440534) (lf 1007667)) (node (node (lf 7674638247921714299016) (lf 1474627) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 69823216705567) (lf 123709890928845) (lf 3195139)) (node (node (lf 120409073885339) (lf 16644751446) (lf 120409073885339) (lf 120409073885339)) (lf 57729259987013) (lf 8302034753247350751392) (lf 3260747)) (node (lf 125905692598437) (lf 16040714383) (lf 1958123) (lf 3375485))) (node (node (node (lf 1122313) (lf 15771877406) (lf 1122313) (lf 1122313)) (lf 132503030800529) (lf 119311441666201) (lf 17249018073)) (node (node (lf 86321931657363) (lf 14227767363) (lf 86321931657363) (lf 86321931657363)) (lf 1441185969645944864) (lf 53332690034775) (lf 3227925)) (node (node (lf 103914654638235) (lf 138553766936676) (lf 103914654638235) (lf 103914654638235)) (lf 8560262138234951729288) (lf 107598678076773038304034852) (lf 3539287)) (node (lf 1035923583015338118) (lf 132505178595529) (lf 8855504637150434525356) (lf 86871082516496))) (node (node (node (lf 110512261111941) (lf 14362001443) (lf 110512261111941) (lf 110512261111941)) (lf 4228276247) (lf 8255152219) (lf 141304224522429)) (node (node (lf 1237015) (lf 2031811) (lf 1237015) (lf 1237015)) (lf 117111747322053) (lf 140202833862875) (lf 3326245)) (node (node (lf 8191210140077751713934) (lf 16644964464) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 7315529805) (lf 13208364209366475784230) (lf 3375461)) (node (lf 1532077) (lf 8855378520966094717072) (lf 140203907735759) (lf 1245219)))) (node (node (node (node (lf 2483200005) (lf 11275567132) (lf 2483200005) (lf 2483200005)) (lf 15906349229) (lf 120960776315028) (lf 9445818464107210014928)) (node (node (lf 96217938927759) (lf 1597608) (lf 96217938927759) (lf 96217938927759)) (lf 139100906021045) (lf 68725987057693) (lf 141304358904033)) (node (node (lf 972865490711134356) (lf 14227955796) (lf 972865490711134356) (lf 972865490711134356)) (lf 127007486189767) (lf 12986944727638820388896) (lf 3547567)) (node (lf 725166411895472272) (lf 7449731143) (lf 128108474212521) (lf 3457393))) (node (node (node (lf 4764917767) (lf 10603487262) (lf 4764917767) (lf 4764917767)) (lf 16040452239) (lf 53332287348821) (lf 13651140117477859147826)) (node (node (lf 1204243) (lf 14362771542) (lf 1204243) (lf 1204243)) (lf 140200551768223) (lf 123709890863261) (lf 3326211)) (node (node (lf 981886983818403986) (lf 126458870415456) (lf 981886983818403986) (lf 981886983818403986)) (lf 99135754527527676485877828) (lf 9445746396616225063072) (lf 3178833)) (node (lf 125905692565637) (lf 62127843434569) (lf 62129722662957) (lf 3473789))) (node (node (node (lf 1188989884648439812) (lf 139648580960286) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 103915996881045) (lf 123709622493337) (lf 8389615707)) (node (node (lf 117110136283283) (lf 15033172035) (lf 117110136283283) (lf 117110136283283)) (lf 680003) (lf 53332690001951) (lf 3391773)) (node (node (lf 8117288054694580748428) (lf 131956831289446) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1695949) (lf 129757943210180) (lf 3277149)) (node (lf 97318121808009) (lf 123709085556937) (lf 69826572574823) (lf 9664225296))) (node (node (node (lf 110512261243017) (lf 15301640227) (lf 110512261243017) (lf 110512261243017)) (lf 4228358203) (lf 104576584825608357357961242) (lf 140754468700348)) (node (node (lf 87421443301523) (lf 17047249022) (lf 87421443301523) (lf 87421443301523)) (lf 125907571875973) (lf 140202833862863) (lf 3195179)) (node (node (lf 53328528793629) (lf 17047683198) (lf 53328528793629) (lf 53328528793629)) (lf 14027432133) (lf 62129454243941) (lf 3506533)) (node (lf 1532067) (lf 5704933395) (lf 9372026984762366017710) (lf 1245251))))) (node (node (node (node (node (lf 1335429) (lf 15033630816) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 48933972254741) (lf 62129856946257)) (node (node (lf 42333143965709) (lf 1925283) (lf 42333143965709) (lf 42333143965709)) (lf 12819325083) (lf 53332555817045) (lf 1720444884832075838)) (node (node (lf 118208171532435) (lf 126457259802696) (lf 118208171532435) (lf 118208171532435)) (lf 8412670172895966150788) (lf 140202699514015) (lf 3473719)) (node (lf 6509830161) (lf 15906480325) (lf 128108608659657) (lf 3457383))) (node (node (node (lf 13221568645) (lf 116558702215196) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 52232775721031) (lf 9445818463007429755056)) (node (node (lf 113811198697607) (lf 15302197348) (lf 113811198697607) (lf 113811198697607)) (lf 516155) (lf 105181121531399715726917660) (lf 1157564759124410608)) (node (node (lf 32437673631771) (lf 139652204838996) (lf 32437673631771) (lf 32437673631771)) (lf 118211393151111) (lf 141302345490641) (lf 3408201)) (node (lf 417827) (lf 14027448519) (lf 9150666052579048063176) (lf 3391859))) (node (node (node (lf 13355786375) (lf 13087522846) (lf 13355786375) (lf 13355786375)) (lf 7583703085) (lf 119311441764553) (lf 2040039)) (node (node (lf 10403094675) (lf 1925300) (lf 10403094675) (lf 10403094675)) (lf 4228358193) (lf 139103053652125) (lf 3547567)) (node (node (lf 33537319477269) (lf 138553498501216) (lf 33537319477269) (lf 33537319477269)) (lf 99135754527527676485861384) (lf 59930162520101) (lf 3490133)) (node (lf 6912598055) (lf 53331750395921) (lf 110016382146554406048989228) (lf 3408255))) (node (node (node (lf 110511187370119) (lf 1597475) (lf 110511187370119) (lf 110511187370119)) (lf 103366241058964) (lf 123709622395033) (lf 14020088513050675347548)) (node (node (lf 117108257235077) (lf 15436636262) (lf 117108257235077) (lf 117108257235077)) (lf 46734412161093) (lf 69825364451359) (lf 3440927)) (node (node (lf 88521357615255) (lf 16108052592) (lf 88521357615255) (lf 88521357615255)) (lf 1794255) (lf 1892455) (lf 3440993)) (node (lf 1044928033423917192) (lf 132505178579089) (lf 69826438291535) (lf 123154966773776)))) (node (node (node (node (lf 1597575) (lf 1925272) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 102762974708232082422267924) (lf 13577312605488510795824)) (node (node (lf 918828892453707908) (lf 2031779) (lf 918828892453707908) (lf 918828892453707908)) (lf 8389107771) (lf 51133398294557) (lf 17114718431)) (node (node (lf 963857191877664902) (lf 16644636744) (lf 963857191877664902) (lf 963857191877664902)) (lf 56630687899719) (lf 53332555800609) (lf 3350935)) (node (lf 88521357598865) (lf 15906480269) (lf 136904835915945) (lf 3309933))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 12617996333166656897046) (lf 958515)) (node (node (lf 114910844690577) (lf 2031784) (lf 114910844690577) (lf 114910844690577)) (lf 1040447) (lf 139103053766869) (lf 1157563659344281824)) (node (node (lf 10404369013426501148690) (lf 14362173526) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8486466157489704943750) (lf 141302345474209) (lf 3162443)) (node (lf 1351717) (lf 14966972615) (lf 876643) (lf 3449251))) (node (node (node (lf 13355901063) (lf 123155906297886) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 136904298930391) (lf 1892567)) (node (node (lf 46731190509587) (lf 17047126142) (lf 46731190509587) (lf 46731190509587)) (lf 499761) (lf 9298167940976811278492) (lf 3326223)) (node (node (lf 85837127663781805736280084) (lf 15772450916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8560262142083443769540) (lf 107598678076773038304280612) (lf 3424599)) (node (lf 127005338443943) (lf 62128917192721) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 110510650499205) (lf 13423108168) (lf 110510650499205) (lf 110510650499205)) (lf 516119) (lf 8265118743802991411352) (lf 114852565098911132447113276)) (node (node (lf 117110136283269) (lf 16107044931) (lf 117110136283269) (lf 117110136283269)) (lf 55530236715013) (lf 69825364353055) (lf 3195173)) (node (node (lf 8191210140627843104918) (lf 16913358972) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1053962173398220994) (lf 13208364209916567371814) (lf 3539297)) (node (lf 10994736881380318609442) (lf 132506252353681) (lf 140203907735783) (lf 138548129792016)))) (node (node (node (node (lf 1409359877) (lf 17046896766) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 119311307415701) (lf 141303419347121)) (node (node (lf 9961593105863934074886) (lf 17046986878) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8389107741) (lf 53332555767837) (lf 141304359002337)) (node (node (lf 119307280490633) (lf 123159530176596) (lf 119307280490633) (lf 119307280490633)) (lf 98530627489893313900199942) (lf 12986944728738600517664) (lf 3473729)) (node (lf 123705863938201) (lf 7449747535) (lf 132506789388457) (lf 3375473))) (node (node (node (lf 1105927) (lf 16644276252) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 14967038103) (lf 811091)) (node (node (lf 7674638256168252850316) (lf 1597620) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8523341871) (lf 139103322218709) (lf 3227907)) (node (node (lf 120407194820755) (lf 138552827412566) (lf 120407194820755) (lf 120407194820755)) (lf 48933703852103) (lf 9445746397716005191840) (lf 3293515)) (node (lf 99517145063557) (lf 8781650092566125265038) (lf 1941613) (lf 3391869))) (node (node (node (lf 40133315338247) (lf 131951999451166) (lf 40133315338247) (lf 40133315338247)) (lf 1080961229026328720) (lf 136903762043033) (lf 16712016089)) (node (node (lf 99516071190675) (lf 14228676692) (lf 99516071190675) (lf 99516071190675)) (lf 1597507) (lf 69825498701915) (lf 3277083)) (node (node (lf 121506840682651) (lf 139653278580836) (lf 121506840682651) (lf 121506840682651)) (lf 8560262142083443769480) (lf 130307766132933) (lf 3391835)) (node (lf 97318121824421) (lf 114912858284177) (lf 9298240007368015970476) (lf 10939924496))) (node (node (node (lf 92919001391241) (lf 14362632278) (lf 92919001391241) (lf 92919001391241)) (lf 3422871575) (lf 6376087635) (lf 139104127525053)) (node (node (lf 5838659603) (lf 16912449603) (lf 5838659603) (lf 5838659603)) (lf 125907840344261) (lf 123710025195679) (lf 3227943)) (node (node (lf 1318945) (lf 138554572243056) (lf 1318945) (lf 1318945)) (lf 7315497029) (lf 131407143297191) (lf 3391845)) (node (lf 1925293) (lf 8855446076609906966672) (lf 140203907735727) (lf 1335448)))) (node (node (node (node (lf 4630683653) (lf 12080873500) (lf 4630683653) (lf 4630683653)) (lf 15906218125) (lf 118761551593620) (lf 9445818464107210014896)) (node (node (lf 113810124972175) (lf 13423149128) (lf 113810124972175) (lf 113810124972175)) (lf 103915996946589) (lf 68725718556749) (lf 141304224751857)) (node (node (lf 972861642219094152) (lf 15772319828) (lf 972861642219094152) (lf 972861642219094152)) (lf 113812943986823) (lf 141302345490653) (lf 3211591)) (node (lf 1008894837821505680) (lf 5302181903) (lf 136905372803273) (lf 3482023))) (node (node (node (lf 4765048839) (lf 10940039198) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 48934106603593) (lf 8389566565)) (node (node (lf 1543675923) (lf 15033860192) (lf 1543675923) (lf 1543675923)) (lf 139650796044462) (lf 139103322218653) (lf 3350935)) (node (node (lf 1286173) (lf 15033262176) (lf 1286173) (lf 1286173)) (lf 99135164195684672269221896) (lf 6913040483) (lf 3375445)) (node (lf 125906229436549) (lf 62128917192783) (lf 68727060930637) (lf 3506557))) (node (node (node (lf 84122371432583) (lf 1376291) (lf 84122371432583) (lf 84122371432583)) (lf 12617949348) (lf 136903762026697) (lf 8389615675)) (node (node (lf 86321931657349) (lf 15033983072) (lf 86321931657349) (lf 86321931657349)) (lf 811075) (lf 69825498701903) (lf 3440925)) (node (node (lf 8117414157133615939732) (lf 16644882534) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1679555) (lf 129757943210148) (lf 3211615)) (node (lf 128104984289445) (lf 132505178579145) (lf 62129856897103) (lf 13087408144))) (node (node (node (lf 6198790635083801870468) (lf 15302156388) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8254873627) (lf 14967087323) (lf 139104060407996)) (node (node (lf 118207768879251) (lf 116561655005256) (lf 118207768879251) (lf 118207768879251)) (lf 125908377247941) (lf 123710025097375) (lf 3244331)) (node (node (lf 2214846481) (lf 139654889193596) (lf 2214846481) (lf 2214846481)) (lf 14832771277) (lf 57731273498697) (lf 3539301)) (node (lf 1925307) (lf 6107619411) (lf 8855513644349823500462) (lf 1597592))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b21a6c34d07e1 0x10b24c0c30f0882 0x99a4c1c31309b2 0x1a224c2c0eb036e) (w 0x262615c89878cb6 0x10224c5c3f9085d 0x1d144c6c6670c66 0x1dec36186c50f76)) (q (w 0xbac2c185550ef2 0x18cc34446c58b72 0x26462c88352931f 0x1e644c9c7b90eed) (w 0x265e3e2874a932b 0x1f1438249998e4a 0x266e27189888e0b 0x1d944cec7b90f6d))) (q (q (w 0x26862ee8686933f 0xdbc047809b0169 0x54c063813a9347 0x13fc27b836e82a7) (w 0xfe421f840c934b 0x26a63e287c2934f 0x19ac34489ab8f6a 0x524d6c65b09da)) (q (w 0x10c24d7c0fd0202 0x26c61fc843f01f2 0x26ce27c831b0871 0x3bc4dac2fb083d) (w 0x26e64ce8798936f 0x23024ddc60b0cce 0x26f646488cd0b96 0x15b24dfc1910241)))) (q (q (q (w 0x117c45d49c18a7e 0x23fa4e1c8cb1172 0x248a4e2c46308d6 0x27164e2890f08c2) (w 0x204c400845f1005 0x11a448149c7938a 0x119c48749c988d6 0x201a4e5c9c9128a)) (q (w 0x272c409880108ca 0x1b763dc86dc939b 0x19624e7c0e90839 0x233435089d18b4a) (w 0x232c45c88bf1132 0x1d2c3e2873e93a7 0x275e3dc871293ab 0x1914489859f12f1))) (q (q (w 0x1ecc39849d98cb2 0x1b361ad86cd13b7 0x2776450845d1149 0x1f0c4efc7c50ec5) (w 0x103a4f1c51b13c3 0x18f24f2c42d13aa 0x19623d2c6c90f4a 0xa8433e49e78d36)) (q (w 0x1e7c3a849e98d2e 0x1e4c39a49eb8f0e 0x276236bc35b0dae 0x18dc2a849d98d32) (w 0x27be3dc874093db 0x277c3a549f18eca 0x10b24f9c51513bf 0x1db43b549f593be))))) (q (q (q (q (w 0xb5428d87190ed7 0x11ec13f812e93ef 0x9fe3d78742825f 0x11ee0a884110dbe) (w 0x1b7e21686330d09 0x102a3a1c2f50835 0x8024fcc3f9087a 0x6ac0d981b9129e)) (q (w 0x27f6191843893f7 0x1c424ffc2af0d11 0x1a5c33e4a018f8a 0x28163e287b49407) (w 0x209a503c59f0cb1 0x210a504c81f01d2 0x462505c18b01c2 0x11ac4654a0d8316))) (q (q (w 0xbd42114a0f9172 0x284e0c5816c9423 0x19fa50ac3e90a79 0x24e250bc4850b6e) (w 0x226250cc6450c92 0x1e5a50dc8a101d2 0x3a44914a1d8f8a 0x3a408f4a1f9196)) (q (w 0x249407488cc9443 0x233c07489269447 0x289e4ca8612944b 0x28a646480e91241) (w 0x1cda515c7630a35 0x7bc1ad87010ec2 0x28be3248900945b 0x3741304a31921e)))) (q (q (q (w 0xe7c1d186de9467 0x28d619180148dbf 0x102e205862d0825 0x1c0e0f786bf0e05) (w 0x19f251bc05103cd 0x38c45d4a398546 0x1072504ca0901c2 0xdf41ab44c5898a)) (q (w 0x23d400a4a3b86aa 0x173c34048f5911e 0x24d2263c4c7147b 0x240251fc45508d6) (w 0x290651f890f08ae 0x290e3bd879f0e89 0x291e2a88a45881e 0x982524c9f10a39))) (q (q (w 0x29360768a4b8546 0x104a500ca010f85 0x1db43a344139492 0x28d61718a348e8f) (w 0x213a527c52b0cf9 0x79a528c1970316 0x27f2529c1ab035a 0x1f143c04a5589e6)) (q (w 0x1a2252cc77514af 0x12ec2994a5b8cc2 0x1c0638081ee94bb 0x1a1c3e1ca1d0f85) (w 0x16440e881e8943b 0x298625f8a3894bf 0x189a531c3870c39 0x10ba532c5d104a6)))))) (q (q (q (q (q (w 0x211c00a4a67931e 0x40c08280ff107e 0x236c4d7884c907f 0x54241fc83f10ee) (w 0x26bc4254847893a 0x1eea4d7c8d710e6 0x130c5084a698f5e 0x29b603c812094d7)) (q (w 0x2282537c9ab0cd1 0x1eda538c89f0886 0x37c09149d793ae 0x29d61c385d694e7) (w 0x1f0253bc2f90ac1 0x1e4253cc66b0d8e 0x276e2f5835b13b6 0x1f2453dc7af0e9d))) (q (q (w 0x1ca253fc42d14fb 0x2a0e3b38a818f5e 0x1bfc542c7ad0d6d 0x8642eb4a878002) (w 0x7aa544c55d0ac2 0x175c1098a8b8432 0xa741508200951b 0x45428732951f)) (q (w 0x16dc3344a8586b6 0x1b043db866a9523 0x2a564cf866a9527 0x18c42a74a978a3a) (w 0x2a6e26d842c9533 0x2a763a087b90e4d 0x157a54fc28b05a9 0xa2c1304aa18ba6)))) (q (q (q (w 0x2a964f086889547 0x2a9e15884e30a36 0x5cc0b68287057d 0x1af635f86bc9553) (w 0x1584109861714e9 0x1afe0dc855f03d6 0x153253ac1870825 0x1ddc2048aab8c6e)) (q (w 0x144a3bbc6c10e82 0x1db43a94aad8ed6 0x982384c709155f 0x36c5254ab181b6) (w 0x19ac16489869567 0x1d8c3da87c90a2e 0x1d2c3a786c90d86 0x190432d83f9085a))) (q (q (w 0x267c28e42c9892a 0x1b264fa85168d87 0x145a4cfc3f90859 0x84c30e49f5952a) (w 0x277c28b4a958c4a 0x187454a85d8956b 0x2ade2e08668952b 0x146a396c76d0e59)) (q (w 0xbac2044ab9879e 0x2af613f87ba9577 0x2afe33586330819 0x1ade35c86b70001) (w 0xfe420689d51535 0xfce1f9861c8d73 0x1762560c3b90c39 0x2b0e30f86250702))))) (q (q (q (q (w 0x2432164c4db0591 0x2302562c9050b72 0x1882563c8b905d6 0x1b1c3854ac98b6e) (w 0x1c2e0e782008d8f 0x1472543ca8703dd 0x1bfc0f74acb9506 0x2b3655e840c8dff)) (q (w 0x18c42a64acf8cce 0x1cce399835a95a3 0x2b4e14f829b0401 0x19aa56ac9d70ce1) (w 0x1d043db84090c66 0x1e7c3ce46c18d82 0x184c3dbc7690f3b 0x2a0c19e4ad78a3a))) (q (q (w 0xf2417585830a3a 0x2b660d782669507 0xcf256dc6370aa2 0x255a56ec2eb0b06) (w 0x25da56fc9550d26 0x25e2570c6930d32 0x2b86570897f0d3e 0x1c9a571c4970825)) (q (w 0xbc1304ae59326 0x85610a826095cf 0x1f82395c79f0e55 0x2574c3c9079e) (w 0x1022358c6b30d62 0x2ad454d46b385ca 0xfe454d4ab589b6 0x2bb61dc835895d7)))) (q (q (q (w 0x1c6a577c3010ac1 0x18d43354a7994f2 0x10cc4ef851a95e3 0x228c26d88b295e7) (w 0x2bde09880ca95eb 0x20e257cc4971569 0x1dc05c4afb892e 0x2bfe34f862495fb)) (q (w 0x1a22580c46b0cb1 0x16e43334b038562 0x2c1e4ef8512960b 0x48a584c0790245) (w 0x2c362358b0b80fa 0x10c2587c24905a9 0x1c242184b118e9a 0x95457e470984f2))) (q (q (w 0x1a143e1860c95fb 0x2c5632d89fe9627 0x11a432c4b1789b6 0x19c455e84089633) (w 0x1f143ba4b1b85d6 0x2c7e0c58b0c963b 0x1832581c4ed1605 0x18c43464a1d943a)) (q (w 0x18dc2b6468d8ada 0x156412f4b218862 0x2e22acc6590cf6 0x17743424b23813a) (w 0x2c9e251840c964b 0x2ca609381291459 0x1f22595c7c30c21 0x2a741a34b2d8f5e))))))) (q (q (q (q (q (q (w 0x29a65348778965f 0x97a598c5550cd2 0x27542064ae795ce 0xb942b14b339316) (w 0x2cde321840e966b 0x15bc3348a050f01 0x19aa3c0c53f0b72 0x196c502c4a3159a)) (q (w 0x10c259cc641159b 0x2cf62b98b3b93d6 0x1e0a3c0c63f0f01 0x17a45164b3f8f72) (w 0x18dc2b84b418bce 0x2d164cc83429687 0x4823cdc7af0f35 0x17743c04b47808a))) (q (q (w 0x275421847818cb6 0xfe4187843f134e 0x48c01282629693 0x13b44c44b4b81ca) (w 0x2d3e4ca860c969b 0x18e43b687890ae1 0x18c42b647538ea6 0x10c43a9870896a3)) (q (w 0x12ec1ee853c8e13 0x104455e866e8ea7 0x1de63d7877896a7 0x1e125aaca430a99) (w 0x26944214b2d965a 0x1e1a4d2c8b7118e 0x2cfc3a047878f3e 0xf6427c853a8e83)))) (q (q (q (w 0x2d5e0398a72967f 0x2cc25acc5b90cd1 0x216a598c2eb0b72 0x2d6e49b897f09da) (w 0x19be2aa8a690cdd 0x4723bdc79f0ef5 0x99a3cfc1210046 0x1e6c3944b5d81c2)) (q (w 0x1024242867c8e53 0x2d0e5a184308f37 0x2b625afca7d1315 0x2c743a54ad9819a) (w 0xbac2188551163b 0x2d325b0c53f061e 0x2d8e07c84ed16be 0x3340708b27106d))) (q (q (w 0x3a420f4b658c82 0x2da65a4890e96cf 0x25b5c3cd068d 0x21459446bd8d7a) (w 0x5e60bc814f02a2 0x10e25b6c43f16c5 0xc3c2b94b6f89e6 0x2dce04c80b896e3)) (q (w 0x19aa5bac2b11359 0x7e41524b778946 0x2dee0d7826296f3 0x58a5bec1bf04c5) (w 0x1b9c20784090286 0x1d3c3e287af0e7e 0x10fc175842f0e96 0x10720a1c64307f2))))) (q (q (q (q (w 0x2804345474b896e 0x19ea3a7c5dd05aa 0x14fc2b74a018ba2 0x85610a826296ff) (w 0x2e0600280030221 0x2e0e3e68aaf0869 0x156410c84bb0ba9 0x156612f867b0cfa)) (q (w 0x2e1627682b10e9d 0xa5c251864116e9 0x128c14b8b74970f 0x29e653c82d49713) (w 0x1c6a5c5c52f0245 0x2e3616a871b8e3a 0xac416a4b8f8f9e 0x2e4e1e686129723))) (q (q (w 0x2e56187853f0ae1 0x10ba5cbc17b0285 0x13b45818b9994fa 0x196c3354b9b8cb6) (w 0x17741878b3c973b 0x107c17c81c0973f 0x2c0864ba184c6 0x1904598410d821e)) (q (w 0x2cc6596868a821f 0x2e8e18785dd0ae6 0x2cca3c2c7af0f09 0xc3c2164b3387f2) (w 0x16e456a82d4974b 0x196c5c78b0295ab 0x196c0874ba78562 0x1bae38e86ea9753)))) (q (q (q (w 0x1a1a537ca6f130d 0x11945034bab8cb6 0x258414b882e975b 0x244414b8824975f) (w 0x117425b89ce9763 0x2ed62d986789767 0x25525dbc0f910b5 0x261a5dcc91105d6)) (q (w 0x6b40e94bbb89da 0x180e2da860283a7 0x17fa197c2e3065d 0x16d42fe45ff8b6a) (w 0xca617183288bfb 0xcaa196c2e30659 0xb84183432b85c6 0xc0e1708302860f))) (q (q (w 0x26ca182c2e10609 0x6b40ea49b3889a 0x18062da860083ab 0x175a2eac5b30ba9) (w 0x16cc2ec45d78b66 0x7060d581c08bb3 0x2d9a0e1c1ab0385 0x1a945d64bbd8896)) (q (w 0x17262d585c8975b 0x72a2e3c5ab0b8d 0xb6c18b41cb834a 0xc6616d8318862f) (w 0x17b20d8c1a30361 0x16b42f545ed8b5a 0x15062d785408bd7 0x2baa52fc06914bd)))))) (q (q (q (q (q (w 0x15fc5ca4aeb887a 0x2c9e3208b26972b 0x1ae24e9c9cb13a5 0x16cc54646b9887a) (w 0x1e062be8780951b 0x1b125d4c5831751 0x13a436f46c58c7e 0x2a0e2218a828dbf)) (q (w 0x2b3a164c43d0591 0x18fc3374acf8c82 0x43e2c1810e8cdf 0x2e8a56ac63f15a9) (w 0x16045cf4ba38b02 0x2d062d68b40973f 0x24d1c00f1345 0x1ad400046bb8d76))) (q (q (w 0x1ad637d81ee8003 0xa020f7c6fd03dd 0x1cbc1ad42818e1a 0x1bf6398835a8df7) (w 0xd6a386c73506b5 0x1ce41ad472f8e6e 0xe9639d83a486b7 0x11f2398c75708f9)) (q (w 0x1d6423e47358eb6 0x1cde3b8854088fb 0x18f22a0c7730a81 0x1ea431e47398f4e) (w 0x18f63d5863c8e77 0xe92371c7c50dc5 0x1ee414043a58f8a 0x1cc63dc87308503)))) (q (q (q (w 0x1cea39cc7b90e71 0x1db4374473b8f5e 0x1cd63b687348dd3 0x1b42370c71d0dc1) (w 0x1ec435a46d18e3a 0x1bee3d886fa8d6b 0x2377c7b30ddd 0x1ecc0f740018f66)) (q (w 0x1bf63d986fc83df 0x1bc236ac7ad0da9 0x1eb437b46f18f5a 0x1c763d687208def) (w 0x1c32390c7ad0e6d 0x1d8436c470d8f26 0x1aee3b086ba8db3 0x1b3a397c7610e5d))) (q (q (w 0x1c3c37a46cf8e1e 0x1b6e38786da8deb 0x1bb237cc70f0df1 0x23b400a46ed8e1e) (w 0xd961b280148e1f 0x52170c2e10029 0x23ac00a473790ce 0xb5e16b80148eaf)) (q (w 0x52171c2e30029 0xdac00a435f86be 0x1d6644e801486d7 0x523adc8e30029) (w 0x235c00a476191a6 0x1dc647c80148edb 0x523b9c8fd0029 0x236c00a479391e2))))) (q (q (q (q (w 0x1ea647380148f4f 0x523d5c7ff0029 0x22dc00a47ad91be 0x1ec63ef80148f5f) (w 0xdba00ac8230029 0x21ac1b740138026 0x26004836e8f67 0x1eca007c00f06dd)) (q (w 0x221c387436f910e 0x6860d087368e1f 0xb5a39bc8850ead 0x6a42a042d790d2) (w 0x1c860d487208a83 0x1d6a3abc8610eb1 0x21bc3b0475990fe 0x1d86439876c8eb7))) (q (q (w 0x1dca3b6c8930ee1 0x222c3c94771912e 0x1e4e43b87a68ee7 0x1eaa3d3c8830f51) (w 0x21ec3d647a98fee 0x1eb643287ae8f57 0x523d7c7d70f61 0x60455340159036)) (q (w 0x1afe2cd86be8f63 0x2d823d9c0031345 0x16dc2b147b98afe 0x85401281c08f8b) (w 0x4c47a402584c6 0x1f5e4b58009001e 0x98a3efc63f16b1 0x13f400747ff8372)))) (q (q (q (w 0x87433e44f589ea 0x514333481b8baa 0x1bac4ce81630fbe 0xae45a687cf0f8e) (w 0x5162dc865b09da 0x208e0f3820d0385 0x219e0e8859114be 0x21a612485b91725)) (q (w 0x21ae1f485a306ad 0x21be45c830f1185 0x21ce2c685ef0c3d 0x220e46485dd1185) (w 0x22164ab82eb1225 0x207a443c1b704c5 0x206c33c489d852e 0x22de1ec85329037))) (q (q (w 0x190c179808308f5 0x51631f814491a7 0x2a1246bc66313fd 0xd1a1fec3fd07f6) (w 0x33456d48db9596 0x237e321840b0812 0x237a10cc2190ba9 0x86246fc9ef1326)) (q (w 0x19ec33e825f0716 0x238e26b8a5a8433 0x182a061c0c30259 0x285c309412d8b76) (w 0x41c06548e78a3a 0x145a065c0db0262 0x135c471810793c2 0x33420748eb890e)))))))) (q (q (q (q (q (q (q (w 0x23c6243840891db 0x27bc4d4898f0819 0x23e628b87650ec6 0xc121c4c389011d) (w 0x138c34548fd8066 0x3b420e49a38572 0x296e1c5867c942f 0xd1a542c4c10e85)) (q (w 0xabc4be43478e52 0x2a9e2ee856c8e53 0xc844af8acb8a7e 0xad43444adb8612) (w 0x42608489fc856b 0x1f7a4fec5b90a99 0x16c43334b598cb6 0x2e4e32f866a96c3))) (q (q (w 0x89c3434bbf8522 0xb642044225844a 0x1e342e44bc185ba 0x8145e1c5ab0df6) (w 0xf4437d873c978b 0x1bee2d7854e87a3 0x6b42da8239151d 0x2d862d58b608e7b)) (q (w 0x2f1e2e182f10eed 0x15c25c9c28f1725 0x88c5bf4bc9807a 0xe842b64223844e) (w 0x2f2601d8bc89797 0x2f125e6c53f0a99 0x16b43424bc586f2 0xde42a645b18b62)))) (q (q (q (w 0x2f2629f8bc886f3 0x19a237dc5ab0df5 0xcc1704ad195a2 0x2f462e881c0979f) (w 0x24009800f0eb1 0x2f3e0d58bce97a7 0x2f5618484d30871 0x2f5e2d585af0a99)) (q (w 0x133a5ecc6630d0d 0x19f25edc41f070a 0x4c1714bdd8d2a 0x1cbc3c785c697bf) (w 0x2f8e3ca85ea97c3 0x2a1a5f2c3b906ad 0x3c3c94a87852a 0x2f9e49880130012))) (q (q (w 0x26dc06e82151741 0x2fae1fd840897d3 0x1c02534ca690a99 0x1b3c04b4bed856e) (w 0xc841ab46cf82ca 0xf541ef87d697df 0x107c1c2830497e3 0x1406e8bf3883a)) (q (w 0x10242a4866697eb 0x41e083898697ef 0x28061008a8f1401 0xc125fcc65b13e9) (w 0x107420f83850012 0x137c26b872e97f7 0x137c26b873297fb 0x23c61fd88f097ff))))) (q (q (q (q (w 0x2f5a600c7a50e7d 0xa8c2634c039326 0x1a4c33d44c78d3e 0x301e24e8516980b) (w 0x302646f828b0d81 0x2f7e18d832317bd 0xd52605c2e515d9 0xd5a606ca3b060e)) (q (w 0x1032607c06307da 0x304e28b8c1193e2 0x1a1252dca5b1809 0x146260ac51713c2) (w 0x17d454a4c178772 0x173c26086789833 0x3b456982609837 0x307e4f08986983b))) (q (q (w 0x19ec5738bd104bd 0xeae1d5860095cf 0x2f2a5e8c1b10aa1 0x170c2a64bcb861a) (w 0xc12610c63f05d2 0xfc18b4c23870e 0xe5c1c9856c807f 0x17b63c885ec862f)) (q (w 0xb6c16c833d11a1 0x302631f8c08984b 0x1d5a613c2070361 0x64407e81011696) (w 0x13441b084cc9853 0xae407c8a66899b 0x292a268c6451166 0x117c5034c2b81c2)))) (q (q (q (w 0x123c1cb8bc4985b 0x10242a6833d0d1a 0x1cac3c387cd05aa 0x2abc38d89ef1326) (w 0x10b43aa874d0ea2 0x190c29f82eb0516 0x229c573843f061e 0x22b45d68593113e)) (q (w 0xabc32388a91136 0x1a84530881d0cca 0x192445183f90af6 0x3d4536889e872f) (w 0x1a364cf898b061e 0x1d4c03c808f0175 0x1a3421f889f07d6 0x9243ec819b1696))) (q (q (w 0x1f243a78a7b047e 0x1564345828b0542 0x22841cb86050bba 0x22ac2348bb30cb2) (w 0x191c45486491146 0x22bc3508a61055e 0x1a360708260872f 0xa2c14b8899103a)) (q (w 0x48c072889894db 0x3f4080875700e6 0x13fc1e9853a95cf 0x177432d89ba978b) (w 0x2b9e2348ae69377 0x5bc0b6823b0151 0x22a2054c36709ee 0x1ce43e34c2f8c8e)))))) (q (q (q (q (q (w 0x1d5c06b88989863 0x1e7c08e812100ce 0x2c4a573c46715ce 0x1f7a589c5dd0cb6) (w 0x1f7a619c7c7133a 0x2c4c3e3899d059e 0x13b42dc865b1776 0x20740bd83969627)) (q (w 0xae458988b114c2 0x228c45388b309da 0x19242bd85990c8a 0x2eb445684670cb2) (w 0x191c4548ae71082 0x24405c4b139132 0x1f640b283eb00f2 0x1bac11f824905a6))) (q (q (w 0x228c27680f90f9e 0x22a415889a10c92 0x1a84458865b0c8e 0x1a6c4598bad115a) (w 0xb4e57388411626 0x20743ec80e11611 0xb4c3a7817b02fe 0x192453688a309da)) (q (w 0x1a6c45888b30562 0x191c4548b130d42 0x2eb445684671132 0xb0a169cae71082) (w 0x512160c2c103f2 0x56c047414581f2 0x2e41088029071a 0x196c50e40298166)))) (q (q (q (w 0x39409140b38b72 0xb4c457415b80e6 0xb0e32488a28423 0x1a842ac42d3970a) (w 0xb4c14582971162 0x92445486451166 0x22645d688ad0c8e 0x293a169c8ab115e)) (q (w 0xb4c3ec438d8a42 0x65c0cd8841103a 0x119c10881770322 0xb4e25b84228423) (w 0x182a290c5cb0cf1 0x267c2ee87510f3a 0x185426985b7115a 0x14f429b86790772))) (q (q (w 0x1f343454a1d8af6 0x210455784ed149f 0x47407a8c290862 0x177433b856304ba) (w 0x22ac45685a90ab2 0xfe432288b30cb2 0x22a418788a1087e 0x227c32488a30c8e)) (q (w 0x11a45a584bb0606 0x2e522acc6a11766 0x265c52b843104e2 0xbac32184090e7e) (w 0x12142ac8593114e 0xfe421f830f143a 0x228c45488a1055e 0x19243238bb31166))))) (q (q (q (q (w 0x11a435086450cb2 0x84444f88af1132 0x228c27683968ab3 0x226432286491166) (w 0x5dc0c88841115e 0x2e2445143978ab2 0x190432286491166 0x64442083971162)) (q (w 0x15664578197103a 0x98c2c984b511f9 0x286c45689cf16ce 0x22cc5d382491132) (w 0x196432486451146 0x156445089dd115e 0x21040bb82110a1a 0xa5c0cd87d90322))) (q (q (w 0xe5c4588197103a 0x26a44d08c2e8ab3 0xac412482d50e22 0x1a9445988ad0cb6) (w 0xa5c2ac88af0d36 0x66c420881d0fb2 0x22c40bb8191032e 0x134c4ff4559872e)) (q (w 0x48402384390b53 0x9fc4d388a3020a 0x2e743da87bb1352 0x20743ab82970946) (w 0x38406b80e50c82 0x196c44c80cd1436 0x12144d648fd9166 0x10d4450862d139e)))) (q (q (q (w 0x1f241878a7b1362 0x13b43238b4d1152 0x3f407f88411146 0x269e02180f50eae) (w 0x26b62348b4b1131 0xabc4d68aa3134d 0x22cc47e811d0246 0x23f623488990c8a)) (q (w 0xd1e1e6834710d1 0x84444f88fd115d 0x8462ac83971162 0xe5e318863716a5) (w 0x4f22acc3a70655 0x134442048fd850a 0xcfc1e587d9031e 0x10cc07a811f00aa))) (q (q (w 0x265c4d48a81061e 0x191c3b187671152 0xb940bb84410a2e 0xcfe20f841d090a) (w 0x134628b89df085d 0x1f1a3b3c64515e9 0x48a4d6c65b1526 0x9bc34449dd80d6)) (q (w 0x277e4cb89a9085e 0x2b5a50dc3cf0c25 0xb0a50ec249079e 0x12544584a6d887a) (w 0xfe421e84d09527 0x192432288a315ea 0xa8c458849515cf 0x984584c1871142))))))) (q (q (q (q (q (q (w 0x229445780e101ea 0x2c22589c8990422 0x192413088a301f2 0x4740c5884101c2) (w 0x229458988af01c2 0x1342584c8990422 0xfe426e82a31526 0x210445182610302)) (q (w 0x1d5c53880fd01fe 0x3d4021807900d6 0x1f640ca811d0246 0x84445280e11612) (w 0x1d5a538c8a11132 0x48c07e810100d6 0x2104549c18f023a 0x2c4e08081209613))) (q (q (w 0x13425a9c05f031e 0x10f45ddc4dd01f2 0xc342b64c2987f2 0x30a41614c358bbe) (w 0x30a62ee868a8587 0x20740c284970585 0x228410888a514e2 0x39406b87568587)) (q (w 0xb0c4208b531526 0x2e8a161c8990fb2 0x22cc57a82af04e2 0x1914573889f115a) (w 0x22a432c85990b26 0x228c32188a70c8e 0x2bd42ee8c148fb3 0x1a7c34988ad1166)))) (q (q (q (w 0x18a4451843d0fb2 0x191c45486411162 0x18443db851c8fb3 0x125c32487d89083) (w 0x84445281851142 0x22b23ecca71103a 0xf3c26d8af513b2 0x1d9428e85170796)) (q (w 0xfe421e840d13de 0x125c06686491146 0x2fe24ecc1851142 0x22cc57a88b1052e) (w 0x1964322869f0c92 0x3d408f4a93830a 0x22842c98ae7004a 0x2e8c5368a929747))) (q (q (w 0x2a4e0c288a1092e 0x30a2536ca6d1141 0x22a44598af504de 0x1924323864515ce) (w 0x29b428e87631352 0x276454988ad079e 0x22940c288a1092e 0x2264538881d0422)) (q (w 0xb0e45787d90586 0x7042ad8659115d 0x98c10a86750066 0x3a45b389cf04c2) (w 0x7023ecc8990586 0x48a4ecc0330ab6 0x202536c11d0086 0x269c02182b91612))))) (q (q (q (q (w 0x22cc19f811d0246 0x192432288a315ea 0x2e8444f82610516 0x2d9c1318033042a) (w 0x229445780e910c2 0x22c444c82c30422 0x11ac45740818fb2 0xee41a942c38102)) (q (w 0x1b0e3618670867f 0x30ba0e0c2150381 0x1d8c3ecc9971302 0x1f6439f486187f2) (w 0x229c32182eb0812 0x144c1e488ad0b96 0x19ec33e848510c2 0x118c45188a107f2))) (q (q (w 0x10ec10888a508ae 0x22bc161889f0102 0x22bc22b87668fb3 0x20410888a50fb2) (w 0x1d8c31489de8ecf 0x17745578a4e8fb3 0x28aa453c98110c3 0x26044538997059a)) (q (w 0x195445742cd8792 0x2aea3b3c0810ece 0xc3c55a48ad8c86 0x191c32288a91166) (w 0xa8c40e8497030a 0x2294201846d1132 0x227c040843b0422 0x1d9e21287670586)))) (q (q (q (w 0x20764508463115d 0x20723b3c0810ece 0x1d9e040876707f2 0x1d9c4518457115d) (w 0x265c21747678102 0x269e18782c8903b 0x191c32288a91166 0x37c03581189153)) (q (w 0x228c45488a080d7 0x22c4457845708c6 0x204161889f0ece 0x2072040c211114a) (w 0x146c3d887630c66 0x20604087f88587 0x145a3b3c30f0865 0x81c5e147b1954a))) (q (q (w 0xc2c36f83a48ff3 0xe964d489970bc6 0x10cc36fc9eb0ad9 0x14fc31f89fc903b) (w 0x1f0e3e1860a913f 0x291a450c21513b1 0xbe420d48a585d6 0x10724ecc4591153)) (q (w 0x295c5904445888a 0x8d434849df932e 0x28ae1dc861093fb 0x103a527cb2d0d0d) (w 0xfe45cf4a7196aa 0x110c175840a9527 0x14fc2be854e954b 0x2bd61ff84d095cf)))))) (q (q (q (q (q (w 0x14ea584c48909aa 0x11dc2064b2187d2 0xabc47d447388e6 0x106c018841c88ef) (w 0x29ce0388a72973f 0x2e8624a86411781 0x11de29b869b08ed 0x2ad25d1c64711c9)) (q (w 0x30be24b8bf9830a 0x3e45a684ed1705 0x145a5c1c2dd05b6 0x10f426d8497030a) (w 0x19042518bc0986f 0x30e62fb86909783 0x30ee348823d02e5 0x30f626e817d09a1))) (q (q (w 0x11744e74c3f81f2 0x1a8c1f785389883 0x31160dc82669887 0x311e27c83d30a69) (w 0xb5e009800905ad 0x2e72624c1f1011d 0x1f408f4c4b852e 0x313e17c841e989b)) (q (w 0x462530c6a114c1 0x107a628c18f00ee 0x1072629c41d070a 0x1f3458a4bdb97b6) (w 0x2cb42b64c55955e 0xb7c16d85dd1342 0x23dc32d8ba318af 0x316e32288fa98b3)))) (q (q (q (w 0x175262ec2af0d0d 0xc9c21c4c5f870e 0x23f60aa88fc864f 0x315a630c2af1851) (w 0x110c5d04c63855e 0x31962e5855e9743 0x319e55083030ac1 0x31a62a689950c15)) (q (w 0x318a635c46b0ff9 0x23dc477865b0b02 0x1a6c35086a511f6 0x31b62c9865898c7) (w 0x1892637c5a51135 0x176c3ee88ef04aa 0x15b41dc83cb0792 0xb7c16c82db067a))) (q (q (w 0x1a6458b88fa98e3 0x23ec47b8a9b14fa 0xb7416d86990d3e 0x31d6157868a98e7) (w 0x15d2630c4db18c1 0x29ec3c2843504e2 0xb6c2ee8c610f92 0x318626d82df05ba)) (q (w 0x131263bc67504c1 0xf541ac44c581c6 0x13ec0844c79860e 0xf7417b83508213) (w 0x26cc52a800e98f7 0xb5e00782d694ab 0xb5a2f7c5ef0c39 0x41419342d791d2))))) (q (q (q (q (w 0x2952474c4f9064f 0x19c082832318f6 0x87e10f85d694ab 0x48a63dc4f30905) (w 0x19c1974c7d8336 0x31bc1ac834f0c92 0x2e0c46c4c6f8c8e 0x6445c1c8450c92)) (q (w 0xe1447d88f70a6a 0x27441ac869b0d42 0x84610885a500fa 0x23da63fc64911b1) (w 0x1a840c888fb1706 0x2e0e29985350d36 0x2112640cc631745 0x19240c888d91712))) (q (q (w 0x191447d8c810a76 0x235441088f70c82 0x2e0c25a84bb097a 0x2f02108c21111a2) (w 0x236421f842d13aa 0x2084637864911a2 0x12f41c288d511ee 0xb7416d84b50976)) (q (w 0x12f610884d306ba 0x1924410c1910a15 0x19141b0835d0a7a 0x238417b8c6e9707) (w 0x2394631857d11a2 0x23bc1ae8c590c8e 0x12f45c182af0d4a 0x1a8432288fb0422)))) (q (q (q (w 0x1ff425e82111706 0x12f614a8ab68423 0x2392108c21111e5 0x191432388fb154e) (w 0x23cc16f82db0af6 0x2a9e479865914ae 0x23ca55bc65911e5 0xf343084b8398b6)) (q (w 0x66c3ee8b898492 0x3e427f88448fbb 0x134c23f843505ae 0x1ff43ee853b0a7a) (w 0x236444d89d111a2 0x15b43c48aaf0c92 0xb7416d8b830bba 0x1e5c10888f305be))) (q (q (w 0x2e8c55b857b154e 0x168444d42d791e6 0xb5c477865908ff 0x8742eb42d791e6) (w 0x6e42af825f108b 0x15ec2be889b11c2 0x23dc32d88ef18ae 0x22d41578ba3154f)) (q (w 0x1a6c35086a511f6 0x846479821105ae 0x1a9416bc5a10cb1 0x48c07488b4956f) (w 0x15446a87fd0fba 0x1e5c6128341087e 0x15b43c48a570e5a 0xb6416d83310b02))))))))) (q (q (q (q (q (q (q (q (w 0x177432488d905be 0x191c472864511f6 0xb644e888d085b3 0x23cc44d82110772) (w 0xd0416b88ee8683 0x22d216bc8f31136 0x14b42988477154e 0x84416b86a10d4a)) (q (w 0x191c472864511f6 0xb64477434191e6 0x19644e885a111a2 0x23cc44d83410a4e) (w 0xb5a16cc2110772 0xb641ee88d11902 0x1ff2108c8f30422 0x846479821108d2))) (q (q (w 0x23743238c6111c9 0x1a2a16bcc5b0422 0xb5c63f42d993c6 0x9603e802485af) (w 0x3d4074811f189e 0x1f2453d84350ffa 0x136c1648b1511aa 0x22d4635864511f6)) (q (w 0x84446e82dd05b6 0x281a1a0c64911b2 0x31ac16b88ef0d3e 0x23ba1a0c34111ee) (w 0x31ca23bc2d708fe 0x237432488d90882 0x234416b88ef0422 0x11de23b86590682)))) (q (q (q (w 0x172c2af81b91169 0x226c638857f11c2 0x1cac3c38ba111ee 0x2a6c3a6875113de) (w 0x191c32b88fb11ca 0x236446a8c730c8a 0x11dc21d845708c6 0x84446e82dd05b6)) (q (w 0xd0446882d711de 0xb5e04580ba8423 0x1892108c2110ff9 0x7140f2434187aa) (w 0xc7618e835688ef 0x79a108c21111e5 0x112c20e447f83a2 0x35c3ff465781d2))) (q (q (w 0x1ff61f483588fbb 0x47244dc0670241 0x3a413148d1832e 0x9c018811e91ab) (w 0x239603e812091c3 0x9408f48ef88ce 0x23de0cb8118804b 0xd4220bc4170ac1)) (q (w 0x10fc492406f80de 0x306247dc911126e 0x281e34e835d07b2 0x3c00480130ec1) (w 0x3943b04aa7923e 0x8d43004b8381ae 0x2e860dc825e8c03 0x2e8e0e7824d03d1))))) (q (q (q (q (w 0x2f060188419060d 0x305624a865b1829 0x1b0260cc5811869 0x4c3d44c25892a) (w 0x30d64078009001e 0x4f262bc4ab18f5 0xa0c1004287850e 0xac01081e28507)) (q (w 0x5b6143816c8043 0xa1e03e84610245 0x46408e807908d9 0x1d0e25a874298b3) (w 0x8f611e83b50bfd 0x1ee21dac18f0231 0x27ac21945ff87f2 0x27d23dcc30f172a))) (q (q (w 0x10ca62dc49d052e 0x3945be4c618612 0x2cee59d857096fb 0x6a40d2830f0ae1) (w 0x31ae2c7885e98c7 0x21c2637c46316cd 0x154417282eb16ce 0x221a638c1a90346)) (q (w 0xbac2a8488781de 0x68e0d481a318e7 0x68606b80e50341 0x23e24dbc461136d) (w 0x5f624b84e302fa 0x195a63fc6491119 0x167c4444c81896e 0x15bc63185dd10da)))) (q (q (q (w 0x320e2bd81a9034a 0x21b443886430345 0x164c2cf8bb310fa 0x31c443e41a38af6) (w 0x217c2d2859b10da 0x222415789a10c52 0x1e1c4c987cb0346 0x15ec4408c830f06)) (q (w 0x191432c8647112a 0x223463f88750d42 0x3e44df883c8347 0x68408e4bb381ea) (w 0x2ecc41e80650322 0x22320d0c0f501f2 0x68e3fa81a308d2 0x225444084db0f71))) (q (q (w 0x20f60d286450c8e 0x21c402a84631441 0x1e243968add068a 0x2e5418783c901ea) (w 0x22044448441107a 0x163c2d0886d10fa 0x6942bd85a50b36 0x192443a81a310f2)) (q (w 0x3194444483d8fea 0x318c43e85810372 0x267c3a88787172a 0x21c443684db061e) (w 0x118c23588951102 0x196432286470876 0x1fd43248875107a 0x217c0d18879034a)))))) (q (q (q (q (q (w 0xa2c33f483d911a 0x16742af4bb38b6e 0x1a4c4464c638372 0x192443a4c71907a) (w 0x1e1c3e5868b09b6 0x1a7c44485dd0ade 0x6a40d282af111a 0x2204323888c98ff)) (q (w 0x21e4638889518fe 0x22020d1c83d0346 0x19cc12f4c718c8e 0x15f443e81b90abe) (w 0x1a7c44486471102 0x15ec41e888d10be 0x2cc42b741a38346 0x21f61c38302907b))) (q (q (w 0xabc13c81a110bd 0x6942348645112a 0x1fd43248875034e 0x320c32288948343) (w 0x1fd2598cc6b1102 0x31c2635c65908d2 0x31ac35288890bba 0x225432d82af0d0e)) (q (w 0x1e1c3e78b310c8a 0x22440d087070d8e 0x68632488750346 0x69c32083f90e71) (w 0x136c34241a98352 0x3d451047078cb6 0x217c13c887100fa 0x1f3c3e386c70352)))) (q (q (q (w 0x196c26d82af13fe 0x6942358645112a 0x21e43248875034e 0x1fd40d188910342) (w 0x22544d38880834b 0x192443a86450c8e 0x68443c81a510da 0xc120d0c1a31122)) (q (w 0x107c019885f0372 0x118c46a80e918a6 0x1fd40d281a110e2 0xf2c28e41a1911a) (w 0x6962fa83408347 0x218a0d3c3810ab9 0x119432c41a18342 0xd062338a148353))) (q (q (w 0x11b23fac4671615 0x217e08e811900fa 0xc0a431c45d0e95 0xf8c313486d8066) (w 0x2cb459248718b9e 0x1c8616f872090eb 0x87a16fc2df0a81 0xe145e0421f871e)) (q (w 0x4262268108871f 0x22a22a0c0e91705 0x11346234447888e 0x148634f852090f3) (w 0x2b2a440c58d1745 0x160c43448898afa 0x22360088be890d3 0x281a448c45514a9))))) (q (q (q (q (w 0x10fc2ff489586d2 0x219e00188668bff 0x1dda360c6410d81 0x19045e347778c86) (w 0xe5e31583969153 0x234a4d3c43f1525 0x18fc56848d381a2 0xd1e2c18346940f)) (q (w 0xb0a1d2c4e90749 0x110416642c389b6 0x28563498a5a859b 0x219a2ffc6430bfd) (w 0x127c454486780d2 0x229e26d88a69153 0xb321d2c3bd0749 0xc460642cd89b6))) (q (q (w 0x124c1ad4a2186aa 0x2d043904a55890e 0x824115827d0dfe 0x2d8433389870d0a) (w 0x267439c87310f9a 0x3044c5874d155e 0x1904108825b01ee 0x1bfa060c1a107f2)) (q (w 0x1a14104822b04fa 0x1f345b08667130e 0x10c43a68aaf133a 0x1b54358831101f6) (w 0x8ae0d082110da6 0x261c104827d17d9 0x26743e68b610cce 0x96e0d0874d155e)))) (q (q (q (w 0x16c433382090dfd 0x1ce43d287c70f6a 0x68413a827d056e 0x34c0a087348dab) (w 0x1f344ce8b6106b6 0xb7c36a86890f8e 0x96c216830b061e 0x3ec35b86bb0d7a)) (q (w 0x8ae0d0822b0422 0x1cbc23e81410255 0x1ad43c685c70bc6 0x1a14104827d056e) (w 0x1b645b08667130e 0x29ec12d899d0f9a 0x8ac4c5874d155e 0xfe432082110182))) (q (q (w 0xbb4175843f16c6 0x1e92060c1a105ce 0x3dc13a86bd05be 0x10bc4c38311061e) (w 0x8444cb89a9085a 0x304206412b8342 0x4ac3da873f0cd6 0x10fc32082eb05da)) (q (w 0x16e42f540c187f2 0x18f4381879505be 0x9d413e82b70412 0x199c335830b061e) (w 0x10bc4c386850b62 0x265c4d487bf085a 0x304204873f0e8e 0x6841fc843f0c82))))))) (q (q (q (q (q (q (w 0xbac59784088183 0x28e2095c3f9087e 0x228446a41418966 0x82623180e916ce) (w 0x15742af838510d9 0x8ae2c985cb0a42 0x18ec3358abd164d 0xc1212dc6410c6a)) (q (w 0x1b0a13ac0330ab6 0x15b213ec3c90b72 0x11f629f82df861e 0x1a02259c94f17a5) (w 0x14ca2adc5d10542 0x17522c9c3e908b2 0x1d7c27845c78702 0xc3c21844f18dfa))) (q (q (w 0x5d40c5813c8ba3 0x7c543463b82e6 0x27bc20684090cd6 0x34a31ec1a1133a) (w 0x34e0d086b10da6 0x472340c0e513b9 0x2352358c0ff01ae 0x24e20e0c0e90382)) (q (w 0x217235ac4e309ba 0x1ad635a884d09b6 0x3e427682b914cd 0x1b560e681e28da7) (w 0x1eaa36cca990fbd 0x34a390c10101fa 0x2c9239ac0f701f6 0x86c141475f93c6)))) (q (q (q (w 0x284c0ae815f0476 0x1ffc5fa415d82de 0x14421c415f81ba 0x11c21c4283809a) (w 0x2cac345478d8086 0xddc2de8a2c8f2b 0xdde0d085510a9e 0xc62037c2fb00dd)) (q (w 0x13a451648a18e46 0x2ca24eec1a109ca 0x6840bc49e38342 0x284e0d08b4082f3) (w 0xff2000c1a10001 0x68435e43fd8342 0x1ade0d086b68d7b 0x1c0235dc1a10d75))) (q (q (w 0x68438147018342 0x1bfe0d086fe8e07 0x28b20f7c1a103dd 0x112c49a41a18342) (w 0x118c4024a2d9026 0x252a224ca2d0892 0x200a516c58f0b36 0x248252dc91508ae)) (q (w 0x2482533c9250d3e 0x1c02543c81108c6 0x19244994a938d76 0x296e2248a5a9533) (w 0x2b2e2d2807d03d5 0x2b4648883cb0fdd 0x165c48783c912e9 0x15f441e4b0b8b3a))))) (q (q (q (q (w 0x48241ec53f0bba 0x204c3f6819500ee 0x13a43454b29906e 0x2cbe1e486109657) (w 0x2cc626a84871825 0x22925a0c4db0d15 0x191c4b148a58a7e 0x18725c1c64516c3)) (q (w 0x34a5d1c5cf07be 0x7c0a380bf007a 0x1024335842d1316 0x27bc4ce8a7b081a) (w 0x305438387c70f92 0x190c1fc82110cb6 0x1af41ad4bc189b6 0x2fc01e8393178f))) (q (q (w 0x262c289801f05e2 0x1dac2068409085a 0x1f243e689ef14f6 0x136c32183f90f8e) (w 0xeec185833c97a7 0x2fb60c28c0697d3 0x1c2a58dc63f1635 0x15920d6c579035a)) (q (w 0x2fc06941bd837a 0x136426a87328e17 0x89e11385ea980f 0x48a60ac2e7178d) (w 0x311e18180270062 0xbec07384610845 0x1574436855e98d7 0x982436c5b306c6)))) (q (q (q (w 0x3844074c7181d2 0x196c26d80c098ff 0x48406281228183 0x320e32d89a0818b) (w 0x32162d982f90ab9 0x682643c5dd0165 0x16640d44c898b82 0x322e32289728353)) (q (w 0xcf219fc309067d 0x3a43fa4c8d861e 0x228635e88a0991f 0x18ea648c0f7085d) (w 0x18ee005804d0096 0x95a5a3c04d168d 0x191c4b54c9387d6 0x20cc151896e992b))) (q (q (w 0x123c2508732992f 0x157a64cc6b701a6 0x7fc0fd894f13f6 0x31fc41949fb8b66) (w 0x326e25b8b9e98ff 0x6c264ec04f065d 0x66c12b4c9f803a 0x328e322896a9943)) (q (w 0xb344b3825507e5 0x11ac48f890b07f2 0x1954498880f08c6 0xd8c2da850d0c92) (w 0x32544ad85b306d2 0xb36651897312d6 0x25041f9c469101d 0x321a166c96b059a)))))) (q (q (q (q (q (w 0x259c4b78c878afa 0xa92652c6a50d42 0x48c130867502b2 0x235407489cf03ba) (w 0x231c32c81ff03ee 0x1c40db81e6994f 0x98c07082a49953 0x7fc0fb8cab84be)) (q (w 0x128c12d8c00995b 0x3844198297164e 0x62c152425b819a 0x77412d812304c2) (w 0x196c5b18855195a 0xfe40ff81f712de 0x1e54576890a83bb 0x15f4453807709b6))) (q (q (w 0x259c12b89410bba 0xc1c0ee869f0d42 0x150c29f86431952 0x24c41fc88c713f6) (w 0x329c48f82af0c92 0x7dc166880f0cb2 0x256c11f836303f6 0x328c4b9896b192a)) (q (w 0x1f4649835883bb 0x10fc4a0890b0d4a 0x32a448f8307087a 0xd8c0fd81f7194e) (w 0x24c44fd85430cb2 0x25ac0ee843b0c92 0x77645588c7101e 0x7de18a80fb1685)))) (q (q (q (w 0x31fa12dc0e11065 0x123433342cd830a 0x192449843638cba 0x10fc1fc8aba95db) (w 0x2aee25b891f0c86 0x25bc3508bb5090a 0x2cbc30689410b72 0x1e0c52b89ef0f2e)) (q (w 0x242c2bd823f05be 0x166c4a7853f0b4a 0x22ac2d089670bba 0x256c651897303ba) (w 0x7764b58aed192a 0x6825a1c051065d 0x7ec0ea4bb58bc2 0x18ea600c1dd192a))) (q (q (w 0x5f447c885509a6 0xafc41980f1055e 0x7ec32282a312e6 0x2c4b5836d03fe) (w 0x100c0668c010006 0x7740ed89fb0c86 0x3c4656880e81e3 0x325a078c1dd03ae)) (q (w 0x3c60788497092a 0x5f648f88d5101d 0x3c60ee81d701e2 0x1924498843d02f9) (w 0x7740eb82cd01e2 0xfcc32c40f192d6 0x32940ee81db12d6 0x8fc3228973055e))))) (q (q (q (q (w 0x7740ed89fb12d6 0x97a0becc9512b6 0x75c0be894101e2 0x7740eb826303ba) (w 0x125421e851681e3 0x74c07888c682fb 0x3c664a81dd03f6 0xfe44ad88a71915)) (q (w 0x247c498890b0c8e 0x118c22b846b1282 0x3c430f896708d2 0x203c32c85b30b6a) (w 0x74e3228973055e 0x26044a7899915b9 0x242c43683c9061e 0x76e48f83f9087a))) (q (q (w 0x1e7c06380670e1d 0x62c0b7811d0242 0x3d407c883310aa 0x29ec3b5898b186e) (w 0xabc34587c90f9a 0x10f40ed846b057e 0x17740ff81fb123e 0x1a7c4b3864712b6)) (q (w 0x136c1b683690a12 0x1a4c4b986491262 0x31e0e986a11282 0x231c0748c77139d) (w 0x31e0e980c708c6 0x1d8c3188a5705bd 0xf242c0851b0ebe 0x203a0edc4db0bba)))) (q (q (q (w 0x121455640c7818e 0x3a458a841d0f9a 0x18841dc896f08c6 0x74c28680c70d56) (w 0x136c2d985b501e2 0x19144b986491262 0x1d8c4d48b1483bb 0x77448f84950a26)) (q (w 0x1aac31083b912de 0x3c40e9850d018e 0x24c426d85b30b6a 0x3c632289730c92) (w 0x2f6c0e08159050d 0x32144db89cf04c2 0x110448f890b01d2 0x24c4078843b087a))) (q (q (w 0x1434063836d0c92 0x96c13040f1918e 0x25bc463828b052e 0x27ec04041c1818e) (w 0x267446381c10fbe 0x256c1578c830f8e 0x196c35289670c8e 0x3c44a0869b12e6)) (q (w 0x31e063896f03a6 0x203a078c1af03d5 0x1dec2a640c7818e 0x260431b82de8383) (w 0x1c1c3e48a7b0f0a 0x136c28941d389b6 0x25020eec3c90882 0x27bc3b581dd1576)))))))) (q (q (q (q (q (q (q (w 0x121423e87830f12 0x19144b98aed0bba 0x256c2bd85b30cf2 0x242c2cd894f0b1e) (w 0x31c2d089670b4a 0x183416389a083bb 0x26743cb87cb0fbe 0x16e43c18a570f0e)) (q (w 0x2bb20fdc65b0bba 0x25cc2ee81fb08fa 0x15ec0ee896f0c8a 0x16844b385a51216) (w 0x163c4ad859b129e 0x2b9419e41dd818e 0x38c26741ff8a9a 0x77212dc41b083e))) (q (q (w 0x31e06388ab0ca6 0x6820edc44103b5 0xafe2de81dd8b76 0x199c163cabd1159) (w 0xda653f8b24859b 0x1f2431b878505bd 0xc3c2ee8b2506d2 0x1544613854c86db)) (q (w 0x137c2f3868487e7 0x16ce2468bea8a13 0xaa45ec45b585d6 0x18ee2f186108553) (w 0x2c92329c4010d6d 0x2d444d046858cb6 0x217a3afc5dd0e1f 0x18c42b7480f81c2)))) (q (q (q (w 0x215607d86b69067 0xc0a0fbc1c903ed 0x6bc0f14027804e 0xbac4f6486d838a) (w 0x31e063896a9157 0x231e1d083950c21 0x102247cc29716ed 0x129a1bcc2f106f2)) (q (w 0xcba253c70d0eba 0xd4c05c83b30132 0xd6c2da83188767 0x171433443198e46) (w 0x19a632f86688b6b 0x16d2386c2490c25 0x1a8c1a04295852a 0x16d6033876c8683))) (q (q (w 0x2f1a334c28f0cd1 0x1c8e068848f0942 0x1d760c8819b0fa9 0xe4e1c9839d0c15) (w 0xad2485c2e706b5 0x19841ad42b58cc6 0x247e3458689073a 0x1022498c6770ac5)) (q (w 0x119c590490b9216 0x253e0c888189283 0x1c8a4adc0f70861 0x31c1004723819e) (w 0x1ece06387b28403 0x2b0a35fc0c70d7d 0x31c5694967818e 0x25be0638a8892d7))))) (q (q (q (q (w 0x2a3a4b9c0c71529 0x31c0044999818e 0x3e063800e8013 0x13d2009c0c70025) (w 0x31c50044f5818e 0x27b60638bfa936f 0x2f7a4fdc0c71839 0x31c4484a01818e)) (q (w 0x576063815c9123 0x1e92063c0c70359 0xdc428e41ad84b2 0x34c35e818506b6) (w 0x1db21b8c01f0422 0x2a2608e8a7f81fa 0x1eb20d6c65f0359 0xaac3804a8f8012))) (q (q (w 0x2ab60708262952b 0x19e41f483dd0ba9 0x2aee34b89e90a66 0xcf255ec9ef1159) (w 0x17421cac39b072a 0x168c3fe4ac393aa 0xe3c2994ad380fa 0x2b762d183e90ffa)) (q (w 0x2a3e009800f151d 0x13c2572c1ab04c5 0x11e631884791796 0x2bb64cc82bd1871) (w 0xaf41004b2184c2 0x2940b68172978f 0x334130416d8202 0x2f6e06786bc9797)))) (q (q (q (w 0x1fd25efc5890ac1 0x1f44354beb832e 0x172c2b24bfb88ce 0x1a545904c018b2e) (w 0xc461888430983b 0x2b4a613c1910fe9 0x14fc2a84ad388ce 0x1a4411e81729873)) (q (w 0x8f6100864b0576 0x8f611e82bd1875 0x20aa188c0fb0621 0x1f4a4a7ca51129e) (w 0x1f523e9c18b031e 0x1f4e3e98819032a 0x2f723eac0770245 0x7a2576c69515da))) (q (q (w 0x15525eec2550b46 0x6e45ef45558b72 0x1f4233811e97bf 0x31de04e80b09877) (w 0x31fe12682530401 0x19ec31382351331 0x2e8e2e783df1746 0x266463f85f70c45)) (q (w 0x19e433d837f053a 0xaec1444c858b9e 0x203e0c5880e9917 0x14e0e680a300a5) (w 0xcba649c7ff1275 0xd441ac804f0b22 0x57264ac4fd0a52 0x88c16a41318262)))))) (q (q (q (q (q (w 0x36c07587a882bb 0x1a41a940db8fe6 0x1fa43ee87ae81d7 0x88e032807700e2) (w 0x2b4a3d7c467137d 0x168c3124c9785ca 0x16742e34ca387d2 0x1f4233835506a2)) (q (w 0x2b612080ac8b8f 0x2a462af828b1521 0x242a652ca430a9d 0x462485c7230d7a) (w 0x4c2653c0650202 0x33c485413181fa 0x1940f1490b81a2 0xbb460a4cad839a))) (q (q (w 0x32be4b58260982b 0x4c2548ca9104cd 0x266413041318022 0x2e864cc8ba09963) (w 0x32ce16f86311341 0x8c64cc823103c5 0x74465ac58903cd 0x1ebe03e87ae996f)) (q (w 0x264c4f7853f06f1 0x1a8c1ec85389973 0x32f62f2860c9977 0x32fe1878b450859) (w 0x3172660c0650eb5 0x3845f54cc39352 0x17444f58b9497d7 0x27044f585d0998b)))) (q (q (q (w 0x331e19888c310de 0x472664c46513a1 0x233a665c19708d2 0x87c01a4ccd8c8a) (w 0x1ede3db8610843f 0xfe461b84971821 0x8c612e82309823 0x281632d82971409)) (q (w 0x1284178808708f5 0x17942f18376810f 0x332223dc6310cc2 0xcfc28e4ccf8d36) (w 0x11ac472433f8862 0x334632388c291cb 0x26e43ef4cd3964a 0x1fb44ba88691373))) (q (q (w 0x257a66ac24b049a 0x335e0e281cf198a 0xa2c4b58cd503c6 0x23d40db898500e2) (w 0x3d444780fd0202 0xb1c5ce4cd99026 0x20da66dc2970946 0xfe44878cdb19b2)) (q (w 0x33665b188590cb6 0x204a5eec07b17b9 0x337e66c8cdd97d6 0x28140668c271025) (w 0xfe466c8cdf106e 0x23d2613cb6310b2 0x262a66cc0fd0202 0x251262ac4db18aa))))) (q (q (q (q (w 0x309e07a8c55184e 0x4640388af711e9 0x204c66fc0e1194e 0x6365b18859031a) (w 0x634670c80f1025 0x2d8c42c84250806 0x30dc4a2418d984e 0x243c3df8c3b0ed6)) (q (w 0x336c33580cd1026 0x20dc14b84a3140a 0x309c32d83f9031a 0x78c12685a6831b) (w 0x257c66281c51952 0x2614038896b0c96 0x150c4478cd9036e 0x1f5a613c90f01ea))) (q (q (w 0x204a654c3db07ca 0x25f41fc8c27984e 0x1cac02a834299c7 0x6bc0e2875103c6) (w 0xc3c2ff8cc50ba2 0x9344b3858d12be 0x150c1fc869d0bee 0x1dc3f64ce585d6)) (q (w 0x6bc3ce81e310d2 0x1f7c66a810f0f7a 0xe6c37c831899ab 0x262c18885d10396) (w 0x265c3a382790862 0x1dfc3ba877d0d8e 0xfe431a86310a9a 0x335c66a431985d6)))) (q (q (q (w 0x16e458d849f0632 0xa7c1108ce512ea 0x223c1fc828b12d6 0x38415682610cca) (w 0x338c08688590633 0x3d44be84250422 0x4360c68cdd121e 0x337c42c80f90631)) (q (w 0x25f44878813032e 0x634108810d19ba 0x13746138858821b 0x1d341fc80f51316) (w 0x125448782eb1812 0x68e0c381a28633 0x30243b283191652 0x100c487846d05d6))) (q (q (w 0x251424a813f084a 0x18d612681ea8633 0x8d401046f98b46 0xb9434880350472) (w 0x9fc4c5840909a6 0x19c43da87bb132e 0x1be44ba86af0b72 0x2614145896b057a)) (q (w 0x38403e8cd9036e 0x1254332888f07f2 0x8e640980f5128a 0x1be626e818109a1) (w 0x12541fc823910b2 0x8e618c80f5128a 0xc6612681cd03d1 0x8e4212840319c1))))))) (q (q (q (q (q (q (w 0x1be607c86f88473 0x12541fc823910b2 0x6344be810d128a 0xe6c32e84f0821b) (w 0x1efc218898b0cd6 0x30243a385c30e9a 0xfe417588ad1636 0x6440ad8cd88473)) (q (w 0x243c2868813139a 0x128c07a82390737 0x8e60b082970a1a 0x257c1878479133d) (w 0x1e0c3df866b0c96 0x30243a385c30e9a 0xfe417588ad1636 0x1dfe4be81610a1a))) (q (q (w 0x8e43bf87af121d 0x257a11cc2970946 0x174434e823f10e6 0x1c4c3a6897505aa) (w 0x2c6c60485b70b72 0x2c423bfc3f905d6 0x21ac17283091812 0x21ce03e83f915a6)) (q (w 0x9fc0cd8b650fe9 0x19c412487bb0fda 0x21cc4ba85b915aa 0x5ec3bf890f1396) (w 0x8e442c80f9055a 0x25f41fc82971026 0x84428688370946 0x257a11cc10d031a)))) (q (q (q (w 0x68432582ab02ba 0x2fa45f68bbf09aa 0x1c9c3b287830f7e 0x1d1c2e285c30e26) (w 0xbac4568b1b1812 0xa5c0c284a307f2 0x264418a895e82bb 0xc2406782e506e2)) (q (w 0x1dac2188b270812 0x1efc1dc899704fe 0x19c436187b50f76 0x134426c8b09052e) (w 0x1dfe0c284a307f2 0x19ac469863117a1 0x14743bd87bf07a2 0x10243b287450e8e))) (q (q (w 0xa5c0c284a31812 0xaac12082d490e7 0x1d8c38d81ad0342 0xfb428e87ed0ede) (w 0x71c0d04b118772 0x26743c38bbf0ae2 0xc24218874d0ea2 0x2c44325835312be)) (q (w 0x1bc443982e50a8a 0x170c4ba8c070b46 0x13643bf85b90b8a 0x128c1fc84d11612) (w 0x243c03e8297030a 0x20dc11c894502ba 0x204c108818d12fa 0xbcc4394545821a))))) (q (q (q (q (w 0x170c60386f10d6e 0x136426a83f90b8a 0x2c9c1b884088de3 0x1eec3df827f0ed6) (w 0x135426c86f10ce2 0xdc614b84a307f2 0x1c041cf805d0159 0x1fb41dc8b110d96)) (q (w 0x17141a980010d76 0x19c417282f318a2 0x26744548c0916ca 0x197c18486d113de) (w 0x1dbc3b286310cba 0xdc40be89f50d92 0x128c1fc86050b46 0x243c03e8297030a))) (q (q (w 0x20dc11c894502ba 0x204c108818d12fa 0x3ec07b80f5021a 0x63c62c405d8a8a) (w 0xf3c13f87ed16ca 0x16e433886c30f76 0x151407a805d12ea 0x128c1fc84250806)) (q (w 0xa5c11c8945030a 0x1760868813106e 0x61402e8bbb10b1 0x43441b84a307f2) (w 0x216202ec239128a 0x30ac40940ad987e 0x28f20aec97b021b 0x13dc04e87d71332)))) (q (q (q (w 0x1a8c1f78afd09fe 0x23a0c6c88f1886 0x2e4058802107ca 0xa8404e824b039e) (w 0x17940e540219332 0x18e431882790d0e 0x8433f85b70a9a 0x13c439982af0dee)) (q (w 0x262c2e8839512be 0x26a4395877b0622 0x1cfc3a286c7132e 0xfe4175840f0e92) (w 0x72e4a28161111e 0x243c11cc39b0f5d 0x6344ba81cb06e3 0x60c3f6881300ee))) (q (q (w 0x20dc0a484a1091e 0x25144bd817702ba 0x13fc3eb4149890a 0x17fc4368cc4873f) (w 0x9341fc888112be 0x31c2ac862487df 0x7842ff895f0be6 0x23d406b8263035e)) (q (w 0x9341f7807100ca 0x223c2128999053a 0x13fc65d40c7921e 0x156c063867c87df) (w 0xd060c883410d46 0x27bc188890b081d 0x1c443898997074a 0x3c42ff454587f2)))))) (q (q (q (q (q (w 0x223c010895f0b4e 0x1dc078c90f0a86 0x64411f82490fda 0x151416a455992ea) (w 0xe0429c4545855e 0x1a5c280881b0cf2 0xa2c2ac85448a03 0x243c1758975106e)) (q (w 0x6841168b888ab3 0x1b441d2879d0156 0x103c3a4873f0e8a 0x52c149828d029a) (w 0xfe41e682490a8a 0x3362055c48f0942 0x31440a5c267036e 0x1dc06681ca829b))) (q (q (w 0x156405587ed029a 0x123c250890f05d6 0x14044be8975106e 0x251424281910682) (w 0xcc411c41cb8a86 0x57440989450396 0x7aa0a4c97b0292 0x8412e824b0b4e)) (q (w 0x1494554415d9332 0x2aa20e5c24b0cfa 0x2c429183e51892 0x2640ae81cb0172) (w 0x140406b80e511ea 0x1dc0c68c51137e 0x1ebc0c88c2b111e 0x97436a88f482bb)))) (q (q (q (w 0x72e08c80d701ca 0x21c2054c1370151 0x2a413187d703c2 0x1c403288f501ae) (w 0x223c4cc824d0396 0x19f44bd86a30322 0x6444bd86a307de 0x1404055897c8153)) (q (w 0x1fb40c180a912ea 0x20dc48782eb02ba 0x204c0c88c2b0f5e 0x844242814901ea) (w 0x2ae4a2897b0a86 0x15e406381d704bd 0x16342f88a650c4a 0x10c42e8830912be))) (q (q (w 0x243c456873f132e 0x1f5c27f83d91282 0x1a8c1a084ab0976 0x3c209bc19107f2) (w 0xcc40a689990496 0x57466c839b01ca 0x30ac2a1888f00ee 0x17940ee40f18322)) (q (w 0x184c149828d09ca 0x1e7416a898b1712 0x1d1438d8997074a 0x22b41e687490e7e) (w 0xabc124818307f2 0x20dc4be87ed0293 0x844615850101e2 0x25d41b881910a86))))) (q (q (q (q (w 0x192c39440f1826e 0x19ea0ebc28b05aa 0x75c0a4897d0d2e 0x9241e686130b6e) (w 0x1e743a4871b0306 0x265c2e8895f0e8a 0x75e1fc88ad0e7e 0xf6c04f80290299)) (q (w 0x75c3f680770042 0x12ac25d88370fae 0x17444af80f1097e 0x223c108813712ea) (w 0x22b439f89970322 0x2a2078c3f906e2 0x2a60c8897b031a 0x9340c6c5f90c45))) (q (q (w 0x23d20ebc9990cee 0x77606b80e502da 0x13fc1ec81d704c2 0x2a425584bb0fae) (w 0x644615888f0d46 0x2ecc309422d92f6 0x60c12483cd05aa 0x5744be87ed055e)) (q (w 0x30ac41b83710a02 0x2daa0aec9750322 0x314408c87ed00aa 0x12ec3eb84ff03ba) (w 0x8b44ba815d0956 0x1e7407880f51856 0x1d243a2871b0e56 0x6441b882eb115a)))) (w 0x25144bd854307f2 0x3362055c8130156 0x3c6151880f130a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(16,2821358725909529979595734925409105125244543112),(18,68916741616796746657218708),(19,954875284611965065),(20,66800826099900788803485832),(31,12027664488512367419431),(41,59848285192545700758487175),(46,337590185197012332567005652920628138401877),(53,5903665252851260727429),(55,65289853509024612403519621),(64,168),(67,19275854672725841474703588600423022609),(84,41210956487186387389572668906791944316),(85,22655293826126763213828075376114197535166930018389),(86,614066015634506124052088373277),(89,314474553079809160784839688240),(96,38388006895682650913808457),(97,10404368998033204142103),(98,972865490711109768),(99,1569464773578726377482078180259307427041657197038263771158),(101,968373436358566035),(105,2435096330065307287556),(109,815235105438089244),(117,70125372288515545213771911),(120,42041865958941493048282514720147349657),(131,314474552489441286234153926688),(132,1013428127148531847),(134,139104865394845),(135,309521886228262385869476298788),(149,2353017036080536666313911580565512),(150,111225344864159682825683021),(151,1270082716897075218),(152,549711874266461908909560070291),(155,189339732056220550038045134345731017379922945264754710),(160,1153060607526084765),(161,16783410208714565355257269412828520470),(162,314474553079768619037713752093),(164,95043005503199350625267999360711514274393892296245265),(165,614075085677553054362503405716),(166,614075085677553054362503381137),(169,837758051981418645),(173,7969898762884168753285),(175,7969952816526467080339),(182,4503234736435614099234905578946695),(188,3166850113202627131669033295454382120826470417),(190,106390084249006641502658592),(198,77380144848943670346776751),(208,262470492037476332793191841836),(209,12986944727638820331537),(210,77380661380308926490812592),(211,1044961021658767556),(212,1153058409174278345),(214,15237573618615762698299),(216,160531650748420),(222,8707908163811694452869),(224,128452648465125391567962180),(225,1026919682631049348),(229,41209901692934975640220470202921566344),(233,314474552969101674194794111049),(234,126455515504774),(235,42540427911500931567403969048862859426),(237,38387564200849228427763744),(238,41210571104068828448885010119166992533),(247,1769972931565568044),(251,108211478896886720471162887),(253,108505778346419773464436837),(255,19275996696640531701773554442528407620),(256,102266259734690),(260,9187528004530670469273),(264,67),(266,12148121748),(268,9445872508401712857269),(271,623994324093648022934819766405),(273,6678482547141717557264),(274,1720444884831576111),(275,13503521126143398363185),(277,9335174030110769184968),(280,5131922579947303091869184766943368),(286,5192928280498603478425379494158486),(301,623989487689483388551498858649),(314,1049450876786745509),(318,20771540473458311942415104560675127328),(319,3449173),(320,126035017979635242799349786),(321,999917878961823879),(323,7859218291844841676948),(330,14020088513050675290157),(340,210015244632123),(346,1720444882952609823),(351,2292182188181463838263381710028846),(352,17047216286),(353,314466089676631058704939343894),(355,115153910974975868154822729),(356,4686035998007800537158),(358,20771662175345689855908208085115224137),(361,9335065929974743072916),(363,62871706577752443885592712),(364,314470019017617729175188652064),(367,108202919607636519910301769),(368,887298196832829572),(369,896305396087570564),(385,954875284611965060),(386,1026932878649892996),(387,1026937276964839556),(392,12617969311018801242119),(395,13208337187768711651407),(396,8892375574860163776647),(398,70126220906302428560302216),(403,8191327264457945718919),(404,1035945575865450695),(405,963883583378350214),(406,1035941177416278150),(407,1035945575865442438),(415,32156849764524250268752290359159942608673808056342),(416,189339732056220556518275027473055810770013235331112982),(419,309519165702387841792242491400),(422,72544146368541726703468748),(429,15053020595190753755202),(431,923326993851793540),(433,14020088509751603454037),(434,932334193106534532),(436,2576168111189302633407583976308806),(437,986377388634980484),(438,2576168111189339567431426643779657),(439,119860593524899),(440,74961702666184630088179784),(443,32519705027659348935003224510071125509804759826468),(444,59157542118927522824365464420080042061),(452,887303695062114436),(454,1139534415749677217),(455,125359158239381),(457,13577312604388730724423),(458,99135754559057272326660164),(459,309517654471344368206515503124),(463,9150598493086273863839),(469,1144046262788169902),(473,315820256148460409418912161102249963167880),(474,5866753748655930482824),(488,2271892346101135253292025345753104),(505,881501563836135678651706933252),(510,262468981064678267941168398340),(517,12544200349672429617172),(521,2352999702199755993894608833871892),(523,8560320693827206938773),(546,1013430876867567764),(547,1031445275377049801),(548,14564368470),(569,102762974739760578751537172),(571,1044931881915940903),(572,3992004913288940323454209287984094064637657118),(573,3969705529220080230447902867665616723513917476),(574,108202919607636520111628361),(575,8560329674634894049415),(595,2515281263158786803703400460992540),(601,1026940575633997924),(606,14020088513050675388461),(610,1139529467276009625),(611,9335174030109158318237),(614,1135030266232471708),(616,240188780772721991280060792854),(632,2555846082366163931527589801771038),(634,1148541615004549255),(644,14093884496543895789647),(656,1139547611097506012),(672,815235655193903188),(682,881451091183207301929778053156),(685,9445872508950931742893),(713,77380144799411771899814089),(724,210021687222394),(728,210015244607582),(729,102763306875729497698246724),(730,76169742915970285777748092),(739,4868365156464516008258654713487513),(740,13429788193594314162220),(744,103366958002694580072947734),(746,1080994217999302828),(747,1135039063399170220),(748,1135037413527748780),(757,13503521126143398363182),(758,14462814868921438027822),(759,77380661380311127192035536),(766,1144046262788341934),(767,31133566489239492302766102),(768,1144046262788145329),(769,1144045712428351662),(794,8892375574860164006024),(797,111225861386504544165945392),(798,312047864918742110069964463629549589350593176681988102),(809,14647106653327127003140),(811,990910129817165977),(820,1711436585663037499),(823,2535603290470878943056945564057636),(832,7969808679346279424133),(834,14093884498193834369118),(838,103366241001625),(856,7969961813278951940243),(857,102765963206876661629493330),(858,1144031963700273247),(859,1787965337157812228),(860,314471832406338143370275766292),(861,1823994134176776196),(862,1842008532686258180),(863,77682782190775287533609096),(864,126035128795223068785541180),(865,2535588435190149223542019976560672),(866,309519165702405864438230491172),(867,3547447),(868,240188780772721991280061104160),(870,9998612718994336612418),(871,556749474090244277097970156648469169831942),(873,14094852773211552800799),(875,10441334576763365851202),(876,63145550647122476797166260155119534116),(877,3350811),(878,3416349),(879,12654961887705280823366),(880,3547421),(881,3383583),(884,3514655),(885,3547423),(886,3350817),(887,3219749),(890,3350821),(892,3579082729849721864223),(893,13134604256868827963428),(894,14499618272979467206722),(895,1783483730447679532),(896,1819512527466643500),(897,1842030525603495980),(898,3383607),(899,14093884498193632993367),(900,2109625641027444646751467171266582),(901,2435096331165020241924),(902,13577312604388730732561),(903,7748766872050630666602952947974206),(909,3547457),(910,3252551),(912,8264857501485405077600),(913,262471398990104467994314973190),(917,3481929),(918,3514697),(919,14942340130748496445506),(920,126035018123768025208995866),(921,14610298737421724516418),(922,3210030721795574898692),(923,80273342496875),(924,15385134060406556999730),(925,15532708012996233412658),(926,1139542110049312935),(928,2941269),(929,1013428677710029001),(931,3514709),(933,1139534415280119956),(935,314470925933343354736590848032),(937,77380587521266241387438240),(939,92368775725188),(940,1026900988382969956),(941,900800198816596040),(942,1013398437112299536),(943,945894393560867997995703517246),(944,954843394345042004),(947,103366958029716727928528918),(949,3514721),(950,1134987379439861884),(952,1143994578694602878),(953,1080944183911415920),(955,1032474637598514425730978979908),(956,3449189),(957,3481957),(960,38388006967746293205008422),(962,3449191),(963,3481959),(966,999917878961578119),(969,963850593599782998),(970,314470926191642825358326612016),(973,6896653167013176647705764871946308),(974,3481969),(975,972865490711134341),(978,15237560107816880586802),(979,1035908187637710950),(980,83572682702980),(981,1008886589873487968),(982,98965845491844),(983,8301940149613803806870),(984,314473645795076575262272897056),(985,4422080338314117699579800034803847),(987,13023910283276955811888),(988,255046176938117856474140295190),(993,14130714927699797540944),(994,125907236061293),(1001,725163654659670032),(1002,7969754636150751002769),(1003,136354073264332),(1004,106692389580958586249076818),(1006,1031423831812808851),(1007,14020088513050473963580),(1018,8301940149613870915732),(1020,307042983687519092713074475045),(1022,72846340934460285912645768),(1023,125906229469332),(1031,41210611658986026595257866497658396822),(1037,9445872508401713119436),(1038,2231322579063310946033274303594518),(1040,628941550262556261794629034137),(1041,574473093641759578005508784260),(1049,13208422760010325221414),(1054,38387564200851427920691238),(1055,689133764974657566),(1056,2292184663456931934276724996833312),(1058,1135039063399170237),(1059,703187724824897537175839735820),(1066,14647106643978392584196),(1071,5030592243528567645568295047970964),(1072,12655038453846748414014),(1073,1139534415078301844),(1075,8523422693281852891271),(1076,13577366650332836864017),(1077,72846082639502610793832584),(1079,1035937877538299975),(1080,77380587593332632860598448),(1082,13245334269153927553118),(1084,8302025743298712903840),(1086,1067469673342738564),(1088,1085494515534733448),(1089,1080990366486749295),(1090,9371972920119111884869),(1091,117110136447109),(1092,13208440776058035019846),(1094,7969952817076222886035),(1096,8449622213886123122823),(1098,77078319244940828349309135),(1101,7969898751338826875015),(1102,98966516506685),(1103,107599010140684363347304516),(1104,252563344724350999821138575364),(1106,19275915564526236647572706930163220500),(1107,314470925933356879280844906558),(1109,881448370657337257603008897060),(1110,102762421323925919114084425),(1115,77380144799411771899838671),(1123,13577312602189103489072),(1128,8302007697010741919892),(1129,2048751176628746425861783922286597),(1130,117110136406169),(1131,210015244501051),(1133,2109610786955935926285395390889992),(1135,8458230324885248585012813404741700),(1136,972885831676248197),(1137,1720444883154198590),(1138,9187383865151929393302),(1139,500954135271351083851130873670385296343072),(1140,8302007728900203028615),(1141,38386973850990726257033248),(1142,102764192319443386287931460),(1143,8301940149613870915734),(1144,102762974748767778006278212),(1146,136349240836228),(1147,8301741982433502462088),(1148,14020088513050675159069),(1149,9298122900031526633561),(1150,981888633421389970),(1167,8276168942867201469388755357417534),(1176,9335083947120890716324),(1191,725163659088871452),(1197,12617969311018801217555),(1203,633901471333153050184327233708),(1205,851279847053607069),(1207,9298240004618901356740),(1209,633901471333153050184327495884),(1216,103366958043230825345597513),(1217,103366958043227526810714191),(1218,846776247090651269),(1219,1720444885033271358),(1220,1720444885033271327),(1221,12617996333166656921622),(1222,7708157486397560813708492415868996),(1223,1720444882952806462),(1224,69823140833611887920095368),(1225,3416421),(1226,3023205),(1227,3383639),(1228,1139514621721690274),(1229,1720444885033295903),(1230,3416445),(1231,12617996333166656921670),(1232,14093884496544566927422),(1233,1720444884026662943),(1234,1013432525396541470),(1235,314470925933311842184455307286),(1236,3383679),(1237,3137917),(1238,14130777986341454708796),(1239,7822108621017824526366),(1240,12617964806319058239519),(1241,1013428127551529110),(1242,972894630990479493),(1243,77380587593307341140115618),(1244,13614260143428863828028),(1245,2576175539736601708340871393149008),(1246,1067452076055724132),(1247,8302007698110253547656),(1248,13208364209916567396422),(1249,119309091897416),(1250,119307279958088),(1251,14563311688),(1252,1121515614495309896),(1253,119307280056392),(1254,14563409992),(1255,990910679572979865),(1256,1153058408301666473),(1257,810732053888499784),(1258,2810197),(1259,3121473),(1260,1031448024491663561),(1261,2271904730338006202848682145497134),(1262,2576128491667288936085707345477676),(1263,1022571721747150195846537592854),(1264,3137889),(1265,2150128559605231334346751075393563),(1266,2352992273350557568511282491457556),(1267,1148554809748234456),(1268,9408979012007419617453),(1269,2941271),(1270,68916815471344631649206420),(1271,3416405),(1272,2892117),(1273,103668968123693699798007840),(1274,2535603292888472296343975930331168),(1275,240188780625111996147993804832),(1276,102762273749972779681742868),(1277,959366238110498973),(1278,9445881505702812721327),(1279,210015244730462),(1280,65894390187793823386845316),(1281,1148557008301686972),(1282,314474553190390535588659044372),(1283,940942028867007175288410374204),(1284,84122639433756),(1285,725165861938307102),(1286,5866771764703841648776),(1287,119309092462664),(1288,8117540287063462060180),(1289,314470321470415540720478142508),(1290,1148557009912176828),(1291,990910679572979869),(1292,16711139414),(1293,111225344855152483302244369),(1294,279807093712985204193801535505),(1295,136349710721108),(1296,574473094970082794893888102536),(1297,1134991228737126484),(1298,1143998427991883860),(1299,13171484234767120597040),(1300,1080948033208582228),(1301,13577744952702140219440),(1302,1121524411662123108),(1303,136902620135496),(1304,13422477384),(1305,117110606307475),(1306,7933005284632488460420),(1307,8560185559446818193543),(1308,1153060607593193629),(1309,8560262140434176327816),(1310,9445872508950931939516),(1311,119310501748822),(1312,119307279974472),(1313,2924885),(1314,107900909441594256414769172),(1315,19275915559573569796066474858350149652),(1316,12581116358017210253344),(1317,139100368904340),(1318,139102516584605),(1319,1616862093402554430),(1320,725165861937872926),(1321,127554691555464),(1322,123314344747336099095494722),(1323,3383655),(1324,2941285),(1325,136903760986196),(1326,77380587521269540660576461),(1327,1040442026653720711),(1328,1139547610023370909),(1329,77380144857964063808397509),(1331,9482747966750479745108),(1332,115154464449364470646194244),(1333,7969952819276588228756),(1334,972865490711117959),(1335,314474553411877577907929333820),(1336,19275996696640531701773557191911440404),(1337,7969754636151019479173),(1338,2352999702199755993894608833773585),(1339,1044961021927170212),(1340,309521886338902305269831041056),(1341,3449175),(1342,3137879),(1343,76168193389470842753155196),(1344,3449161),(1345,279804977834523939713378205728),(1346,1139529467276402889),(1347,1121528263174127700),(1348,5111702058580091769446186213212284),(1349,8744801622820511883400),(1350,76171182140357687318487176),(1351,119860593524916),(1352,7707890122783544810511422930763892),(1353,262463237744553761983627837444),(1354,1819512527802286124),(1355,2535603292888472287334577115463712),(1356,136905304703062),(1357,103367843486943064869191750),(1358,2793801),(1359,1441255788768526368),(1360,1139538264443166884),(1361,12147916861),(1362,102762421346446116274118676),(1363,981901280825409620),(1365,107598678076773038304157764),(1366,99516809453721),(1367,3514711),(1368,103366241001619),(1369,139100368904339),(1370,314466089824209518745889587232),(1371,1121528813467664553),(1372,106389641527148872540094481),(1373,5172640915508128113312758343737525),(1374,126034243351507530727178313),(1375,7708157486397560741648699153154068),(1376,9445818464107210014801),(1377,103064726547790922779271190),(1378,8855464086055177527368),(1379,1026930678283542597),(1380,8892402627796626964589),(1381,9187383869000824160409),(1382,2576175539735679267542296971943956),(1383,309521886043754414385807376404),(1384,9298059812248247607377),(1385,8892344063958235553945),(1386,309519165702405850142901403680),(1387,2292179711696774792755625400336416),(1388,103366240018453),(1389,7261716721353962852079567725461605),(1390,42540184490400456168307982220422979720),(1391,9482747975546707083364),(1392,1157562001888608368),(1393,2352999700990719471290939779293204),(1394,12148039828),(1395,107598678099293235598630948),(1396,900799097895395409),(1397,12618144956902162473030),(1398,631425893485965129097560735903),(1399,1044961021926867077),(1400,14020088509750529458227),(1401,240188780625143531241661005846),(1402,240188780772735502629034262550),(1403,716158662482231443),(1404,2576106206630961655456351650054173),(1405,9297861642867715055701),(1406,72845455238512379174199438),(1407,76473745654672370307825840),(1408,1153058409375408281),(1409,1720444884831887391),(1410,114852565098911132782731356),(1411,12654903335411828588624),(1412,37782510941183411803652118),(1413,9150634525178538500177),(1414,9187383865151929393300),(1415,11806425148020893155345),(1417,7969714103204348756103),(1418,210015244755038),(1419,1720444885033295959),(1420,1153058409375604889),(1422,2924887),(1423,75263048623324056102576276),(1424,5192928284428313593638152138121364),(1425,62870636662092569238446216),(1426,14093884496544566927454),(1429,14093884489945752133694),(1430,3137895),(1431,111225344864159682557190192),(1432,2352999701897524548000900513529876),(1433,287230502265566441726428758036),(1434,129757741350981),(1435,102762421305909871135719444),(1436,314474552157359355011298205716),(1437,2109625644049796111800783270625302),(1438,2231322579062941979623303044972566),(1439,77380144799408473029337248),(1440,14093884489946423287870),(1441,1035945575865442471),(1442,103669226351078687398985736),(1443,972869339471618183),(1444,287233222348656069942127542292),(1445,972877036053012613),(1446,1720444885033213983),(1447,13171484235866900856880),(1448,13208422760010325221446),(1449,972864940955279495),(1450,103065206253218178899132484),(1451,7969898751339095335045),(1452,14020097521898996146236),(1453,9372081014208897974367),(1454,846776246755106969),(1455,14130629347210840154134),(1456,139654687866982),(1457,4686035993059998212127),(1458,6896633338210592205112010542325842),(1459,972894630655205529),(1460,5030532792783977629731308381061140),(1462,4686035992510108082207),(1463,8302021240249378193558),(1464,108202919607636519171989542),(1465,62870636594538024132477063),(1466,38388006981251043833643039),(1467,114852565098911130903347229),(1468,1135011021691650204),(1469,12147916837),(1470,125906229338245),(1471,13208364209916567396390),(1472,117658348609669),(1473,16711139430),(1474,314470925933311828438882189343),(1475,4686035992510107738141),(1476,13577312605488242302993),(1477,77681785940487368946647176),(1478,1950092727538810912),(1479,1724912746170286112),(1480,11806488197315359408159),(1481,1711436585662906427),(1482,13208332683068834390054),(1483,2048756128993477216217928327995414),(1484,14130629347210840129558),(1485,38388006855147505152417814),(1486,14020097521899197399100),(1487,120960776315013),(1488,9335083925129181601954),(1489,633901773564580917398637813922),(1490,103366958029716727928602697),(1491,38388006850629059836379167),(1492,314474553079768617940953825316),(1493,1720444885033402430),(1494,136905372737737),(1495,1135033560404377661),(1496,1135017067729715261),(1498,18777597050402363529304283675741339692),(1499,1134993975838171159),(1500,9298185943824139460677),(1502,968391031027835033),(1503,14020088509750529450013),(1504,2576175537922770207514964624334933),(1505,307042983687519092713074475052),(1506,77379554463060768935116959),(1507,9408699767386824523935),(1508,13208337187768912502791),(1509,12617949205),(1510,107598678076773038438522948),(1511,108312969494662),(1513,521333689767496322760230690213159968088130),(1514,972895727079120967),(1515,13134604256868827963460),(1516,1720444884026376251),(1517,123615801299341883471872004),(1518,1085478022457639057),(1519,1040457421158785193),(1520,2271899778577775274351287710793772),(1521,15053047628335000698926),(1522,8560262138234951237713),(1523,981902380337037398),(1524,812120101421584155593287475268),(1525,8301940156211544694937),(1526,12987070831177568550941),(1527,70126220906306276918108296),(1528,1117025213370474697),(1529,8412688192242478907524),(1530,8412688192242479177875),(1531,517285692445250616277695290870702271012946),(1532,314466089824209518745889587229),(1533,8892344063958369771673),(1534,122408425186410819356295234),(1535,119688342092277903713206338),(1536,9335137994714465509540),(1537,15385107033861393260612),(1538,1148557009912430780),(1539,119687567288493311217205314),(1540,8458212976799737115084156371116100),(1541,8560262138230790037573),(1542,574473094970082794893887996036),(1543,72846340893919642727358599),(1544,314471832406320128971765948436),(1545,2352999702804366491168061698342932),(1546,2150158272886700121074969509773318),(1547,12987449133546267705376),(1548,13208377720165357969481),(1549,1153060609002741965),(1550,631425893485965107655808901268),(1551,1589840495839526974),(1552,107599010100150317097787465),(1553,1067478469435760772),(1554,1032479775975951629076266516540),(1556,14093884491596093440062),(1557,139100368904345),(1558,1153058409979486409),(1559,314466089676631061457074176029),(1560,14130755463394307489842),(1561,14130768977492731273276),(1562,119860593524888),(1563,12987079838376353505309),(1564,107598678058758090038738980),(1565,8301940149613401129108),(1566,240188176162233725023968010262),(1567,29319845722928921511714845),(1568,1013430876733087897),(1570,1031427680908943508),(1571,65289816597521516652134553),(1573,14020097521899197399069),(1574,7969898756286629200020),(1575,1031443076219478164),(1576,6235715653377287422097),(1577,118761551667348),(1578,38388006895680451890552854),(1579,1139534415481462938),(1581,309521886338924840862032855069),(1582,210015244730478),(1583,1080994217999245484),(1584,12618469214426132832278),(1585,1062975419631181993),(1586,1139543212447015076),(1587,76473118411316372855619716),(1588,2353039321721917269672125079879748),(1589,990909029500002437),(1590,1153058409979617496),(1591,1121513418358431897),(1592,117110606307481),(1593,881448370657337264749968695332),(1594,210015244632158),(1595,53199193144132843315757192),(1596,40047699456614585589509983322070122628),(1597,1013430877136019610),(1598,8302007694811383079048),(1599,1085469776657326242),(1600,9335065929424987136153),(1601,14093884498193834369086),(1602,633902378470253114877558464674),(1603,38388006967746293205024816),(1604,20771479616327491572077834781940203566),(1605,1148521271623147674),(1606,812120101642945084477869203524),(1607,68009936571621333592703129),(1608,12617996333166656897043),(1609,8264956589473098661984),(1610,347125403320250879887809131271706008281224),(1611,8892344063956423483461),(1612,2150165700526935801805030012534788),(1613,1139534415280119941),(1614,1035945575865442455),(1615,160531650748437),(1616,72543851008943722880835737),(1617,77380144857960215047700649),(1618,103065206253218178899132452),(1619,6235720160275651002503),(1620,1117016417277452433),(1621,9297996782197651308697),(1622,6494042136800291659911),(1623,815247200938598548),(1624,1139510223205318804),(1625,63477898215838766420811390550945636414),(1626,8523427179288354652296),(1627,8523427179288220205191),(1628,8458052038247732569181269674049613),(1630,111225861386506744799559727),(1631,2109625642840870292186154297491464),(1632,60452526669359389095264328),(1633,227057674961006),(1634,255046176716752421241219235862),(1635,38218955984923233087393071815438442518),(1636,1153058408905646249),(1637,9187491944945446731924),(1638,16711581822),(1639,1148554809278275753),(1640,16711581798),(1641,115461603062463553644404830),(1644,1116980129031184516),(1645,2576175539736158896400663046594589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711946,get4 s2711946 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711946 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265c3b285a3067d 0x1cfc4f78065121e 0x257c20688f51692 0x33406b80e5071e) (w 0x1a545768b210c96 0x136c4be84d3111e 0x20dc24b83f909a2 0x100c212850d01e2)) (q (w 0x22b41e48a4882bb 0x68415382d4845b 0x1dbc2de85bb0e36 0xf3c124851d15ae) (w 0x1a041a681ea8473 0x33641f083d7036e 0x27412581730172 0x88415e82390fda))) (q (q (w 0x1434447828b1332 0x2e219fc07d12ea 0xaec1dc820104a2 0x1d940b9851d057a) (w 0x23d466c89ef0132 0x33406b80e5081a 0x16dc50e87ed029a 0x1f4447833f0cfe)) (q (w 0x5364ba822d121e 0xa2c4cc82210471 0x1fb450e85b70cfe 0x25d4447814d031e) (w 0x63c11c87ec829b 0xa2c4cc833f0442 0x217a11cc975111e 0x264014414b8296)))) (q (q (q (w 0x14741dc83cf0fda 0x103447a89ef0eca 0x52c06680d701ca 0x14341fc84250806) (w 0x27bc5e5840c8053 0x1fb41e7851d0eca 0x8e4014833f831e 0x8b4487807d029a)) (q (w 0x13644be815d12ea 0x134426984db09aa 0x61424b854307f2 0x109428680f1106e) (w 0x19447a415d8806 0x217c0e580d701ca 0x22b41e58a488473 0x1d9465c891e869b))) (q (q (w 0x23ac26d8bd3156a 0x125c1fc82af186e 0x14143eb439b830a 0x2bb464281a5074b) (w 0x257c1cd897d0d2a 0x243c03e85a31102 0x1fb446986bd069a 0x26641268239031e)) (q (w 0x125c44783f90516 0x14340788837030a 0x247a11cc403084a 0x1af44f7899306f2) (w 0x1a2406887650c62 0x23ac26d8bd3156a 0xfe41578c11186e 0x1a421a6c185092e))))) (q (q (q (q (w 0xaf42fb84cb0a0a 0x223c64289990472 0x20dc1a6897d0d2a 0x100c212850d01e2) (w 0x103429f8ca48473 0x97c066895f035e 0x19ec2db82610c96 0x125c1fc86950472)) (q (w 0x3ec1a6897d01ea 0x3c441b815d01ee 0x8e620184250a1a 0x5cc0b585050279) (w 0x217c0e580d70466 0xa9c4fb41cb857a 0x1aec35b8701180e 0x287446985bd0b76))) (q (q (w 0x63c3f683cf0492 0x266414e82210396 0x243c03e888f0516 0x20dc24b8185045a) (w 0x100c212850d01e2 0x13640a641cb87f2 0x27bc3b2851709a6 0xa4066840d1662)) (q (w 0x8b4487807d0296 0x20dc24b818512ea 0x100c212850d01e2 0x25d40e5833f07f2) (w 0x3ec1a6897d0472 0x6140ae80f501ee 0x100c0788837092e 0xa628683f9084a)))) (q (q (q (w 0x121424b8a39106d 0x536573895e8297 0x84405580291025 0x1cf40f4402992f6) (w 0x93403e85a31946 0x1a8c4478999018e 0x13b45af8b028157 0x156c055867c818f)) (q (w 0x325c46f415d8d46 0x262c0a1874d121e 0x257c5698b688397 0x98432580cd071e) (w 0x75c0e584ed12fa 0x20dc3eb817b07b2 0x121425f84ab0976 0x1a8c2a1888f02ba))) (q (q (w 0x57615680f91026 0x1a2c12383a313c5 0x1f3416a816502c6 0x1d54557871b0dd6) (w 0x72e0bd84ed1316 0x257c08a8b7b0bfd 0x14cc32585391396 0x251434b885901f2)) (q (w 0x66c12487ec8467 0x272c38d875305aa 0x262c0a18755121e 0x206c1c0823309a6) (w 0x72c4be86970cf2 0x150c10884850942 0x25d44a282ad01f2 0x223c4cc82210516)))))) (q (q (q (q (q (w 0x2164151883702f6 0x16ec3bb874c8473 0x13b40e5898b05e2 0x1fd403e8c94857b) (w 0x33448789cb1876 0x8cc2698b330286 0x19e440d83870702 0x216407c8543084a)) (q (w 0x22b20a1c9450d2e 0x2e32119c3f91586 0x1fb43aa833f8492 0x14ec184819b0862) (w 0x243c4e583d3076e 0x1a444af823b0466 0x1f5c2fd84fd0c96 0x1a5c0a184ab0976))) (q (q (w 0x5ec11c82bd12fa 0x26641518221106e 0x223c10883f90516 0x5744ba82ad01f2) (w 0x72a0a1c859128a 0xde40d084a70526 0x18c423a85e30bca 0x1f3458182b50d16)) (q (w 0x1d3455789ef1326 0x280c4be84ed1316 0x25144bd83f9090a 0x1a2c0d7847a8397) (w 0x1f341338b03056a 0x1d3455780cd1326 0x8ce276898b1666 0x8cc4be86970431)))) (q (q (q (w 0x25ec2a182110396 0x251442c82ad01f2 0x50c40941cb92ea 0x25ec4a2815d0396) (w 0x20da0a1c02910b2 0x6042688497021a 0x216407c814309ba 0x1744bd83f90052)) (q (w 0x88c12581e28053 0x1764a981b90fda 0x254c086c1b91559 0x204c25188370287) (w 0xc3c5fd890e82bb 0x32dc218805112be 0x1cfc032899703ce 0x1ffc0728b6511ea))) (q (q (w 0x1f740dc83f90b2e 0x257c0328cb68397 0x3340728b4911ea 0x1f740dc83710ffe) (w 0x90c1bd89e28447 0x5440a78671048e 0x1c6c37087bf05aa 0x2ccc3a4874709d6)) (q (w 0x5ec3ff80cd16ca 0x20dc1118859055a 0x8441fc828b0286 0x50e4a981cb12ea) (w 0x16dc5a48c63121d 0x1efc65b867112be 0x23d43a3829700ca 0x3840728b65106e))))) (q (q (q (q (w 0x1f740a18c45019a 0x204c4a981b907f2 0x23d20a1c94502ba 0x576653811900e2) (w 0x11e460a83750679 0x18c432e82df0742 0xa5c187866b0ce2 0x32dc4af830f085a)) (q (w 0x265c52b872b0f7e 0x1d1c2518a0500ca 0x20dc47a873f0e8a 0x33407080e516ca) (w 0x6441b887dd02ba 0x3dc07d88591026 0x25140a180f501f2 0x254c0dc821107f2))) (q (q (w 0xaac11f82d48287 0x82c58581a103d6 0x14745df867106f6 0x1b843b287bf108e) (w 0x27bc3a380650e36 0x3945b288f50e92 0x134426c87ff019a 0x20dc14b81851612)) (q (w 0x12540dc87dd021a 0x1b5a086c81307f2 0x19c41bd812f09b2 0x211c0a78bed0cd6) (w 0x1d1c37087650f7e 0x2d94598874913de 0xa5c0c287ff019a 0x2164409880f106e)))) (q (q (q (w 0x43407a80f901ee 0x100c0a1850d092a 0x254c212821107f2 0x269c4af410d8052) (w 0x1fb402e8021038a 0xdc40c8888f1332 0x1763ff89528043 0x25d43c387cd0ebd)) (q (w 0xc3c0548751155e 0x4be1b88cd90ba2 0x30a41728c0112e9 0x2abc4f787cd081e) (w 0x2164276898b0e9a 0x19465b895f025e 0x17406680e511ea 0x25ec0dc83f9090a))) (q (q (w 0x4be15789530fba 0x50e2e585970abd 0x32dc1b885d112bd 0x1cfc0328859132e) (w 0x2ccc20688f509da 0x4bc02e80cd01ca 0x254c3ee81b907f2 0x78c11889fc80bb)) (q (w 0x26642e981cd09ea 0x1a5c0dc8a030cf2 0xc7c2ce8356825f 0x1f5c48789cb07a6) (w 0x121425584bb1692 0x19465b895f025e 0x1ffc06680e511ea 0x6e4447805d12fa))))))) (q (q (q (q (q (q (w 0x254c3ee850d12f6 0xa8c5ae405d9026 0xc240298ba08397 0x1cfc03289970862) (w 0x39420688f519b2 0x1f7444783f9019a 0x125c61e88590ffe 0x6e41fc81cb106e)) (q (w 0x254c02e89451026 0xebc0b9405d92f6 0x28c02982310652 0x32dc12f8999039a) (w 0x57407288f500ca 0x1f7444787af0322 0x27bc35940a38372 0x14742db87650ac6))) (q (q (w 0x1fb44ba83cf143a 0x61424b8c510286 0x5760dc81cb106e 0x2c2c0f381cd1741) (w 0x27bc03287650a3a 0x334072840d11ea 0x223c1fc818502ba 0x28c4a284970fba)) (q (w 0x72c41b842501ea 0xe14181415d8372 0x21640ae88128417 0x4344bd805d01f2) (w 0x2b52014c02912a6 0x15dc30e405d8492 0x13c0f3832f070e 0xfa42d18895060e)))) (q (q (q (w 0x25d434e8ad317f6 0x2e040cd87ed00ba 0x199403e8c3b0fea 0x43642c82ad0a86) (w 0x1f45fd85a3146d 0x78c0cd8b4682bb 0x2b5402e823f0fda 0x39447a815d12ea)) (q (w 0x2e1c4be810d01ae 0x100c14b82ad02f6 0x216403e843b084a 0x2fac41b84a306e2) (w 0x10f44a2843f121e 0xe1c2f7410d9026 0x2254183804f065e 0x2b4c5fd83e90b46))) (q (q (w 0x1fb402e89750d3a 0x199461d87f50336 0x275421a42238a86 0xb9418484d30822) (w 0x1a745698bfb15ba 0x8ce066807d07f2 0x1eec52f87790299 0x16e456a8671047e)) (q (w 0x35c47a823312ea 0x5ec5c3897d0446 0x10942018297055a 0x2fac41b84a301f2) (w 0x4340d781b70a86 0x243c1b888590876 0x204c21e8945087e 0x26745788278821b))))) (q (q (q (q (w 0xb5438887130e0a 0x8fc14b82ad02f6 0x16740f381eb038a 0x128c08689530372) (w 0x243c5f5883700fa 0x25141b8885901f2 0x436409843f087a 0x164411f874f12bd)) (q (w 0x26640e681e703c6 0x11fa0a6c88f0516 0x53412f42238b22 0x265c21a414d89da) (w 0x171c2a683090eea 0x19e426983870b6e 0x1a5c4f48abb1036 0x1214202814d12fa))) (q (q (w 0x5ec2a1843b07f2 0x25d442c8beb106e 0x88c4af853f02ba 0x98c06b80e511ea) (w 0x1f421e894506e2 0x88e21f890f1026 0x5e20a6c17b0299 0x1b8c36e8165012a)) (q (w 0x1c4438984d3010e 0x92c16a86910fda 0x78c118823f046a 0xa2c4cc8221039a) (w 0x97c066817b111e 0x88c0a6897d0d2e 0x39447a815d12ea 0xfe4156826301ae)))) (q (q (q (w 0x2fac41b807d0422 0xdc442c80f9121e 0x204c21f843d128a 0x142a043c10d12f6) (w 0x14cc18383af06c2 0x1a8c5698bfb07d2 0x30341848434829b 0x257c3888591132e)) (q (w 0xc1a0aec74f05aa 0x536569814d0976 0x1fb41248aa302b9 0x5ec03e87f50336) (w 0x13b40db8beb106e 0x1ce2111c97510b2 0xc94510423384d2 0x35c47a86510b22))) (q (q (w 0x1094341814d0446 0x216415680f900fa 0xc1a11cc1b70a86 0x8ee34b8ad3190a) (w 0x15442dd840702f1 0x12144af853f15ce 0x134c2758abb0c96 0x243c21e89450876)) (q (w 0x5e61108543087e 0x303429f859112bd 0x4a4093830906ee 0x5940b18435012a) (w 0x265c36e899302f2 0xb5438887130dc6 0xa2c4cc82490442 0x1fd40cd82610fda)))))) (q (q (q (q (q (w 0x5ec03e843b07f2 0xdc442c8beb106e 0x243c2a1823b12ea 0x204c21e8945087e) (w 0x175204ac403111e 0x974501867b0976 0x25f434b823b012a 0x6bc0d981b70472)) (q (w 0xfe42018543010e 0x3e4487843b0422 0x223c086897b055a 0x10f44a2837110b2) (w 0x2e82043c813087e 0x2560f381eb045e 0x254c0dc81798b3a 0x1f4086897b010e))) (q (q (w 0xa421f8813121e 0x32d44af4029911e 0x265c13c85d1038a 0x92416a87110e0a) (w 0x50c4ba80210306 0x39403882670516 0x109405180f519b2 0x6e40e5883707f2)) (q (w 0x31a010c2af12a6 0x86010885901f2 0x12ec181893104bd 0x39447a8065025e) (w 0x243c010897d0ffe 0x254c3ee81b90806 0x1f40bc4021911e 0x3dc60a40878372)))) (q (q (q (w 0x27bc4cb89f90862 0x135426c87650ec6 0xc3c1e586c90a3a 0x257c3f680cd02ee) (w 0x32dc5a9811f0242 0x23d466c803700ca 0x243c3ee8b7d07f2 0x20dc24b888f010e)) (q (w 0x125c05681b90396 0x21c010894508da 0xfe420181cb106e 0x6e4212888f0422) (w 0x18a4317881312a6 0x86321864112f6 0x10fc4098087121d 0x190c4bd89530042))) (q (q (w 0x8644780290c82 0x26fa014c2c70cd5 0x2b603280a38202 0x98c06b80e5002a) (w 0xfe45b18cdb1032 0xa2c12f40c788d2 0x18c40e0410d8052 0x16e4456810d0e8a)) (q (w 0x31c41d89790946 0x2adc32283f905d6 0x33413140c788d2 0x196c2518acf025f) (w 0x31c4898825158a 0x2adc322854307f2 0x28c42d40c788d2 0x1944cb89a90da6))))) (q (q (q (q (w 0x394207876d0e7e 0x28e1fc80cd01ae 0x103c1888b2b0e45 0x27bc55787cb115a) (w 0x22243c187890f0e 0x5e6157830f0bba 0x2ee44bf80a304c5 0x19142a18aad018e)) (q (w 0x2ea44ae40c788d2 0x3f442441c18bfe 0x3d45b181c10eb6 0x25e41a387f08383) (w 0x150c0e088851226 0x17fc4b041c18c8e 0x98414581c11222 0x3d402a80770c8e))) (q (q (w 0x38408e812314da 0x11a455b8645032e 0x520e0c1b7035e 0x206408e8a6d01fa) (w 0x3345224015929e 0x336c41a80150aaa 0x11a455b850d05d6 0x29b407e875a802b)) (q (w 0x2b3c0c880cd023a 0x209456288490946 0xfe432d8b63002a 0x562348ab70a86) (w 0x20ec4bc84a30d89 0x11a455b80151226 0x6446538a88802b 0x2d6c15c8b968473)))) (q (q (q (w 0x28c11c885b176e 0x24445dc897f1072 0x6bc0db81c1002a 0x10942348645018e) (w 0x18d200ac5430042 0x3f457b40a38b42 0x29444278ca70f56 0x302063c1b701c2)) (q (w 0x2d8c06380c1892a 0x1f840c389f4818f 0x1d6c5588c510516 0x136c62a8ca701ea) (w 0x2124481818b092a 0x2d8c55681b7018e 0x31e07080150cb6 0x2e0a0e0c6451291))) (q (q (w 0x1dec11cc5510a7e 0x70424a88ad0e8a 0x244a134c3f905d6 0x6bc13482ab8c8a) (w 0x5401080c7155a 0x30466d882a818f 0x3ec1a6426987f2 0x20944818c5501ee)) (q (w 0x2e0a134c21104d2 0x6c400c8343061e 0x15441ad85c50dea 0x18c432e854d1842) (w 0x1dec0108211021a 0x2fa41fc88ad0e8a 0xbac24a8c090e4e 0x4340d78238821b)))))))) (q (q (q (q (q (q (q (w 0x125445687450ef6 0x841fc82eb0382 0xd6c0fb86bc821b 0x43415541b19306) (w 0x5401080c704d2 0x1c4032876c818f 0x32fc00b8734821b 0x8e61fc85ff114a)) (q (w 0x8e4134c64712c1 0x84426d8aad035e 0x251c2a18bb91222 0x25ac3464239827e) (w 0xb1e322897e856b 0x61411642398472 0x1d9461b82c6845b 0x20e424b88ad13de))) (q (q (w 0x31c48889470472 0x5601083f9002a 0x31e3ac80fd10a1 0x8e60708b630ffe) (w 0x8e44ab87dd0ee1 0x65c6658a6d14e6 0x8e607084690c8a 0x2412194c0e11925)) (q (w 0x38419480c10ffe 0xd1e32289568653 0x8e41948aad0372 0x255a11cc0150042) (w 0xfe4194c82d140a 0x158443e855e86f3 0x100c32283790b36 0x24ec060834686f7)))) (q (q (q (w 0x3941bd4347920a 0x5411c8263019a 0x31c08e437b8042 0xde21c7c851194e) (w 0x21440c8838f019a 0x11a4322895716c6 0xdec0dc81b7068e 0x8e600a80210472)) (q (w 0xd1e070896b04cd 0x166c23486bf0cb1 0x125c35c82c686f3 0x25841878379128e) (w 0x334072876d196e 0x8bc1a388390ffe 0x1f7408681eb03ce 0x24444aa859b0372))) (q (q (w 0x8400a82391126 0x3dc35b8c06802b 0x17444cf82e705da 0x1e244f78aaf0816) (w 0x258418785710f06 0x3943b68037196e 0x20e43ff8497019a 0x7141178947068e)) (q (w 0x4340f581e706f2 0x25542cd81b90fba 0x190432188931222 0x8441fc80150c56) (w 0xc1c1ac40158042 0xcbc1ae8c788473 0x93460681e900a2 0x98c355896b036e))))) (q (q (q (q (w 0x294c5f580e10d1a 0x1440ea437b80fa 0x79c131822f1442 0x11ac03e85a51596) (w 0xe9c11c438f8c8e 0x214a11ccc0d06ba 0x291c29f8b8316c6 0x644298835905ca)) (q (w 0x1904323846b07f2 0x2e0c24a8ab48743 0xb94523853f127a 0xe84355861b06b2) (w 0x191c322846b07f2 0x1904194864102ee 0xd62194c64507f2 0x251c523853105ca))) (q (q (w 0x25843218c110a7e 0xca441c895512fe 0x7a40128121019a 0x8e41978051009e) (w 0x6bc0db8c0d0612 0x196435f837b071e 0x1f423586450c8e 0x109420180150b4a)) (q (w 0x5e200ac02107f2 0x20ac49e894305d6 0x5e632183f91206 0x257441784970459) (w 0x2fa444487f8845b 0x1e1c47885510a9a 0x27bc4c98cb90e56 0xc3c4c0874d0ea2)))) (q (q (q (w 0xfe4175822d0a7e 0x30a2194c4db0c86 0x61415788eb17a6 0x20944868907092e) (w 0x8440bc84db0652 0x125c322883a82f3 0x181c1e087f88653 0xcf42a8854d09aa)) (q (w 0x1dec4cf898308fa 0x1d144cb8a570e56 0xc3c19488ad0e7e 0xfe4175822d0a7e) (w 0x14ca116c6430cca 0xd841c0853d1042 0xca640d867906ba 0xe863d380ad10a5))) (q (q (w 0x3d442b8055137d 0xc3c2e888890686 0x21221d1c3f905d6 0xe841d1875b015a) (w 0x181c19e43a38da6 0x14fc187847d0a9a 0x2e0c4898979110a 0x26a4395877b0746)) (q (w 0x1cfc3a2899714ae 0x191c1948485081a 0x1a842348645156e 0xe8e32183f9084a) (w 0x45c52980a31331 0x5e42d0869f0cb2 0x72c332864704be 0x8b463f8cac822f)))))) (q (q (q (q (q (w 0x1dc444b829d1332 0x191c12f89131292 0x3941d181170c8a 0x84413180cd01ae) (w 0x1c6c3d141178396 0x60c5c482d502f3 0x32b411f824b0fd2 0x266451682af0bba)) (q (w 0x19644ab89510516 0x11a43228ab70432 0x72c416887f0d42 0x28b423f894a845b) (w 0x19145fc8956875f 0x24ec24b83af061e 0x3943ac8065045a 0x2414416826301ae))) (q (q (w 0x45e1fc81cb022e 0x22b41ca80171931 0x1cb43a3899f0686 0x3ec3ba877d132e) (w 0x22942ff855101ee 0x190c1fc853f061e 0x1754602401785d6 0x27c4456422d942a)) (q (w 0x20d41cac497186e 0x5243f543af87f2 0x47c09180f50336 0xca44ae81e1090a) (w 0x1a842348ab70cb2 0xe5449e4149884a 0x5c5c1882f0292 0x19140d7821107f2)))) (q (q (q (w 0x98415180210c8e 0xaf44244149802a 0x47c09180f50322 0xca448681e1090a) (w 0x27243508ab70cb2 0xaf648984251206 0x34406783150d79 0x614608839b0d92)) (q (w 0xabc15e84db092e 0x5244838913104a 0xa2c15189990442 0xfe4322864704c2) (w 0x5408b81ab0422 0x240a0a4c6430042 0xaf648988251822 0x2e0c4178c111279))) (q (q (w 0x191c32183f9114a 0x35c1d18645057a 0x190c0a480cd01c2 0x5408b81b7035e) (w 0x1e5c5c441498042 0x3d40cd89df0fd2 0x7842ee811f0246 0x11a455b865912a2)) (q (w 0x24ea15ec30f0d42 0x20b415e839b985e 0x255c1fc82610546 0x191c4a5830f0c8a) (w 0x11a455b8218857b 0x974416839b0d42 0x252c18782bd01c2 0x2414322864712ae))))) (q (q (q (q (w 0x841fc81170292 0x19cc2af4117802a 0x6e452980948293 0xaf65508302812b) (w 0x6e404a807118cd 0x8420181170b36 0x28ac1ac4117802a 0x291c52b82e50f2e)) (q (w 0x250c29f88890bba 0xc0e321893d1292 0x1e1c41a8889105d 0x2a6c55a8751092e) (w 0xee4473439b87f2 0x27bc1ac879d0eca 0x291c20682e50e8a 0x2b8441d853f092e))) (q (q (w 0x190c181839b12c6 0x1a7c350866507f2 0x24ec57c882c8607 0x9740bb830312ae) (w 0x48411f80cd01c2 0x14402781e9004a 0x303411c8309065e 0xe3c35081af036e)) (q (w 0x191c32280950cb2 0x45c2d2807d08d6 0xfe42128403002a 0x9cc64140158042) (w 0x1ed44d487a5022f 0xa2c29f87df0f02 0x2434323825f120e 0x1914489865b156e)))) (q (q (q (w 0x1e9408b8b7e8607 0x2b9c3ba8a571352 0x191c483853f0bba 0x24145628303035e) (w 0x244c32d8ab7121a 0x1c466041178c8a 0x45c3ee83790607 0x100c47d89030c82)) (q (w 0x10f421d83f9084a 0x2e1c1d04117887e 0x20d21bcc961105e 0x222420889770946) (w 0x1dd43be8a570e8e 0xfe41bc853f0aa2 0xab402e43798c86 0x21743f884a3052e))) (q (q (w 0xde44bf89791076 0x66c298835905ca 0x27442d28bad0f5e 0xde603e812102ee) (w 0x128c14b82af14f1 0x251c4a4882b0cb6 0x4840bb864306f2 0x2e1c428437980fa)) (q (w 0x255c49d882d0f5e 0x8fc066837912aa 0x14402781e9004a 0x8e4184832f0016) (w 0xe3c0d781b7181a 0x191432386bf06f6 0x45c2d2807d13a2 0x10f421d84250806))))))) (q (q (q (q (q (q (w 0x21240c88170822f 0x60c3a78b8509a6 0x8c411f824b0fc2 0x266405381cd195a) (w 0x4f40068065001e 0x98c06b80e50eb6 0x29e14e828b104a 0x1f8442482491709)) (q (w 0x48c0bb819b0322 0xabc05381e104ba 0xca414584ab0976 0x166c53089070432) (w 0x2adc32c890d0c8e 0x109448189130d42 0x302c30840a78c8a 0x264c3cb823f0aa2))) (q (q (w 0x1443c18a5703d2 0x8e4184832f1112 0x190c29f85dd181a 0x24f44a181af036e) (w 0x1a7c1c7893b1292 0x191c4e880950d42 0x191405385a500fa 0x10ec21e843f022e)) (q (w 0x842128403002a 0x295c4448810802b 0xbac187840f0e7e 0x200408bc64307f2) (w 0x190c538413d9016 0xcf42ed8ac082e3 0x16dc405830f08fa 0xbac1458647140e)))) (q (q (q (w 0x1cac3bd87bf102a 0x1cfc3a2874714ae 0x190c1fc82eb081e 0x97c2d086a51002) (w 0x2572118c263019a 0x281c2dc8817022e 0x1d1c3df87450ef6 0x190c1fc82eb081e)) (q (w 0x25fc08b896086f3 0x4f4489411786f2 0x191400a8231022e 0x33412f828b0c8e) (w 0x205a08bc02104c6 0x2baa09ec6450182 0x4f44bf8961061e 0x103c39f8997100e))) (q (q (w 0x191c32283f905d6 0x202408b88010c86 0x540108263019a 0x4f600b880a822f) (w 0x1e942b782730d0d 0x2b9c3ba8a571352 0x2682118c53f0bba 0x4f2139c5d114fa)) (q (w 0x200432381af0422 0x20240108117002a 0x1a7c32c4117802a 0x191c405413d8b42) (w 0x1aec3c785c886f3 0x3dc00c83750c0e 0x174423e8343067a 0x265c52b872b0622))))) (q (q (q (q (w 0x5c439f8745040e 0x5c0d7812f081e 0xbac321866507f2 0x541bc830f0a7e) (w 0x45e08b82110042 0x2002097c2030c19 0x544048015022e 0x157c018887c822f)) (q (w 0xdee13182078ac2 0xe862cd839b8372 0x45e0108403022e 0xe8e11f81af08ed) (w 0xabc05982310ade 0x177429f85b903f6 0x202c40886430cb6 0x2ce4048815102e))) (q (q (w 0x8c618a81c90e11 0x198c12c8c3117b1 0x332435080b287df 0xfe46678647175a) (w 0x8408b85a5002a 0x22841798c08880b 0xb2458a839d0f8e 0x3ec07b84db092a)) (q (w 0x18f21cec4951782 0x2c543e3899d1726 0x3ec1ce85e90cb6 0x315426d8bc101ee) (w 0x45c198821107f2 0x205424a88090c86 0xe762028015100e 0xe74203c645102d)))) (q (q (q (w 0x13421cec0150042 0x33c0c2834d01f6 0x136c32183f9092e 0xd741838990869b) (w 0x15e411a86010756 0x1a40e88a5f064a 0xc9406d8260864b 0xeae3f982a3130a)) (q (w 0x3341a68a4b0fe5 0xc7c1ea80ea869b 0x9841838c3501b6 0x169434f84c70282) (w 0x3ae3f982a3130a 0x121c17980f70361 0x1e14206840f1316 0x1f244f78cb914f6))) (q (q (w 0x3ac4088c290f8e 0x100c157834d1822 0x136c404864307f2 0xe7420386471016) (w 0x45c00a8211100e 0x21120d8c4050042 0x15841cec55f05ee 0x16945d6825f080b)) (q (w 0x334548440f8372 0x1f1c4f7899d081a 0xabc32d84db130e 0x11b624a864107f2) (w 0x11d62f081c70add 0x101a23bc5bf1911 0x169440a880708da 0x45c00a840f0372)))))) (q (q (q (q (q (w 0x3322236c1b10042 0x1f6460844798d42 0x36c40384db186e 0xfe440b87ff019a) (w 0x1914034847901b7 0x16940d8846d012a 0x45e00a8021022e 0x11e42d2840f0165)) (q (w 0x201c4008ccf175a 0x45c21e843f0c8e 0x561fc8021002a 0x3332010c0fd0f59) (w 0x2d142e840b38182 0x45e45c88c310de 0x30544f788ed0239 0x64407a80f701f6))) (q (q (w 0x9cc27484e50f8e 0xabc1b48c831086 0x21bc464865b16c6 0x191c55b88cf1186) (w 0x19041fc84690c8a 0x2cc45f42739172 0x233410887fb04e6 0x9ce00a88cb1172)) (q (w 0x1eb450280df103d 0x2c340628101019a 0x2d8c42181910f5e 0x19041fc8ccf119e) (w 0x22744fa446d80fa 0x48408f81771416 0x315432d8b6301ea 0x11ee24a864109b6)))) (q (q (q (w 0x7a223fcb550811 0x11ec66644879046 0x283c03e846d117e 0xcc400a88cd1196) (w 0x9ce00a87fb04e6 0x121432187410811 0xca44608ac71112 0x4f4467859b1192)) (q (w 0x109423486450cb2 0x191c43788c307f2 0x2322194c4790d42 0x15430381e70b42) (w 0xcf42a681af038a 0x17fc6638cc5022e 0x230456386430a7e 0x230c45c88cb07f2))) (q (q (w 0xca43fd411790de 0x11b600a88cb04e6 0x264c3958647022d 0x232c4c5874d0ea2) (w 0x5423688bf09b6 0x22b45f48a54822f 0x1d4435e89ef0e56 0x260465f80190e9a)) (q (w 0x3ec66883f9002e 0x84426d811701ee 0x230423688bf1196 0x333400a8ac71172) (w 0x47a00bc0151196 0x262c18480f51442 0x30a43e48a7b15d6 0x233c46484db055e))))) (q (q (q (q (w 0x191c322813d1186 0x5c2d2807d08d6 0x22fc13988cb0806 0x5e00a87fb08da) (w 0x50c2ae81bb0415 0x199446489bd0a42 0x21ba08bc59b0a86 0x233c4658aeb0c8e)) (q (w 0x230c44182de8417 0x1f3466986310c8e 0x82c3a88aaf0f0e 0x45c30288cf09b6) (w 0x45e45c84031196 0x207c090818b1085 0x262c61b80f501f2 0x1f243e68a7b0ed6))) (q (q (w 0x230c46482af1852 0x1f42358647027a 0x1914467811709b6 0x9cc46587fb002e) (w 0x5e00a846d117e 0x65c5ab80c50f59 0x82e1dc8794822f 0x210c1ab823f09da)) (q (w 0x2d1c080804f03d2 0x1f40cb811711de 0x207c44e8b7684e7 0x320c3e3899d04e6) (w 0xabc32388c31106 0x190446488cf0cb6 0x274c55b85a5199e 0x10fc3fd88bf1172)))) (q (q (q (w 0x232c00b843b087a 0x11a455b4015802a 0x75e1ec81d6802f 0x4de1a08485026d) (w 0x27bc3cd82a10155 0x2164276898b0e9a 0x2ae32183f9026e 0x257a09bc1b90285)) (q (w 0x2e0447042738c96 0x173417b85648683 0xe9628383a488db 0x2fc42fb824d0c49) (w 0x168c4478141056a 0x7a411b86908283 0xa744cc8c7f0bee 0x24c35e423784c2))) (q (q (w 0xe6417883d106b6 0x59420485150252 0x1bac4f7876302c6 0x1d543a68997055a) (w 0x134c1d2898b10b2 0x33406780d1046e 0x321421e821107f2 0x1f4321814b111e)) (q (w 0x6144ba890f0b46 0x26dc15d816e8127 0x12045108053022a 0x336447a84cb0612) (w 0x39406b8aed0862 0x1cfc11b8859132e 0x2ccc20684d309ba 0x14341fc84030126))))))))) (q (q (q (q (q (q (q (q (w 0x52c4478c85087a 0x168c03e89530c86 0x14e41b8975121e 0x11fa049c2bb18fd) (w 0x11ac4e8414b85d6 0xe661218cbc856b 0xcba1e8c10114fd 0x11ee1aa8359074e)) (q (w 0x1e0a23fc30f1111 0xbf42b044a18e72 0x1dc225fc1bb094f 0x1aaa263c10101fa) (w 0x293c5bf44cb8c8a 0x13d611781d489d7 0x68227ec1eb03ce 0x260227fc49f091a))) (q (q (w 0x2b3a280c3c9160e 0xfe432d87070c0e 0x26a43b28513092a 0xfe4206873f13de) (w 0x18c436f450b892a 0xdb418789810a47 0x142a29cc5dd09b6 0x26ac58b450b89b6)) (q (w 0xad44824545973a 0x166c32c45599012 0x6600c83428ab7 0x27921a1c3cf0c21) (w 0x8022bbc30905ca 0x1f5a2e2c2510496 0x1f5a2e3c4ab0976 0x1d4c29b8bc50956)))) (q (q (q (w 0x1d4a2e4c90f139a 0x17a64a2890f139a 0x17be5e284f70fad 0x2a522f8c2491435) (w 0x6442e445f7854e 0x30a22e4c9451026 0x9243a745fb8562 0x17242f485ee8bff)) (q (w 0x204c0c8890f139a 0x167425f45c9928a 0x174e2e98678897f 0xde22f4c1871571) (w 0x17a229cc8010a72 0x17be1e782490f6e 0x191c32c84691279 0x14ee234853a8c03))) (q (q (w 0xc3c1b485230859 0xad448345238bba 0x50c445462f9016 0x2e644d141438356) (w 0x196231ac4db01f2 0x5c231ec46b0b32 0x25d20b8c94d05d6 0x23d2328c9530b06)) (q (w 0x39406b8325864a 0x1a263b285128ce7 0x1d6a346c3091819 0x1ace0098009001e) (w 0x2c8a313c5cf0c4d 0x17e430e424f849e 0xaee15d8bc68d6f 0x2b9a2c2c5850abd))))) (q (q (q (q (w 0xe0440d46b9969e 0x177c5da43818cf2 0xb601683888d8b 0x21c21c4c59508d9) (w 0xb741fe446d8d46 0x34e10880d285bb 0x1c2a0fdc57d03f5 0xb6c45043fd8422)) (q (w 0x155631f85548b2b 0x3212368c63f1609 0x11e420746d58d2a 0x1b5e5728cae881f) (w 0x3092161c1810585 0x190c09546dd8c82 0x1b7e21e8c108257 0x11da0b6c00b02d9))) (q (q (w 0x16ac15f44778b56 0x8c607d8230857f 0xdb2362c5ad0d89 0x1104280436d8b02) (w 0x148e2c085228a03 0x45a1f7c2b307dd 0x1a8c0eb411788ce 0x1ae62be86b883af)) (q (w 0x77216dc2db123d 0x1bec1bb41dd86ce 0x536233814c86ef 0x19f410e8c2d0ba9) (w 0x19642ab8b9f060a 0x19e422d841b070e 0x11f22abc6a1096e 0xd9c0b6447d8afe)))) (q (q (q (w 0x35606a813082db 0xb6a098c63f04f9 0x3840ee427d8b62 0xb6e1758b3683bb) (w 0x121424b8a390fe5 0x125c51c88248bab 0x190c36f46e3890a 0x1bde48288250de3)) (q (w 0x24f44a586f1105d 0x167e2cf8b008df7 0x30bc41647058d3e 0x250a385c3f91276) (w 0x521d7c951075e 0x1c8e2bd85a51212 0x18961ea85f90c49 0xc243e48a7b15d5))) (q (q (w 0x3d43e988e48e53 0x1dac2178c370bd2 0x18d43e487cd14f6 0x136c46488830d16) (w 0x274c5078647027a 0x333415787fb1172 0x17a604083f90cca 0x21c4bc857d15bd)) (q (w 0x205c4b187051602 0x25c448980150c8e 0x1c8c3228665112e 0x156231ac0810bd2) (w 0x1a7c38280eb0de2 0x1b7c41a46f18806 0x20444a886431856 0x1a406d46f18de2)))))) (q (q (q (q (q (w 0x2540a1808701b7 0x143439186450de2 0x1b7c1d5880a8287 0x202400a86430afa) (w 0xeae3028403101a 0x1bec60687291851 0x1f41c78c2b036e 0x100c1d5864708d6)) (q (w 0xeae26d850d0c8a 0xeac04a807d01b5 0x143439186450286 0x50e61586f681b7) (w 0x50c04a87dd0605 0x36e39180db1002 0x21c0a1c57d1275 0x201c49e8943002a))) (q (q (w 0x1a84481893f10f6 0x2734323813d0cb2 0x17a431a82af01b6 0x5c206dc0810e46) (w 0x5c600a85ab0b5e 0x52181cbd70029 0x25c45b083ab8afe 0x15ec2cd81708bd3)) (q (w 0x15fc668417187f2 0xb6c3a2877b0606 0x18d61fc82eb0c86 0x4f440585811021) (w 0x1bc6198846f0c8e 0x2324201822b1181 0x334231ac6350662 0x36c31a86f78b02)))) (q (q (q (w 0x231400a46358102 0x255a31ac0810c6a 0x191c37d45e98bd2 0x2f0c2a981af0396) (w 0x1bf43c885eb03da 0xce431885130926 0x16c44ff868b0616 0x199426d8a9b11c6)) (q (w 0x1dec4d4864305d6 0x15fc4f787650e8a 0x265c10882af0b06 0x7b61fc82db0e7e) (w 0x1bc40f686471279 0xcc41d085e90afe 0xc0c3228403084a 0x190c16d87450ef6))) (q (q (w 0x252a0f6c3f905d6 0x30ac38544938c8e 0x543788493061e 0xe842f481ed129a) (w 0x191420184250662 0xc0c2bf880a83db 0x190c16d87450ef6 0x191c40483f905d6)) (q (w 0xe840f686a11632 0x36c19881710c6a 0x201a06dc4030102 0x10fc0b8c80108f2) (w 0x274c04080db087a 0x36c21e843f0cca 0x2540a1801483db 0x1f449f893d1286))))) (q (q (q (q (w 0x5c405384790b4a 0x7b4053c647027a 0x10ec21f843d0102 0x13dc1cf40db81b6) (w 0x69404986908287 0x36c46540938bea 0x2fec2bb8ad283db 0x17742ca430387f2)) (q (w 0x19cc4af439f8bc6 0x15de06d88128aa7 0x21622cac0db115d 0x25f4181837109da) (w 0x30ac41b43038662 0x165418189450dbe 0x36c4be81ed12ea 0xc92181c6430aee))) (q (q (w 0xc9615189851562 0x30ec13180f50445 0x1b7c4a289cb06e2 0x257c3398325106e) (w 0x165400a857b0afa 0x150c32183030c0a 0x7b44b483f90806 0xcc406d897d055e)) (q (w 0x21c45743038aee 0x223c2bb830312a6 0x2162181c0db03da 0x265c4d480f10da6) (w 0xb6c36f873f106e 0x22bc09b89530c86 0x7b41fc8403084a 0x25142bb8303121e)))) (q (q (q (w 0x9a078c0db12fa 0x6e45ef80951542 0x15ec2c18953004f 0x229c4af88af002a) (w 0x100c4a280f112ea 0xabc0f6896907f2 0x36c181890f12fa 0x75c0ee826081e3)) (q (w 0x12ec25581430fae 0x3e442c81910152 0x254c17580ab01ea 0x223c33286a3026e) (w 0x2f7c03882bc8153 0x254c4af81b9012a 0x2a44ba85830b02 0x20440980150af6))) (q (q (w 0x25f4181890f01e2 0x7b406d89690806 0x266464589b6812b 0x1f5c47a84810632) (w 0x24c57680d701ca 0x204c1d2807d046e 0x1b5434a80f910b2 0x254a049c88f115e)) (q (w 0x192c09b895f0afe 0x254c2be82728157 0x223c40980f1810e 0x2544b48015121e) (w 0x3c20a1c0db03da 0x24c4ba41d7911e 0x165400a81430af6 0x243c04a81ed12d2))))))) (q (q (q (q (q (q (w 0xd04569414381b6 0x17244e681dd8476 0x50409b8053128a 0x10944ba86951026) (w 0x243c44789690806 0x204c078890e846f 0x25a400a8143046e 0x223c0f680950b2a)) (q (w 0x9c4af40f181b6 0x15ec2c1858112a6 0x2ac4ba40278662 0x165400a80f1004e) (w 0x25a420181ed012a 0x19840d0409581b6 0x2b4c1a0814c81e3 0xfe411182628287))) (q (q (w 0x50c42c80f90562 0x10fc487808706e2 0x7b421284030876 0x25421e89451026) (w 0x36c4be8595111e 0x5342be8552829b 0x100c212814312ea 0x10f44a283710876)) (q (w 0x223c409808712a6 0x15ec04a843f121e 0x36c4b48595002a 0x21c0ee414d83da) (w 0x7740eb897483bb 0x1a5c2e481ed002a 0x25144878595029a 0x10ec21e843f1026)))) (q (q (q (w 0x36c4b4888f012a 0x1fca04ac403084a 0x10fc48140db830a 0x2af44a5414d887a) (w 0x1b2428b830f0eca 0x10ba0ebc43d07f2 0x232426d82af10c2 0x3d445f88c3119e)) (q (w 0x191c349869f023e 0xfe415a846b00fa 0x2043fd8095019a 0x33442bf88c083db) (w 0x2322111c8b90456 0x5445c82230dee 0x20420181ed118a 0x7b604087fb0652))) (q (q (w 0x7b421e843f13a5 0x1a2a0f6c6650ff6 0x2ad4238856b17a6 0x18bc1a68c35030a) (w 0xabc40680eb0baa 0x205c2ac862509b6 0x26640dc8c7f100e 0x9845d18263053a)) (q (w 0xfe4201869f0c8e 0x191404a80cd15ca 0x84404081ed0e46 0x15f440681b081d7) (w 0x20441bc87ff1012 0x7b404a80cd01d6 0x201a075c8010102 0x202440885830a72))))) (q (q (q (q (w 0x4f41fc83a10bd2 0x3ac198846f0c8a 0x2040f684250806 0x8e464e8c0c81d7) (w 0x47c1c781b70447 0x11ac323807d010e 0x15ac345423795ca 0x6143b18ab51352)) (q (w 0x30ac3718825186e 0xfe434f8647120e 0x191c483423b89b6 0xabc11d890d0afa) (w 0xaac1d08015120a 0x1c8c11b89031212 0x3340408403084a 0x8de07581ed012a))) (q (q (w 0x75e0c2849703ad 0x20c441783ab1059 0x24ea0ebc4db03ae 0x75c49f86010756) (w 0xe8434f86471856 0xeba0ebc4030662 0xe842f481d71856 0x8ee32284030662)) (q (w 0x6c4155c64712b1 0xe84249823b0b06 0x3ac11b84030662 0x25420d8c08103da) (w 0x6c445389650756 0x17a40eb82af07f2 0x8dc20183310742 0x2040f6864501d6)))) (q (q (q (w 0x24ec2c180148363 0x75c0d8893f1286 0x100c32283a10bd2 0xcc4075808103da) (w 0xbac0ff40eb846e 0x25341e4830f0c86 0x16bc49f896512b2 0x166c2d080150b56)) (q (w 0x8dc075857b0b1e 0x2c640b840eb8102 0x3ac350850d0e46 0x203400a41718102) (w 0x2c6440588090afe 0x191c66484030742 0x2040f680eb0d42 0x300c3c141b182e2))) (q (q (w 0x253423e864305d6 0x15ec00a85ad12b2 0xe8432381710362 0x100c07586a11992) (w 0x29a075c08103da 0x3ac21d843d087e 0x232c053c08103da 0x204c0a0805281d7)) (q (w 0x18144a280930d2a 0x25a400a857b0ffe 0x20407580a7121e 0x9f2029c095019a) (w 0x3ec20486bd05e2 0x2ad426889ef1352 0x61424b87650ec6 0x20dc06880cf186e)))))) (q (q (q (q (q (w 0x25f426d82af1496 0x1ffc4a9864300a6 0x23cc04a80cd07f2 0x3ac05389450102) (w 0x91c121870280a7 0x26a41cf8c748127 0x2ad42688763007a 0xfe44be84db186e)) (q (w 0x33c3258497030a 0x257c525883701a2 0x25d43ff89530afa 0x25406680eb00a6) (w 0x25144b48081002a 0xe5441b4053814e 0xfe409b89531496 0x25140408095019a))) (q (q (w 0x50605388cb00a6 0x232c0a080ab12f9 0x29c4b48081002a 0x9c075414180a6) (w 0x100c029814112ea 0x29c4b48081002a 0x27340ee814280a7 0x1434447890f06e2)) (q (w 0x2a44be4137826e 0x10942018053026e 0x29c07588130102 0x100c21281370156) (w 0x14c4b48081002a 0x2a6053881301d6 0x1d54130871b153d 0x92418482ad0862)))) (q (q (q (w 0x3d40db87ed181a 0x216413181770336 0x1fd461d807d010e 0x9c4878371139a) (w 0x3ac40980a912ea 0x542bd80530a1a 0x25406683f90806 0x29c44789690102)) (q (w 0x100c276815c804f 0x192c4be405387f2 0xab4130828b00a6 0x25d4027832f0492) (w 0x6dc09b8239181a 0x5404382630af6 0x3d43f688591196 0x30ec0bb819b0322))) (q (q (w 0x2514487807d0fea 0x10ec21e843f1026 0x29c4b4888f004e 0x109404a80cd0102) (w 0x4e424140278806 0x25607086d680a7 0x2432010c1010041 0x5ca053c81100fa)) (q (w 0x13043eb409f813e 0xf741ac40a9895e 0xa3414987008157 0x4de2008c9081d7) (w 0x50606c80e70f55 0x2cd20a1c70317c5 0x82432c415d8b6e 0x6c6257841a82e3))))) (q (q (q (q (w 0x172c29084150ab9 0x776231813c83af 0x5c20f6c45f13a1 0xe1c211417188c6) (w 0x8de2308a848413 0x8ee22c83d30a65 0x9f622c83dd0a65 0x5aa149c4630cb1)) (q (w 0x1e41ac416b850a 0x18cc29142bd88c2 0x17c08c42f186da 0x177c18989c08607) (w 0xca64c78ba4864b 0x118403e859d06b1 0x27457e434d85f2 0x26a4194409d831e))) (q (q (w 0x11846264329932e 0xdc607b885486db 0xde62d6847d12b1 0x2e5437e82290bd9) (w 0x256a1c7c37908fa 0x16c36580010802 0x7dc19e83450036 0xc72000c211061e)) (q (w 0x10ac2b6401b87ae 0x8dc007405b8c6e 0x6c41aa83a7065e 0xbe4230807d069a) (w 0xd64023834e8363 0x7de5128816808f 0x8de44484271851 0x8da18ec0ef0f51)))) (q (q (q (w 0x6c211bca571352 0x91c30643958b3a 0x295c4d48cb2874f 0x110448743ab8bba) (w 0x136c17843af928a 0x98433a841c8803 0x200220ac0e908c6 0x168c04044278882)) (q (w 0x10be1758bd68857 0x25da237c4e10a31 0x146a240c9470d4a 0x12740984493830e) (w 0xadc0e384ea8263 0x216407c8b9a856f 0x9c4bd843f07f2 0xa140aa813a89c3))) (q (q (w 0x19f4064c1670192 0x14dc0c8881282cf 0x185432c44eb8956 0x19e41b0836707ea) (w 0x6a41c045218956 0x12ac290838187d2 0x14dc0c9853309d6 0x7f409d41938956)) (q (w 0xa140a9811e89d7 0x59c21c83490cfa 0x14dc299819318ae 0x67429b41678956) (w 0xcb21a4c53307d6 0x32409d84390016 0x2e327867d050a 0x55433e432d98ae)))))))) (q (q (q (q (w 0x1486255853718ae 0x12ac29b83670015 0x2e2908c570326 0x672290c027100a) (w 0x24d462b867d02aa 0x14dc29083eb0702 0x9c0c984ab0a66 0xe040b389348a43)) (q (w 0x12ac29080270a66 0xe0600b808082cf 0x59c1fa832d126a 0x9c29081970336) (w 0x14cc29b836106ce 0x54a0b3c1930956 0x1d2c2418153850a 0x263c21a432d8956))) (q (q (w 0x1b9c3748a7b0f9a 0x13b407c830f02c6 0x249c48d81250572 0x248c32286470906) (w 0xcb4425891511fe 0x14dc0bb800b0cfa 0x2e0b381930956 0x54c0ce8c3b0101)) (q (w 0x14dc24180c902aa 0x14cc00583eb0326 0x13aa005c4ab0cfa 0x9c45e40c98022) (w 0x264c5e641539176 0x59e1758bcc82ab 0x64e5f38027154d 0x19c2196c4f30015)))) (q (q (w 0x1a2a1fac66d0c52 0x3232275c4df0bc6 0x110c20945218b02 0x59c58e8ba48a47) (w 0x22e229cc3f9087e 0x2bba03cc7db00f2 0x3b422241bf837e 0x4b61e2812c888b)) (q (w 0xa2c14b8a0904c1 0x157632289268aa7 0x15ae32f865d08ed 0x246a2bbc4410801) (w 0x13945d245958c8e 0x5a387fe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,59489890207579535826675440385354440720),(4,119860593524869),(5,9445872500154973249752),(7,119860593524871),(9,119860593524883),(10,761166618121920597),(11,1121528813467279513),(12,812120101089475198925517660165),(13,70126220906301878401376392),(16,810735354369990788),(18,68916741616796746657218708),(19,16979255381),(20,20771662175343573903664473109309235260),(22,108313439338637),(31,12027664488512367419431),(35,8560262142083443753095),(41,999920078253678751),(45,108202919607636519708975187),(46,309519165702405850142901272593),(53,5903665252851260727429),(55,65289853509024612403519621),(60,810732054760718352),(64,168),(67,76473007604734096521314457),(73,1842034377115516977),(74,99517480542361),(78,72845455265538925143466129),(79,67103020796430335752716433),(81,9187564012436163166344),(83,1080956828496298056),(84,1139547059999383758),(85,70125999545371894375547016),(86,8302007703608214364295),(89,75262273661880487138467913),(96,4686035998007800537161),(97,10404368998033204142103),(98,972865490711109768),(99,68914417101837637952241694),(100,89620802142363),(101,968373436358566035),(105,126112335646474244),(106,67103500276667713489936531),(109,85772108308513),(117,1819512527667970077),(120,2576170584952838601561957374214188),(131,314474552489441286234153926688),(132,1013428127148531847),(134,9297920205609078169724),(135,309521886228262385869476298788),(139,68009493755174777175212166),(149,257522056942897136030431387656),(150,111225344864159682825822285),(151,111225344864161882049978405),(152,2535581005434293308912123336982557),(155,1540282755513507859),(158,1139547611097399465),(160,8265100695865148883040),(161,277332120402588641210264829996),(162,314474553079768619037713752093),(164,9482765992151152566436),(165,19275996696640531701791573239889805385),(166,1008916273667170389),(169,139102583947444),(170,126034796825896133352792132),(173,7969898762884168753285),(174,125905088127045),(175,7969952816526467080339),(179,881448370804924730888380129353),(181,57430950143215849929097358),(182,67103020661321796974485639),(184,9445854479156642119833),(188,3023169),(190,106390084249006641502658592),(198,77380144848943670346776751),(201,9335034403677772824780),(208,262470492037476332793191841836),(209,12986944727638820331537),(210,77380661380308926490812592),(211,1044961021658767556),(212,1153058409174278345),(214,15237573618615762698299),(216,5132024103423785234220576025157785),(222,8707908163811694452869),(223,1044961021927006341),(224,136904231075936),(225,1026919682631049348),(229,1139510222534189209),(233,314474552969101674194794111049),(234,126455515504774),(235,76473745654669071571689685),(237,38387564200849228427763744),(238,9335174030109695090841),(246,1153058408100339881),(247,1769972931565568044),(251,139647976980564),(253,13245334270803194994789),(255,19275996696640531701773554442528407620),(256,102266259734690),(259,8560320691077555454101),(260,8744747601617900642452),(261,517497323985521333182413652016),(264,67),(266,12148121748),(268,9445872508401712857269),(271,623994324093648022934819766405),(273,38552277396537348002961845125104337028),(274,1720444884831576111),(275,13503521126143398363185),(277,9335174030110769184968),(278,77078356174462170833584300),(280,31435871735624144177840135),(281,15385134060406556999719),(283,1022576860013924958494261960766),(284,574473094970082798192624205956),(285,77379554490089514330611913),(286,5192928280498603478425379494158486),(295,72845455265533977341075592),(301,623989487689483388551498858649),(308,138555176222822),(313,17114792038),(314,1049450876786745509),(318,77379554490089514330595529),(319,3449173),(320,126035017979635242799349786),(321,999917878961823879),(323,7859218291844841676948),(329,1153058409375506585),(330,14020088513050675290157),(340,210015244632123),(341,16710983782),(346,1153058407294771353),(347,38387896273771601955954735),(349,1148522919883980959),(350,70125556787483128968192145),(351,279807395833728110513388732462),(352,17047216286),(353,38386973837479377283309590),(355,138555176239228),(356,4686035998007800537158),(358,20771662175345689855908208085115224137),(361,9335065929974743072916),(363,62871706577752443885592712),(364,314470019017617729175188652064),(365,102762421305909871135760404),(366,32039670540121858879045636),(367,108202919607636519910301769),(368,887298196832829572),(369,896305396087570564),(376,38387564200847579227545673),(385,5903647236803349586055),(386,1026932878649892996),(387,1026937276964839556),(392,12617969311018801242119),(395,13208337187768711651407),(396,8892375574860163776647),(398,7859128210505707176070),(402,108203030288100962368938063),(403,8191327264457945718919),(404,1022576859644949537476464681022),(405,963883583378350214),(406,9445872500154771898583),(407,1035945575865442438),(415,15975389308679251820561),(416,7969957318475283374213),(417,111225344864159682556985361),(419,6678505071188846551193),(420,5192853998656006578546583369121944),(422,8449568166842304110745),(429,15053020595190753755202),(431,923326993851793540),(433,14020088509751603454037),(434,932334193106534532),(436,2576168111189302633407583976308806),(437,986377388634980484),(438,7859218291844371890324),(439,119860593524899),(440,1787976885251268612),(443,3969690555134157295794631275832246199942234148),(444,13208904643520984965193),(445,8560320691077555593380),(448,136905372737689),(452,1085493418036633764),(454,1139534415749677217),(455,3992146471252161624255490651304732565120294978),(457,13577312604388730724423),(458,626467181562602933467213013145),(459,309517654471344368206515503124),(460,13577375657532561621039),(461,8560320691077555593385),(462,623994323909329221329681359012),(463,314470926228392185669124931588),(464,9187509989583680348329),(465,1044928025571156005),(466,1148554259388268703),(467,13577312605488510992429),(469,1022576860013929463193266626622),(471,1117015866312695895),(473,315820256148460409418912161102249963167880),(474,5866753748655930482824),(488,9297875169613139968124),(503,4685995472758717956155),(505,881501563836135678651706933252),(506,1711436585126035516),(510,126113435359428612),(512,38387564200849228494987337),(514,76171182117838039713030308),(515,16711352446),(517,12544200349672429617172),(519,9187509996730573037737),(521,2352999702199755993894608833871892),(522,9482766001495927595161),(523,8560320693827206938773),(531,900803494868099159),(533,16175145161),(535,107598678072269438676803657),(546,8302025743299115393181),(547,1031445275377049801),(548,14564368470),(566,9335137996365679403184),(567,106389051208812818512216095),(569,102762974739760578751537172),(570,13208377720715449483311),(571,309519165997544756919495245870),(572,1139547610023534761),(573,574473699433001609407595872390),(574,13208364209366677250121),(575,108203546837467422882717769),(576,9482761497890326970464),(579,70126110063686956488917124),(585,12986944728738332016657),(592,13245311747856249012274),(595,1044961021121560709),(601,1026940575633997924),(606,14020088513050675388461),(607,125907571646597),(610,1139529467276009625),(611,9371662145907978174590),(613,1157563659411390688),(614,1135030266232471708),(616,240188780772721991280060792854),(624,9150296699125889671241),(629,14093884491595690663998),(632,2555846082366163931527589801771038),(634,126455716831366),(638,8560325171035266678918),(639,2535563671855448907461402672087084),(640,279805582297442758076450619465),(644,14093884496543895789647),(645,2576175539736601658792478325252116),(656,812122821726039217393512292420),(657,2352999702199645290908320149012500),(668,2353026940507951205492047320096841),(669,77380439947316950446899353),(672,815235655193903188),(674,38388006981253792948478012),(681,815235653582880829),(682,107599010140684363212816420),(683,139104932864213),(684,9445854487402173464648),(685,1153058409174204585),(686,136903425769556),(693,37783470270965980770877486),(699,4685981958111478079561),(706,1085497268072390820),(713,77380144799411771899814089),(714,136903425572948),(719,1153058409979388057),(721,103367843513966311968006217),(724,210021687222394),(729,102763306875729497698246724),(730,76169742915970285777748092),(738,837766848812695697),(739,1139547060267884750),(744,103366958002694580072947734),(745,1153060608197492941),(747,1135039063399170220),(748,1135037413527748780),(759,34156213156237184156237841),(760,13577312604388730871825),(763,222108462866476),(765,14093884491596093440031),(766,1144046262788341934),(767,314470925933343354736590716945),(769,1144045712428351662),(787,77380587593332631719747760),(791,9445854488501685108808),(797,111225861386504544165945392),(798,1153058409174081689),(808,1117024664284897353),(809,14647106653327127003140),(811,990910129817165977),(820,1711436585663037499),(823,2535603290470878943056945564057636),(832,7969808679346279424133),(834,14093884498193834369118),(836,15348127970173423124560),(838,574473094970082794889727213639),(856,7969961813278951940243),(857,981897982156275784),(858,1144031963700273247),(859,77380144848956864553672879),(860,287236245327382478658266857508),(861,1823994134176776196),(862,1842008532686258180),(863,77682782190775287533609096),(864,126035128795223068785541180),(865,2535588435190149223542019976560672),(866,279808000370424893023302664236),(867,3547447),(868,240188780772721991280061104160),(870,9998612718994336612418),(871,556749474090244277097970156648469169831942),(872,14020088513050473963612),(875,99517480542356),(876,63145550647122476797166260155119534116),(877,3350811),(878,126035128817741066922393660),(879,38387674854286575228133396),(880,3547421),(885,3547423),(886,3350817),(887,3219749),(890,3350821),(892,3579082729849721864223),(894,14499618272979467206722),(895,1783483730447679532),(897,1842030525603495980),(899,14093884498193632993367),(900,2109625641027444646751467171266582),(902,13577312604388730732561),(903,7748766872050630666602952947974206),(909,3547457),(910,3252551),(912,8264857501485405077600),(917,3481929),(918,3514697),(919,14942340130748496445506),(920,126035018123768025208995866),(921,14610298737421724516418),(922,3210030721795574898692),(923,80273342496875),(925,15532708012996233412658),(926,1139542110049312935),(929,1013428677710029001),(931,3514709),(939,92368775725188),(941,900800198816596040),(942,1013398437112299536),(944,954843394345042004),(947,103366958029716727928528918),(949,3514721),(950,1134987379439861884),(952,1143994578694602878),(953,1080944183911415920),(955,1032474637598514425730978979908),(956,3449189),(962,3449191),(963,3481959),(966,999917878961578119),(969,963850593599782998),(970,314470926191642825358326612016),(974,3481969),(975,972865490711134341),(978,15237560107816880586802),(979,1035908187637710950),(980,83572682702980),(981,1008886589873487968),(982,98965845491844),(984,314473645795076575262272897056),(985,4422080338314117699579800034803847),(988,255046176938117856474140295190),(993,14130714927699797540944),(994,125907236061293),(1002,7969754636150751002769),(1003,136354073264332),(1006,1031423831812808851),(1007,14020088513050473963580),(1018,8301940149613870915732),(1022,72846340934460285912645768),(1023,125906229469332),(1037,9445872508401713119436),(1038,2231322579063310946033274303594518),(1049,13208422760010325221414),(1054,38387564200851427920691238),(1055,689133764974657566),(1056,2292184663456931934276724996833312),(1058,1135039063399170237),(1073,1139534415078301844),(1075,8523422693281852891271),(1076,13577366650332836864017),(1077,72846082639502610793832584),(1079,1035937877538299975),(1082,13245334269153927553118),(1084,8302025743298712903840),(1088,1085494515534733448),(1089,1080990366486749295),(1090,9371972920119111884869),(1091,117110136447109),(1092,13208440776058035019846),(1094,7969952817076222886035),(1096,8449622213886123122823),(1101,7969898751338826875015),(1102,98966516506685),(1103,107599010140684363347304516),(1109,881448370657337257603008897060),(1110,102762421323925919114084425),(1115,77380144799411771899838671),(1123,13577312602189103489072),(1128,8302007697010741919892),(1129,2048751176628746425861783922286597),(1130,117110136406169),(1131,210015244501051),(1133,2109610786955935926285395390889992),(1135,8458230324885248585012813404741700),(1136,972885831676248197),(1137,1720444883154198590),(1138,9187383865151929393302),(1140,8302007728900203028615),(1141,38386973850990726257033248),(1146,136349240836228),(1147,8301741982433502462088),(1148,14020088513050675159069),(1150,981888633421389970),(1191,725163659088871452),(1203,633901471333153050184327233708),(1205,851279847053607069),(1207,9298240004618901356740),(1209,633901471333153050184327495884),(1216,103366958043230825345597513),(1218,846776247090651269),(1219,1720444885033271358),(1220,1720444885033271327),(1221,12617996333166656921622),(1222,7708157486397560813708492415868996),(1225,3416421),(1226,3023205),(1227,3383639),(1228,1139514621721690274),(1229,1720444885033295903),(1230,3416445),(1231,12617996333166656921670),(1232,14093884496544566927422),(1234,1013432525396541470),(1236,3383679),(1237,3137917),(1238,14130777986341454708796),(1239,7822108621017824526366),(1240,12617964806319058239519),(1241,1013428127551529110),(1242,972894630990479493),(1244,13614260143428863828028),(1245,2576175539736601708340871393149008),(1247,8302007698110253547656),(1248,13208364209916567396422),(1249,119309091897416),(1250,119307279958088),(1251,14563311688),(1253,119307280056392),(1254,14563409992),(1255,990910679572979865),(1256,1153058408301666473),(1259,3121473),(1260,1031448024491663561),(1261,2271904730338006202848682145497134),(1262,2576128491667288936085707345477676),(1264,3137889),(1265,2150128559605231334346751075393563),(1267,1148554809748234456),(1269,2941271),(1270,68916815471344631649206420),(1271,3416405),(1273,103668968123693699798007840),(1274,2535603292888472296343975930331168),(1275,240188780625111996147993804832),(1277,959366238110498973),(1279,210015244730462),(1280,65894390187793823386845316),(1283,940942028867007175288410374204),(1284,84122639433756),(1286,5866771764703841648776),(1288,8117540287063462060180),(1289,314470321470415540720478142508),(1291,990910679572979869),(1292,16711139414),(1295,136349710721108),(1296,574473094970082794893888102536),(1297,1134991228737126484),(1298,1143998427991883860),(1299,13171484234767120597040),(1300,1080948033208582228),(1303,136902620135496),(1304,13422477384),(1305,117110606307475),(1306,7933005284632488460420),(1307,8560185559446818193543),(1309,8560262140434176327816),(1310,9445872508950931939516),(1311,119310501748822),(1312,119307279974472),(1313,2924885),(1318,139102516584605),(1323,3383655),(1324,2941285),(1325,136903760986196),(1326,77380587521269540660576461),(1329,77380144857964063808397509),(1331,9482747966750479745108),(1332,115154464449364470646194244),(1333,7969952819276588228756),(1334,972865490711117959),(1335,314474553411877577907929333820),(1338,2352999702199755993894608833773585),(1339,1044961021927170212),(1341,3449175),(1344,3449161),(1345,279804977834523939713378205728),(1346,1139529467276402889),(1347,1121528263174127700),(1349,8744801622820511883400),(1350,76171182140357687318487176),(1351,119860593524916),(1353,262463237744553761983627837444),(1355,2535603292888472287334577115463712),(1356,136905304703062),(1358,2793801),(1362,102762421346446116274118676),(1365,107598678076773038304157764),(1367,3514711),(1368,103366241001619),(1369,139100368904339),(1371,1121528813467664553),(1374,126034243351507530727178313),(1375,7708157486397560741648699153154068),(1380,8892402627796626964589),(1381,9187383869000824160409),(1382,2576175539735679267542296971943956),(1384,9298059812248247607377),(1386,309519165702405850142901403680),(1387,2292179711696774792755625400336416),(1388,103366240018453),(1389,7261716721353962852079567725461605),(1393,2352999700990719471290939779293204),(1395,107598678099293235598630948),(1396,900799097895395409),(1397,12618144956902162473030),(1401,240188780625143531241661005846),(1402,240188780772735502629034262550),(1403,716158662482231443),(1405,9297861642867715055701),(1407,76473745654672370307825840),(1408,1153058409375408281),(1412,37782510941183411803652118),(1414,9187383865151929393300),(1415,11806425148020893155345),(1417,7969714103204348756103),(1418,210015244755038),(1419,1720444885033295959),(1420,1153058409375604889),(1423,75263048623324056102576276),(1426,14093884496544566927454),(1430,3137895),(1431,111225344864159682557190192),(1436,314474552157359355011298205716),(1437,2109625644049796111800783270625302),(1438,2231322579062941979623303044972566),(1439,77380144799408473029337248),(1440,14093884489946423287870),(1441,1035945575865442471),(1443,972869339471618183),(1444,287233222348656069942127542292),(1445,972877036053012613),(1446,1720444885033213983),(1448,13208422760010325221446),(1449,972864940955279495),(1451,7969898751339095335045),(1452,14020097521898996146236),(1457,4686035993059998212127),(1458,6896633338210592205112010542325842),(1459,972894630655205529),(1462,4686035992510108082207),(1463,8302021240249378193558),(1464,108202919607636519171989542),(1465,62870636594538024132477063),(1466,38388006981251043833643039),(1468,1135011021691650204),(1470,125906229338245),(1471,13208364209916567396390),(1472,117658348609669),(1473,16711139430),(1475,4686035992510107738141),(1476,13577312605488242302993),(1477,77681785940487368946647176),(1479,1724912746170286112),(1480,11806488197315359408159),(1481,1711436585662906427),(1482,13208332683068834390054),(1485,38388006855147505152417814),(1486,14020097521899197399100),(1487,120960776315013),(1490,103366958029716727928602697),(1491,38388006850629059836379167),(1493,1720444885033402430),(1494,136905372737737),(1495,1135033560404377661),(1496,1135017067729715261),(1502,968391031027835033),(1503,14020088509750529450013),(1508,13208337187768912502791),(1511,108312969494662),(1514,972895727079120967),(1516,1720444884026376251),(1517,123615801299341883471872004),(1518,1085478022457639057),(1519,1040457421158785193),(1520,2271899778577775274351287710793772),(1522,8560262138234951237713),(1523,981902380337037398),(1525,8301940156211544694937),(1526,12987070831177568550941),(1527,70126220906306276918108296),(1528,1117025213370474697),(1529,8412688192242478907524),(1530,8412688192242479177875),(1531,517285692445250616277695290870702271012946),(1534,122408425186410819356295234),(1535,119688342092277903713206338),(1539,119687567288493311217205314),(1542,574473094970082794893887996036),(1543,72846340893919642727358599),(1545,2352999702804366491168061698342932),(1547,12987449133546267705376),(1548,13208377720165357969481),(1549,1153060609002741965),(1550,631425893485965107655808901268),(1551,1589840495839526974),(1552,107599010100150317097787465),(1553,1067478469435760772),(1556,14093884491596093440062),(1557,139100368904345),(1558,1153058409979486409),(1561,14130768977492731273276),(1562,119860593524888),(1564,107598678058758090038738980),(1567,29319845722928921511714845),(1568,1013430876733087897),(1571,65289816597521516652134553),(1573,14020097521899197399069),(1575,1031443076219478164),(1577,118761551667348),(1581,309521886338924840862032855069),(1582,210015244730478),(1583,1080994217999245484),(1584,12618469214426132832278),(1586,1139543212447015076),(1588,2353039321721917269672125079879748),(1589,990909029500002437),(1590,1153058409979617496),(1591,1121513418358431897),(1592,117110606307481),(1593,881448370657337264749968695332),(1595,53199193144132843315757192),(1597,1013430877136019610),(1598,8302007694811383079048),(1599,1085469776657326242),(1600,9335065929424987136153),(1601,14093884498193834369086),(1603,38388006967746293205024816),(1607,68009936571621333592703129),(1613,1139534415280119941),(1614,1035945575865442455),(1615,160531650748437),(1616,72543851008943722880835737),(1620,1117016417277452433),(1621,9297996782197651308697),(1622,6494042136800291659911),(1624,1139510223205318804),(1633,227057674961006),(1636,1153058408905646249),(1638,16711581822),(1640,16711581798),(1644,1116980129031184516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711946 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25fa227c44f156d 0x1c7437f45af8c96 0x6ac0f98caa8b63 0x1a642cf41f383fa) (w 0x7cc013854083fb 0x21dc0d5800d04c6 0x3444787ad0c92 0x2bca003c011000e)) (q (w 0x3618783c90882 0x1fda008c6450ee1 0x12141fa4007800e 0x6ae172854b0846) (w 0x7ce18b830d0679 0x2632186cc530609 0x15b218bc2e70b7e 0x183201fc56f007e))) (q (q (w 0x15f42ee865b1372 0x12e422244238b72 0x12d4254836e888b 0x15be32488f48a97) (w 0x144a18bc49f062d 0x16644b7459f892a 0xd5403e87a88b93 0x1acc2d282e305c2)) (q (w 0x1c1af836506d6 0x172c23587a88b97 0xd7c1b2836b0d66 0x172e3ab88f5000e) (w 0x1e9c2598bdf0ead 0xb841b585810b06 0x172c003835f06ca 0x1d8463787a88967)))) (q (q (q (w 0xd942b78be7002a 0x12cc39b836b06be 0xb32259c00705c2 0x12cc3ab42cd8c82) (w 0x96a2e5c7ad0967 0x177416f425b88c6 0x172e2e588f48bab 0x25ea2efc6330861)) (q (w 0x14822f4c0270c82 0xfe421f8409153a 0xd4e1f083528bd7 0x69e1a781a712dd) (w 0x18cc31886290295 0x17b6073841e8297 0x180606b80e50f25 0x1e4a30ac0e111ed))) (q (q (w 0x107a312c06500e2 0x25fa13acc5304ea 0x22ac2044635892a 0x197e32189ef1326) (w 0x19b6231841513a1 0x1074260830518dd 0x118c0dc81b70cda 0x19c420a81708ce3)) (q (w 0x7e402681d482e3 0x1aac152819f17ba 0xdb42978159098e 0x31bc6298305050e) (w 0x191c1498261139e 0xc3463741f988c6 0x7e42d282a588c6 0x22cc0dc81b70366))))) (q (q (q (q (w 0x233c4938a2502e2 0x124425281a082e3 0x205a0fcc2910532 0x14720b8c97d02e2) (w 0x2c2148c3c10932 0x32186c0bb075a 0xeec579400d89ba 0x17041fa43ad89b2)) (q (w 0x85c01644158532 0x3560c580d4805b 0x25f210bc6a518d9 0xd5a248c43d1432) (w 0x186c0f384fd00a2 0x244c40b8acb00fa 0x196432489390882 0x2e0c2b381710b42))) (q (q (w 0x17b2252c8b30876 0x12944be45c185f6 0x12c420e44918922 0x17b606e841c894b) (w 0x274225cc4b90839 0x221c1828b0d0a5e 0x1ffc629841d16ce 0x155c51188cd08d2)) (q (w 0x133a338c0810806 0xfda1b3c35d06ce 0x192445e43f78752 0x280418d80088ce7) (w 0x1a4632488ca8d17 0x226446083950ff5 0x232a1cac8c30afa 0x22e434883950c8e)))) (q (q (q (w 0x1274504841c872b 0x202348c403090a 0x26b458a455b8ab6 0x166c58c4693913a) (w 0x192433881528d2f 0x11a42ad46b3919a 0x1d0c17c85c88ab7 0x10d41ba89dc8b93)) (q (w 0x3d4308860d04f6 0x7a4090823f0b8a 0x71c0cd8077097a 0x1f6c3158637038a) (w 0x21bc5c485d50ae6 0x5445d85c91172 0x196c46288b510ca 0x1f1c4ce85dd0ace))) (q (q (w 0x22f43e5879d14f6 0x22642cd84690c92 0xabc64187c90f0a 0x1a6c46786a1119a) (w 0x9ee2ad86a51192 0x1f1c32d85690465 0x1a8446682af1906 0x1a94464869b119e)) (q (w 0x3e44df88428467 0x88423b443581ea 0x4d40da860f0402 0x120c2af80f30492) (w 0x1fd406287db08e2 0xf4c1f58a8f151a 0xee429385310a5a 0xc2418983571476)))))) (q (q (q (q (q (w 0x9e431c82590aea 0x1e742ee88b510ca 0x226403e84350f96 0x1f3c36387c90f0a) (w 0x232446682af1906 0x22ec32083f90466 0x160445c84bf0b92 0x166c32488bd04f6)) (q (w 0x1a9446484691132 0x1a84466869b119e 0x31f2079ccd10ab6 0x9240f587db005e) (w 0x46a09ac071047e 0x11a44f340df81be 0x79c0d786b8836b 0x71444c8071026a))) (q (q (w 0x16e42be81fb16fe 0x196435288c91106 0x11a431f81b5119e 0x191c46180f31182) (w 0x192464d8152826b 0x4d62348135119a 0x1b420dac3811191 0x8ce32d89891356)) (q (w 0x4d413cc5a50101 0x7ec23f867284f7 0x3cc460827b1172 0x4d42c788c30d66) (w 0x6d444c8645119e 0x52e0a582cc826b 0x22e213dc17b0289 0x5c44c42cd90d2)))) (q (q (q (w 0x1ed44d485a8886b 0x196c21a88c90da2 0x10d607988c1199a 0x196c58a889d1865) (w 0x333426980f31182 0x11a407184b888e3 0x178c27f447788e2 0x1f6c03c82d688ff)) (q (w 0x8fc12483b9077a 0x13fc2f1860d0c16 0x1f7c25e8399051e 0x1f1c3e5899d0f3a) (w 0x13cc4218a8f1312 0x5445e84f909f6 0x18fc26988c5116a 0x1e60cb85b90cb6))) (q (q (w 0x230c03e8867022d 0x1e42c1857d1172 0x11c423b88bb1132 0x10d466680f31182) (w 0x1aca03cc6b3036a 0x15ec30941178cca 0xfd43de879d0cb2 0x23342dc889d0946)) (q (w 0x1f6c40f8249022e 0x14cc0cd81970772 0x3cc46084690a6e 0x6d645d88c900f2) (w 0x2043ce89d10599 0x1f6c44e83f50f7a 0x16e4234819b032e 0x2262166c0f31182))))) (q (q (q (q (w 0x233c4dd88c30b1e 0xb3429d83b90c8a 0x1e423486590af6 0x6d424288bb0c86) (w 0x3cc46088cd0b72 0x14ea08bc1171192 0x1e416689bb0772 0x230433885b90c7e)) (q (w 0x19642bd88c901e6 0x230c32288cf08d2 0xc120dac1170c8e 0x14cc20d837d0696) (w 0x45c32c81b5090a 0x1e409a80f308d2 0x6d607f87ac822f 0x6d208bc381022d))) (q (q (w 0x7ec44441b5820a 0x193c18488c3059b 0x22620dac1b50872 0x220c4e0886f00fa) (w 0x22f446181fb0afa 0x233c35088cd036a 0x45c35288c90d36 0x3cc460813500f2)) (q (w 0x16940f442d788d2 0xabc6438899047e 0x2dfc43781c505ae 0x220c2be81fb1382) (w 0x23340da88bd1186 0x1e435288c90d42 0x11a407988c1026a 0x191c08b869b119e)))) (q (q (q (w 0x3ce1bf835880f3 0x7a40f382510385 0x20f401081c5033e 0x107c26282af05f6) (w 0x1e403e82870b4a 0x233c2a186471186 0x45e23188cd0c8a 0xdb209ac9e302c5)) (q (w 0x233c26d8899022e 0x45e03c88bf0c8a 0x45c45c844105e1 0x22fc32288cf09b6) (w 0xabc41e411780f2 0x45e08b8cd0836b 0x2c920e1c76b0ef9 0x1c7437e8bff0cc2))) (q (q (w 0x19240a942d78e3e 0xe9a1a5c8cd0806 0x49c23a81a1057e 0x14fc09683250252) (w 0x6c426288c1103e 0xe540c081630ff6 0x1e143ce8557117e 0x1f3c3e487cb0dd6)) (q (w 0x231445a85dd1852 0x233432388c30b4a 0x226407c82b91176 0x13b445c834b1386) (w 0x233c32488bd1086 0x4f446442b98c8a 0xd2c4e188990572 0x164c40d42b9919a))))))) (q (q (q (q (q (q (w 0x12dc54289d9134a 0x270c45d88cd0d42 0xae40b088b90696 0x23344e1813c8573) (w 0x121a1bec34b1132 0x6d408b81c501ce 0x1fec03e81b11182 0x22fc26d837d1192)) (q (w 0x22f432388c30572 0x22ec44c85a50c92 0x233c46688b90696 0x7743fd41178c8a) (w 0x191c46184011192 0x45c2208645119e 0x2264466842502a6 0x6841738408822f))) (q (q (w 0x26845ec86290c66 0x1d943b189ef1352 0x210428e82470486 0xb6426f88eb0b02) (w 0x189a0d8c3c90bba 0x45c33941dd87ce 0x19242ab8152822f 0x45e08b88bf119a)) (q (w 0x29a20a9c2d7007d 0x2e3c4c342b98c6e 0xd2e010811c85af 0xff21bec0771131) (w 0x10b44c5801f007a 0x27bc4cb840d0812 0x136c28987650ec6 0x1e43fd439587f2)))) (q (q (q (w 0xe9e45f88cb00f3 0x232a120c2410e05 0x2c5c08b43e78c8a 0x14641fec7631352) (w 0x100632488bd09b6 0x22f2216c43d0ce5 0x19042168649072a 0x61440f84b11176)) (q (w 0xee41f388cf0802 0x232c08b83a7090a 0xe9c1fe8ccc872b 0x136c66643e79196) (w 0xee40c383e70a32 0xf9e46583a7090a 0x1f6c0ca837d0245 0x133c071846307ce))) (q (q (w 0x14341ca84c90ff6 0x45c332837f074e 0xdf646586731196 0x45c3228b17119d) (w 0x295c4d4870e86ff 0xeec28943958bba 0x86c04743a789be 0x22ec50482868437)) (q (w 0x2604329873287cf 0x1e621fec4db0bce 0x21a42dc815582aa 0x306a200c63f0afe) (w 0x654047442d8d2a 0x281a047c0b50172 0x183221ac993133a 0x5562ee857d02aa))))) (q (q (q (q (w 0xb6a238c5831711 0x27bc17585b91556 0x2cb444444779326 0x159c1c744878bf6) (w 0x13160c28c5a871f 0xbbc1ff8bc907f9 0x30842a88ba50866 0x1f244c98a7b0f0a)) (q (w 0x14fc31f84db0f8e 0x13262bf81d3061e 0xffc1fe82ef0031 0x11f42198c210076) (w 0x13242bf8b95174a 0x1f1c4c984db061e 0x1f243c28a8114f6 0x9dc39d40198a7e))) (q (q (w 0x196c4e383f91316 0x29ec26d843b0c7e 0x34a01dc53f0f92 0x19ac05f82f3028e) (w 0x125418a840d0812 0x15c41fc817d1316 0x27bc21d863f138e 0x1e1453d87c7133a)) (q (w 0x14fc3e6876b0f92 0xfe424a8bf6817f 0x196c01d80bf138e 0x27bc26d843b0c7e) (w 0x6201dc7c7133a 0x8442b3803b06f2 0xee3e487850876 0x201205fc5cb0ee5)))) (q (q (q (w 0x24d20a3c803004e 0xd92177c923004e 0xc72179c0d901ce 0x39c47a431d81ba) (w 0xf7c1ac437981b2 0x40418143fd85ea 0xffe4eb8b9c8607 0x21a18ec0e90639)) (q (w 0x12d413e4087800e 0x11f622c874284fb 0xd8a217c643085d 0x190c0b343638c82) (w 0x13263218c7282cf 0x8f20a1c5ad0285 0x16041d5423d800e 0x133e32185388757))) (q (q (w 0x1722152c0e90549 0xc2c1d644fb88be 0xeb6175865e8617 0x1f427fc46706ad) (w 0x14e653189728a5b 0x2de229dc009017d 0x9c48c455183e2 0x7c39a455b9256)) (q (w 0x13443b289ef0812 0x10f41fc817d1826 0x80c2a7417d892a 0x2c3407488c28ad3) (w 0x2c5c31f89ac8ae3 0xa2c24289611296 0x31c44e7866d0d7e 0x1924496807d08be)))))) (q (q (q (q (q (w 0x5144a545739186 0x2764417885312ba 0x65c0c88671002e 0x5dc2b9893d0a5e) (w 0x18bc2b88649125a 0x1b420a2c9071016 0x161c25345718cb6 0x23fc44382a4894f)) (q (w 0x28c448480150d2e 0x22e423486590af6 0x242400a8a2e8ae7 0x15f41cd89048aeb) (w 0x243447f85750af6 0x22e432389070d4a 0x2d6466187b48737 0x12e43ff8bb1120a))) (q (q (w 0x241c2ee839b01d2 0x1a9448684690c8e 0x244c35089110cb6 0xe6e04088b90c8a) (w 0xe6e1cd85730101 0xb022b9c801121e 0x10fc16d416982d2 0x120466442c187f2)) (q (w 0x14342bf857d1222 0x120611c832e85b7 0x25dc4b685810029 0x8fc0f24575802e) (w 0xafc1bb860d035e 0x24942ba896086ef 0x244440a86710c8e 0x23322bac9371162)))) (q (q (q (w 0xb6c00a4587881e 0x19c4492858712aa 0x191c40a896112da 0xb6e45889370aea) (w 0xb6a2bac19b0fa9 0x1cc06f42db8c92 0x4cc256848281bf 0x12b616d897a8267)) (q (w 0x12b44a384db0b5d 0x25fc2ed8b408b0f 0x267c184864b0af2 0x251c21e89971352) (w 0x161c4bd858b095a 0xd4e17b83528b0f 0x16d22c5c46b1221 0x3ec59d407380e6))) (q (q (w 0x18a43d8458f862a 0x38441c86df030a 0x12b44a3843d019a 0x9a22d4c0e115f6) (w 0x205415a89110b02 0x2bac19c851484d3 0x1cfc4f789970eca 0x2baa19cc4db087a)) (q (w 0x102419a833b13e6 0x136c21e83f90672 0x54134897a866b 0x132c4bb896d1162) (w 0x2582134c97b095a 0x7642bf87630b0e 0x98c4aa81870a36 0x35c3ee87ef15a2))))) (q (q (q (q (w 0x1f408680771222 0x5421e82af102a 0x19144bf84db12da 0x25ec458811704d2) (w 0x16a20ecc4ad128e 0x25fc40a82af09b6 0x251c4bd81170c8a 0x12046064339895a)) (q (w 0x25542bf891108d6 0x22040dc81b712c2 0x28e2bd83190146 0x3d419a858b023d) (w 0x6144aa84d10c86 0x1b5c41c87ff092e 0x76440a83390146 0x9a4322897f09b6))) (q (q (w 0x25ec4588117002a 0xfe42568947087a 0x28e212896d0806 0x67c1f682550c41) (w 0x17641b383d10c06 0x314c4e78025050e 0x15440d981b7054a 0x19143ff826111aa)) (q (w 0x118c32382db0b42 0x7b626581ec83b3 0x7b448881db058d 0x25840c281d912ee) (w 0x249416d89470c8e 0x1db20ecc8390146 0x31020edc10501fe 0x57c08642698952)))) (q (q (q (w 0x22c407482870246 0xdb44468072850f 0x47a039c0e9023e 0x22c4074815f021a) (w 0xcc131407380e6 0x1cc0748bbd03b6 0x9840ac89ce80e7 0x1cc49b81d901d2)) (q (w 0xa1c07488b112f6 0x24dc324897a80e7 0x1cc231897a821b 0x7660c7830280e7) (w 0x1cc49280a30219 0x41422a889a80e7 0x76e0718122821b 0x2d5c062804f017d))) (q (q (w 0x289c61042878242 0x25ca163c5b90786 0x113c04043198762 0xce60c588e4866b) (w 0xcee0c084e30f61 0xdf420d43d18562 0xd662cc82f906b2 0x207c4218a21163d)) (q (w 0xb2426283d10612 0x19043fd865b09b6 0x22ec21e8117092a 0x1e445f8649117a) (w 0x15f4668444f8b4a 0x113c46781fd1192 0x22f400a87fb0a86 0x7f646288bb0c92)))))))) (q (q (q (q (q (q (q (w 0x136c01083390d25 0x12fc37c88cf1086 0x1fec0fe88c10c8a 0x10f408b84950c82) (w 0x22ec1fc8079117e 0x45a010c649117a 0x22f403c88bf0166 0xa5c09840b38c92)) (q (w 0x31fc5644131830a 0x2a3c14486670762 0x55c4ce865b06ae 0x18fc1be84b102b2) (w 0x10743e388cf02d2 0xf9c1b688c10d22 0x7b41ac837f0c8a 0x8420180e314d6))) (q (q (w 0x22e444c807d0b4a 0x1e445f866510ca 0x1fec32488bd022e 0x6458b4021903e) (w 0x22d446286471186 0x22f40108441022e 0x333403c88bf0c92 0x2cc01040199182)) (q (w 0x210c0bb834a8167 0x107c19d87b10602 0x196c26d82af0d22 0x22ec5048645119e) (w 0x8422080190166 0x22f408b8079117e 0x2fb200cc7fb0c92 0x1f34467876b09b6)))) (q (q (q (w 0x22fc08b837f0c8a 0x6432488bd00f2 0x192445e84410043 0x2262059c079117e) (w 0x18fc1dc88c1069a 0x1dac26d86930a32 0xdfc32287cd119e 0x22e4010843d1176)) (q (w 0x1fec32488bd0166 0x6424e8185027e 0x6603c88bf022e 0x22fc08b80c11171) (w 0x22f423188bb00f2 0x233c3fd801908ae 0x11ac3fd40218c8a 0x199a00cc0190042))) (q (q (w 0x8624c851306ea 0x75200cc0191195 0x33c5494079808a 0xfc41d4816c8167) (w 0x17c05c80b10706 0xb74456405f8132 0x96415982808133 0x105c13340b18cc6)) (q (w 0x4fe24b8924822f 0xc120abc6a314b9 0x5a620e842108be 0x5b60d0824317c1) (w 0x2fa0d0c0671625 0x7f60d081ed81fa 0x96649b80a31249 0x29ba133c4950819))))) (q (q (q (q (w 0x18cc3d842818cb6 0x4ca144c4db09a2 0x19c05f413389ee 0x2842159c0df0236) (w 0xc0623380e9096a 0x56c358810d017d 0xc7e18f834e860b 0xeda19cc38b0bb1)) (q (w 0x205219dc31b09f2 0x1274413434b80e6 0x8c1b2434d892a 0xdb616d894686b3) (w 0x52a1bac0271251 0x20a20a5c5b90b06 0xe7a1bec827004e 0x2bac383898b007a))) (q (q (w 0x1a2201ec43d09b6 0x142a1bfc443075a 0x267436c43838c82 0xe2e2dc863f1326) (w 0xe7e320863f1231 0x19041fc843d04cd 0x1762133c0270146 0x7b408e43a9843a)) (q (w 0x102400f803c83db 0x265c4d4827f026e 0x125432087b50f76 0x136c21e838307f2) (w 0x1904014403d8182 0xe44f780988053 0x1d942dd85e300b2 0x2a0c56b884111b6)))) (q (q (q (w 0xbac2c183c90346 0x5f201cc249030e 0x84426d854505a2 0x1e5a02cc4950c82) (w 0x31a430586311986 0x4de1ba89168133 0x5f62dc82eb0869 0x3c009856f0325)) (q (w 0xb4625d84b70012 0x15c21bac2610031 0xe2a01ec495007a 0x26742dc84350356) (w 0xe0e32d83d08357 0x63c5a9868103d9 0x237c14586dc83db 0x614571438b892a))) (q (q (w 0x11ac22981468763 0xf4614b8828876f 0xf9e009800f0a75 0x190c2b882b90295) (w 0xe4c19e42b98b72 0xe4e3cc8727077a 0x2b621f8c5e305b1 0x5f423b85550516)) (q (w 0x160c17586431326 0x1f7c0fc857082fb 0x160c15c41f98cb6 0x122c57a42b985d6) (w 0xf741f3440d89aa 0xc9415b81f887bb 0x7e632d85dd0afa 0x327220bc9ab16b1)))))) (q (q (q (q (q (w 0x273c29688e50472 0x1694323807d02b6 0x10d6324840f08ca 0x20243f981f91009) (w 0x1f1c4ce8211101a 0x196c4ff87c90f0a 0x2ebc5ac894a83f3 0x1f1c4ce843503f2)) (q (w 0x149c28f852b13fe 0x644e8840f0c92 0x119426986470cb6 0xd5a0fcc2db0ae6) (w 0x17b42598069146e 0x544938171110e 0x1924293851f1272 0x25c423285a513a2))) (q (q (w 0x258c2be801900d3 0x103c00c444f8c8e 0x113c23bc95708a7 0x7e62b9864503f2) (w 0x14ac29384351021 0x7e400c89d10a3e 0x14b20fcc57308ca 0xad40cb82870a4e)) (q (w 0x11942d28811014e 0xe6a053c1f9121a 0x321a143c01917d6 0x16e40da8ae70746) (w 0x1f1c4c982af0c7e 0x15f403483a38d0a 0x202440585a509a6 0x191c00c8287081e)))) (q (q (q (w 0x29c0fc82db0c8a 0x1a41cd880080d3 0x23fc013890080d3 0x332403485570c92) (w 0x2eb4034c0690d42 0x1a603480171002 0xd541dc82e518d1 0xdda053c07d0a5a)) (q (w 0xe8c02d84e507de 0x2dfc0e2863f0a7e 0x7ec2be8325056e 0x1f2c3ce87c71326) (w 0x201432d85dd18ba 0xc2432480a700b7 0x18fc2dc857d059a 0x119410885a50a7e))) (q (q (w 0x14bc64741f98bba 0x15640fdc019139e 0x5140fc84651012 0x199427d85730c8e) (w 0x30d20a2c6050ae6 0x2c58c827d0476 0x5141b686a1096e 0x11942d280690a1a)) (q (w 0x19240a3400b8ae6 0x2022034c6a11632 0x64207864900b6 0x191c40582110b4a) (w 0x1694005806905b6 0xc24053405b8ae6 0x14fc2dc857d059a 0x23e441640a78bba))))) (q (q (q (q (w 0x26741cf80a71232 0x6414387c7081e 0x11942d285dd18ba 0x29e16d865b0ae6) (w 0x26fc0c8815b03f9 0x20bc4968b8710a6 0x191c00c82870c92 0x5162b9807d08ca)) (q (w 0x246a0fcc2491721 0xb6c02d80a7028a 0x1694323800b00d2 0x7ea005c6050ae6) (w 0x2a6202dc2b508ca 0x64441a8857170e 0x5c02d8921032e 0x20d2034c47905b6))) (q (q (w 0x11e416d8b87050e 0x1924499805b1242 0x13f202dc0170ae6 0x215c05681fd005e) (w 0x1a458688e500b6 0x1694323801700fa 0x2042017c57308ca 0x1194005802f156e)) (q (w 0x14c4296400b8ae6 0x79c27e8b4700a2 0x1694323840302e2 0xbe15a807d08ca) (w 0xb6c156805d08ed 0x217414b84a308f2 0x65c0c887f11076 0x5c4bc81770336)))) (q (q (q (w 0xbc493847905b6 0xc6018847a80b7 0x1dc402784531441 0x314472802f0b4a) (w 0x16c586846500fa 0xbc0018030805f 0x1f402d8b0d0c92 0x1914323800b102e)) (q (w 0x2e2b984650b4a 0xbe275812d02a5 0x6dc11c8b431819 0x16943238acb03d2) (w 0x1f2c614403180fa 0x22242dd878717fa 0x28840d783090d72 0xb54145826104be))) (q (q (w 0xdf40c28031047e 0x640a3807d1856 0x177410885430b4a 0xabc013892f0c86) (w 0x2d4c35a405b8e36 0x18041068257036a 0x98412f8221038e 0x61416a828b01d6)) (q (w 0x30ac018837d047e 0x18142a18683028e 0x16c00c82af125e 0xba02dc0270e36) (w 0x16c3c587a30f9e 0x9c324892f055e 0x2c4e886ab0422 0x14fc2ee86050d06))))))) (q (q (q (q (q (q (w 0xbec23d402f8afa 0x1a610981bc80b7 0x206a029c50300a5 0x31c400c40a786c2) (w 0x5162be889e81d7 0x27a053c4af014d 0x4bc2a7409f8a0e 0x111400c412f8b7a)) (q (w 0x3b6076801882a7 0x620abc3e302ad 0x16fc36140e181c2 0x12244fa41bd878a) (w 0xf1c36141fb8cba 0x1f0455f420d8b86 0x54211dc6410e92 0x546251823b0dc2))) (q (q (w 0x62130c29f0031 0x97c00c41b38366 0x98e131801884bf 0x62074c0e90031) (w 0x261400c426584ca 0x35e06b801884fb 0x6206ec0dd0031 0x3bc00c40e581ca)) (q (w 0x6de0db801881df 0x62143c29b0031 0x6e400c429b853a 0x97612e80188373) (w 0x6214ec2a30031 0x273c00c429f8542 0xa8e35f80188543 0x621b0c96b0031)))) (q (q (q (w 0x2ef400c437796ce 0x85610a80188737 0x621d1c9990031 0x2d2c00c43ef96ca) (w 0x32e0658018881f 0x6210cc2190031 0x1cf400c443597ea 0x113e4fd8018888b)) (q (w 0x620adc15b0031 0x320400c44539882 0x11e62a0801888ef 0x62240c8870031) (w 0x9400c448991aa 0x12b632b8018804b 0x62259c7dd0031 0x1a0400c44bf8d62))) (q (q (w 0x57e0af801889a3 0x62275cb7d0031 0x307400c44f79856 0x140e558801889f7) (w 0x62043c0870031 0xdec00c4347868e 0x72e0e5801886f7 0x621d0c3a10031)) (q (w 0x2acc00c4507949a 0x144e65880188a17 0x6228ac5530031 0x185400c41bf837e) (w 0xa9615280188a3f 0x62293c5ed0031 0x28cc00c452b98de 0xc7618e80188a5b))))) (q (q (q (q (w 0x62134c2690031 0xd2c00c407380e6 0xc1618280188697 0x62297c6010031) (w 0x45c00c4095812a 0xc061808018822f 0x620f6c1ed0031 0x5f400c438b8716)) (q (w 0x14c650b801882fb 0x248a00cc0310031 0x138448740318b2a 0x177401f453b92fa) (w 0x9c42645418a7e 0x1bc47a45539096 0xf4c1ee406380c6 0xf4e2268bee80df))) (q (q (w 0x12e21eec28704c9 0x12640de455588ba 0xa5c320866a837b 0x18b431984c48933) (w 0x193c324895e8ab3 0x161e327895e8adf 0x2d410d802d04bd 0x10e460780490c32)) (q (w 0xfa422683230f1a 0x32463d836e805b 0x2d608582e11366 0x11344d98b6f001d) (w 0xb40ce40c98646 0x11f41f485930a6a 0xb6226841b173e 0x317c33f86a70691)))) (q (q (q (w 0x4ee09d81f5050a 0x7c411a87b30339 0x1bc43c833b0bfa 0xb409d848307ce) (w 0x32421b80430092 0x19345cf841b016a 0x159c223844d0c92 0x149a016c47d0ade)) (q (w 0x42418e40b5889a 0x322016c0b5005a 0x1c20d82e1020a 0x11f42268c6b01b2) (w 0x2d40a9802c816b 0x204a016c44d083a 0x4c32489b301fe 0x2d601684b50952))) (q (q (w 0x1504154812f0b61 0x295c4d487790f3a 0xadc3da87bb0f7a 0x14fc2be85710c7e) (w 0x1fa064c65b0bba 0x1e34011806305e6 0x313c0d383510b3a 0x25ec064895305f2)) (q (w 0x10944b4897512fa 0x19341c880070662 0xd443c683588047 0x8c4af40638832) (w 0x1a2c32484f90c9e 0x113400383e700de 0x12d425484b7090a 0x202011c0b5005a)))))) (q (q (q (q (q (w 0x2d4085804310d6 0x113418d89b30046 0x18c4da83648087 0x42444780638636) (w 0x2d4016844d0086 0x13e4011864907d2 0xc9c00380628087 0xb422684f90086)) (q (w 0x10e01183e9016a 0xb8c170842b069d 0x10c007854b0012 0x12d405a802307d2) (w 0x8e226802d0952 0x15a2016c0e504c9 0x13743dc4043840a 0x9c051406381f2))) (q (q (w 0x1fe0cd84d080df 0x28e59f85c70a79 0x19c22a81050235 0x26845ec80f080cf) (w 0x91c1de83c31352 0x55463487750486 0x14fc175864302ce 0xf4205ac5dd0afe)) (q (w 0x11a433880e90972 0x24dc35082188193 0x32448a80b50b72 0x24b446c892f0516) (w 0x191449c892b0c8e 0x32600b89330016 0x6bc23889950991 0x11a42ba82630fca)))) (q (q (q (w 0x1774005857f0a7e 0x5c4998647125a 0x320a06cc6451272 0x5e40fc40f1882e) (w 0x21343f2817b08e2 0x14bc65680ad0b8a 0x20a41d1829b04ba 0x13dc10c891501b2)) (q (w 0x3c449b86710d42 0x24e42ee82af0192 0x2c00b89330c8a 0x191c49688770102) (w 0x2e495893508d2 0x32625986250545 0x2042cd86590d42 0x2e49a84690016))) (q (q (w 0x32633280c91269 0x5441e3808305b9 0xdc26f8acd152e 0x1ec43f2882907a2) (w 0x5dc0c7818b0a5e 0x196c4978121023e 0x4040db84fc8107 0x191c4948083107e)) (q (w 0x195431f85a1055e 0x2c35580c91256 0x58449a86650d06 0xbac1e58a748107) (w 0x1f403b89010fca 0x24ac31f89290106 0xb52041c00b0192 0x2540c383d107fe))))) (q (q (q (q (w 0x8fc12a824d0fca 0x1dc0c78122812b 0x68c04187e5019a 0xe2c1c18765109a) (w 0x24042bf844305d6 0x191c49684030032 0x24ac31f80950caa 0x199434186ab0192)) (q (w 0x2c4948935055e 0x20fc4d4899a8033 0xa945ce80250f6a 0x245428a80e90902) (w 0x195431f89290032 0x24d400580c91256 0x1a4424a89148033 0x2c32a89290032))) (q (q (w 0x9d41314019926a 0x1124041c0e90526 0x2a2c4b340c9856a 0x1f942ed80770c3e) (w 0x1d943e381a30d0e 0x24cc1c585a1012a 0x24ac15c857f05d6 0xe8424a86410886)) (q (w 0xad448080c9122a 0x24b4157865b0032 0x24a433289350c8e 0x6649a8a190016) (w 0x16dc5528a4302cd 0x15fc1ba867b019a 0xee404e86b4812b 0x68c28e85170fca)))) (q (q (q (w 0x3660668262813b 0x27bc1d6840b035e 0x2541d1809d0eca 0x13dc4148497030a) (w 0x8ac495857f05d6 0x1a7c21d8a41147e 0x24b443b813d0c8a 0x24d400589290c8e)) (q (w 0xabc0d840958806 0x2743228938813b 0x24b446c892f030a 0x5dc18141098c8e) (w 0xdfc04e87e50d6a 0x8b449589390072 0x1e4c0d781b30372 0x72c14e80e104fa))) (q (q (w 0x160408488290a16 0x24bc21d8a410792 0x24d4323892d11b2 0x2c49480951266) (w 0x9f441f811c8073 0x5dc0c0829d01c2 0x110c084809d1052 0x191c49688d9125e)) (q (w 0x254499800b1252 0x24d401c86451272 0xbc043892a813b 0x191449c809d1202) (w 0x24a4323892d0072 0x24cc20189350016 0x13dc414402f812a 0x2c494802f092e))))))))) (q (q (q (q (q (q (q (q (w 0x1e4a017c019126e 0x2d4c062812301ce 0x2fca01cc077031e 0x4445c08cad0372) (w 0x189408f80390496 0xb201cc0e902be 0x20fc0db8b9f0cea 0x47c01c819f02c2)) (q (w 0x57c28986250246 0xcc428380e90192 0x296c48a800b10ee 0x24d400c8937005e) (w 0xa8433a80ea8017 0x2c48089d1005b 0x24dc017891514b6 0x228c005c9350032))) (q (q (w 0xbe07081228033 0xe617c846106ed 0x21e00783d5063d 0x11e04383df008d) (w 0x21e33a86b70745 0x2d4204ac5f90c41 0x2761fa866b0c0e 0xb62064c3cb0925)) (q (w 0x128c24c40e78792 0x42e1e4859e8213 0x7bc318871f007d 0x1ba01fcbd90d0e) (w 0x164037411b970e 0x6141e4852280b3 0x12ac168413b892e 0x54e25d8a3c827b)))) (q (q (q (w 0x55648787671269 0x25320afc4f30fad 0x204a0b3c909085e 0x2c0a3c1470aae) (w 0x67625b845282f3 0x64420789af0239 0x154c23480ad08f2 0x2056c19d05de)) (q (w 0x2c40241a78c12 0x13b4243400b804e 0x248449380ad0363 0xc400b8645061e) (w 0x2c0ce855b05de 0x2e040814702f2 0x222200bc18f00bd 0x1dc040405f90ea))) (q (q (w 0x2b6060806e80ef 0x3065ac89ab1699 0x295c4d488331341 0x4fc41c41478bba) (w 0x9c49c413f869a 0x9c3f24179924e 0x64402419d8fc6 0x7d63e1868683df)) (q (w 0x20210dc3cd0e19 0x6e404041eb83d6 0x8b606b82628373 0x104a11ac0d706e9) (w 0x190c22182eb0796 0x3fc08288f484eb 0xa160688bda84fb 0x2ca14dc4150d89))))) (q (q (q (q (w 0x2ce3208415177e 0x7f214ec5770061 0x19404041fd82b6 0x38e071855480cb) (w 0x25d20f3c1e70101 0x257a073c97d01ce 0x60440c42a38b02 0x36c40342b5830a)) (q (w 0xfe414b8b3881b7 0x245c09b892900e6 0x54e351815280e7 0x23d215bc00705c1) (w 0xb463d482b70a56 0xdac16886490325 0x1db4003836506be 0xb4622f83b68327))) (q (q (w 0xc92164c2c900dd 0x65403542dd8afa 0xb8623085c080d7 0x1ba179c6410b65) (w 0x2db4037430396c6 0xc962bf84ce863f 0xa52185c4410615 0x115418242958c7e)) (q (w 0xf601e806e860b 0x276a193c1c90b1d 0x160c163433b8b5a 0x18e2208062858f) (w 0x7e2085c4430215 0xfbc50f417f82fe 0xc5e320831683f3 0x5b2043c677010d)))) (q (q (q (w 0x54040416d840a 0x264c198854302ce 0xfe421f85d10e9a 0x168404040158afe) (w 0x816128808082cf 0x202128c2530101 0x166c04041b38366 0xd262cb808084a7)) (q (w 0x2021a7c5890101 0x163404043518b3a 0xd962c8808086b3 0x20212ac2550101) (w 0x92c040424d849a 0x77e0ef80808497 0x20203dc07b0101 0x1c4040407d80fa))) (q (q (w 0x1b6036808080e3 0x202030c0610101 0x73404041b7836e 0x73e0e78080839b) (w 0x2020e8c1d10101 0x1d404041bb8376 0x7860f0808080eb 0x2020f2c1e50101)) (q (w 0x7a404041e383c6 0x64e0c988f48103 0xd520f4c1b90ac1 0x13221b7c07d0856) (w 0xdde29f8b9514b2 0x7a21bfc46b1819 0x2b43c941e98692 0x1d6c34c87710c92)))))) (q (q (q (q (q (w 0x59c171836f0cb2 0xadc1af825b0ec2 0x1eac003836b0cca 0x64c05f88f50702) (w 0xc3c1648010815b 0x115c23587930eb6 0x1eac12d8761015a 0x199415b80bf0702)) (q (w 0xdac1af87a70326 0x4647a8647000e 0x1ea2056c2970a89 0x59c32c40118022) (w 0x96e03e80808327 0x25a215bc3e907a5 0x290421c42ab8556 0x93410042c98206))) (q (q (w 0xefc23742e384a2 0xc230805a86bf 0x1f4215835680b7 0x57e27c815e86d7) (w 0x10605d8041016d 0x248c42c830312f9 0x19400840b7926a 0xdbe03b81208607)) (q (w 0x3f608080fd0021 0x53a1c1c6451289 0x67a1c5c17b13c6 0xe8608f811d00ee) (w 0x48a1dbc6491289 0x2f541ca43bf8282 0xefa1e1c9a91852 0x64a1dfcb53031e)))) (q (q (q (w 0xcdc63443c78d3e 0x18fc16685b90666 0x94c481893b0a7e 0x1774355865904f2) (w 0x191c49e843b0c0a 0xf461c189490cca 0xf4e0e2823f0101 0x157a1efc1b90911)) (q (w 0x213a1f7c1eb0c2e 0xc3c0d843bf877e 0xffe0db82648363 0x6c41df440b81ca) (w 0x1f9c1db8929026e 0x25242ee843b1712 0x16041e889470706 0x6c64a28647127a))) (q (q (w 0x18a433082bf0131 0x31741548333066e 0x26a41ca84751832 0xabc0d8879714ae) (w 0x25242ee88dd0a7e 0x191c49e85810706 0xf7c09b4099928a 0x24ec1e88649128e)) (q (w 0x191c49e85810132 0xb409b4099928a 0x9e432486590d56 0x10ec30280991206) (w 0x213a016c9450706 0x121431f8b7501fa 0xa8428a811f1276 0x100c074803900b6))))) (q (q (q (q (w 0x251c32383831292 0x1924494843b078e 0x2514016894302ce 0x16e0ac83748073) (w 0x26626680e10246 0x98c0dc81b70445 0x120c02341b1823e 0x104409284d305ca)) (q (w 0x26a413f814f13fe 0x1ed43dd81770dc2 0x213c33581a10f82 0x20ac14b811b0946) (w 0x35c07080e50022 0xfe404c81b1019a 0x191c01c89170c82 0x196c0b386491252))) (q (q (w 0xb44a183c7128e 0xe0c4a4843b128a 0x12240db82a4805b 0x53448b803987be) (w 0x25143248929005a 0x5045f9402d900e 0x1f4038814d122e 0x24a4016843b00ca)) (q (w 0x11e2a18807076e 0x1f40a683df122d 0xb4023893b100e 0x98a016c3b71252) (w 0x140018047979e 0x3a4002cbf3083e 0x6e41bd409987be 0x1cc415412584a6)))) (q (q (q (w 0x1ce01680cd01c2 0x253c14584a30051 0x196c039811d06ea 0x245c01686451292) (w 0x24ec00a80f501f2 0x191c49e8425024a 0x245c1fc806f1206 0x1c409140998132)) (q (w 0x7ac27a81e68283 0x40439081bb029b 0x213c5a681c0829f 0x2abc12987cd029e) (w 0x44c00a85d11276 0x191c49e802d01ea 0x245c1fc806f1206 0x702089c09908c6))) (q (q (w 0x1bc01680f91736 0x264231891707f2 0x7aa0d8c84f029f 0xcce0b382a984a2) (w 0x94c0f5820f04bd 0x2e5452c8144841f 0x250c107893b05d6 0x7140ea80650666)) (q (w 0x1bc4818647127a 0x7c404c8463122e 0x59c12881e4828b 0x42400f80d283ab) (w 0x17842b582f308e6 0x2e2410d88c709e2 0x1e8418b899f0622 0x1cb44f7899d132e))))))) (q (q (q (q (q (q (w 0xf341a287270e4a 0x1eac3f380bd0492 0x237402a806500ee 0xfe4187802d127e) (w 0x16040d881610c82 0x1bc323893d1206 0x7e04c8463122e 0x24ec3f382eb0801)) (q (w 0x79c0f18253040a 0x5140ea8943003e 0x240c323893d0d06 0x264231891700de) (w 0x1ed4084882a803f 0x7544a183ab068e 0x24f443d8145055e 0x196c0f889030c8e))) (q (q (w 0x245c037801f1292 0x98a00fc09908c6 0x264231842500e6 0x97c08a816a817b) (w 0x734025820104c6 0x45411687aa822b 0x21ec05e89490576 0x7c0d881130132)) (q (w 0x123416684f0803f 0x5f416383250726 0x14fc17585b90296 0x94c11f89431276) (w 0x79c0f1857b02ce 0x2374116801100ca 0x240c187802d127e 0xfe40378647127a)))) (q (q (q (w 0x58404c8463122e 0x13c200fc01f0362 0xcf40f988ad06e6 0x1d1c4cf865b0cba) (w 0x265c52b87a50e5a 0xddc3ba877d04ee 0x15fc00a82eb0992 0x23740dc893b0a7e)) (q (w 0x240c187802d127e 0x19041fc8647127a 0x264231891700de 0x2f60d781b102c2) (w 0x84c2af401f803e 0xef4278411383d6 0xc940ff849f091a 0x237416685b90296))) (q (q (w 0xfe4187802d127e 0x15fc29f806f0c82 0x94c4a1893b05d6 0x2f40a7814d02ce) (w 0x245c00f800300e2 0x24f4481809908c6 0xcc0a6401f8c8e 0x191c212800308f6)) (q (w 0x7c235827900fa 0x1f4244837e8007 0x4dc355402d84f2 0x186c016864505f2) (w 0x534028835706aa 0x1f432381e703d6 0x6e423582790cb2 0xb6212801f0006))))) (q (q (q (q (w 0x13c08f80730381 0x191c6068239065e 0xce235827900fa 0x251c427863f16e9) (w 0xa2c24286750e42 0x3a407582a1023e 0x24ec01986451292 0x9e432c807d005a)) (q (w 0x109400f800308d6 0x8b40084003928a 0x7e032807103c2 0x201a016c54907e9) (w 0x6cc0f540338006 0x1160e680450402 0x2400780130021 0x3e27c88b68013))) (q (q (w 0x4e1a481b918c9 0x22022c04503c9 0xc494404f87b2 0x24e049835a80e7) (w 0x1140f580710021 0x3841a383dd049a 0x2660dc822d0692 0x2f617287c507e9)) (q (w 0x2e4045809b07cd 0xf6c1f340418082 0xd0a020c04107ca 0x6cc154409b8492) (w 0xbe0cb802e822b 0x26fa0a2c46700fa 0x52e233819103fa 0x1460f380510299)))) (q (q (q (w 0x129a039c073100d 0x2114132414f8376 0x157c2b08207070e 0x2020b5c34f0372) (w 0x6c61ac824d039e 0x27bc179815d06c5 0x1414004415d933a 0x2fa04fc09f047a)) (q (w 0x22030c06100da 0x6ec0f5406d895e 0xff203ac07506a2 0xfc205fc42b00fa) (w 0x179c16c41b389be 0x1f420e0c4df0776 0x19344be41d580f6 0x764035801083c3))) (q (q (w 0x19c06f801080d7 0xf6c1f2800880cf 0x7c6062801081bf 0x43603e8b57021a) (w 0xc3402080890021 0x22020c0610332 0x32a402080bb0116 0x57a020c0610332)) (q (w 0x1a8c051853707c6 0xcb4007800880c3 0xdba007c6a302ae 0x92c63b40898336) (w 0x28e2ee81f48117 0x196205dc635124d 0x179423f415784f2 0x1fb403b80808333)))))) (q (q (q (q (q (w 0x9f20f9c1c5047e 0x12c400441f580e2 0x1a42eb41fd8986 0x1a61a880750aca) (w 0xe8a03ac00706c1 0x1c22741ff800e 0x81600384fa8403 0xaea107c007068d)) (q (w 0x1c0434213800e 0x8f60038a34810f 0xb8a04cc0070131 0x1c0224251800e) (w 0xbdc07985d2800f 0x138c1648858808b 0x112079c42509a6 0x27841d3404586a2))) (q (q (w 0xc6c1b542778a12 0x23a2154c45507aa 0x307c08542bb88a2 0x79403c81ea8217) (w 0xc4c274836880f3 0x92402087ec858f 0xe3a020c975047e 0x1d4457987870782)) (q (w 0x554185830f081a 0x24d4479890f075e 0x11840ed42c98a1a 0x5c1bc811883b7) (w 0x1564364401780ee 0x257a166c185093a 0x1c466c42e386ca 0x6ec055806885e7)))) (q (q (q (w 0xbba034c35105fa 0x109c40240ab896e 0x55e23581568377 0x320a17bc05106a9) (w 0x295c4d48b7104da 0xf5c00442f98bba 0xc36265815685fb 0x23fa188c7970c25)) (q (w 0x19640ab82530016 0x240a18dc4690d42 0xc9634f8557185a 0xc9409b8bad11fd) (w 0x7ea09bc06f06da 0x75c32c41fb89aa 0x24a4326894883af 0x13e1f1804e864b))) (q (q (w 0xbf2036c4c100d9 0x1bc47f42fd87c2 0x1f415b43339202 0x115408642b786b2) (w 0xcde03b83b4821b 0xf7c19ec6491025 0x94c34f81d68687 0x15dc53b880083af)) (q (w 0x1cc40b81d71022 0x6e412985570c8a 0x29da0ebc6471016 0x204a1a2c2530372) (w 0xf7c40a434787be 0xd0c0eb81ee86ab 0x75e1aa834707be 0x3607c81810019))))) (q (q (q (q (w 0x1f5a06ec0dd04c5 0x5cc0b780a50272 0x211430b8078814b 0x157c07682ff0aa2) (w 0x97c32c82630ac2 0x75c33281b904a6 0x1a03cc3470c8e 0x1e03a8287049a)) (q (w 0xd1c0b7c64903dd 0xb3400387f282e7 0xc3c2bb84db1022 0x75c4058801080e) (w 0x5cc1a284270c8e 0x6fc06e801107be 0x94c03c81b9022e 0x116c0194007868e))) (q (q (w 0x1c1a3807902e6 0x2d1c029819e800f 0x5340048c0f04a2 0xe2402881eb03ce) (w 0x6e4154864f00fa 0x248a029c0990692 0x37651880798886 0x532029c45500a5)) (q (w 0xdea08bc01100e2 0x1c04c84cd00a6 0x204c28683490372 0xfda029c1ef0026) (w 0xd5c21c80af815e 0x45c02881eb020a 0xd4403e8305008a 0x1160dc822d0c9e)))) (q (q (q (w 0x10ec0228079121d 0x11203cc50d000e 0x7fc12f404588aa 0x5ce03281e7039a) (w 0x102c0f381cf03fd 0x5cc008811700e2 0x7140a34173845a 0x147411f876303c6)) (q (w 0xf2424b81851082 0x20dc48785dd055e 0x257c491897d12ea 0x5cc2bd834f003e) (w 0xd2c0e58079008a 0x1ab40f781b9000e 0x2ba022c50d00a6 0x14414183571476))) (q (q (w 0xc1408b81eb03ce 0x8b4327835100fa 0x10ec06e80798372 0x1e2057c50d000e) (w 0x61454b407988aa 0x190432d83c9052e 0x248c4be8975106e 0x734107834d121e)) (q (w 0x8b408b806503ce 0x1c332816b0372 0x2e4c0b68b2e81bb 0x1f2c26b899d0f3a) (w 0x17744d0810b0f8e 0xf244dd85bf04ee 0x190424a82af0cb6 0x25f44ba890f12be)))))))) (q (q (q (q (q (q (w 0x3742bd892312d2 0x11433280af02d6 0x1e410880070a86 0x11628681ef00a6) (w 0x112029c34f02e5 0x11640981ef0c9a 0x3840c580cb0565 0x79a03cc10308aa)) (q (w 0x61408340af839a 0x10f426d82af00b2 0x23f202cc06f092a 0x2940ba825f0272) (w 0x40410982510096 0x4540f581e7074a 0x192c03e8389022e 0xdec0dc822d0692))) (q (q (w 0x216440981b90692 0x125421e83f90df2 0x248c02c897d00de 0x42025c045000e) (w 0x44a052c14f03a2 0xd4c04f40dd8372 0x3741098257031e 0x29408b80510202)) (q (w 0x1f40f581e7045e 0x27e0dc822d06a2 0x301c1b880d91691 0x17ac28082ed05ce) (w 0x243c0b583c912be 0x17a410881b9013e 0x10f41fc86f910b2 0x1644be806f092a)))) (q (q (q (w 0x1abc4ba892312d2 0x1434003842505de 0x11602288130096 0x7bc32c802714cd) (w 0xd2c003864905a2 0x1bc00c404b84a6 0x8ac40889210c92 0x661a580070096)) (q (w 0x112025c06f02dd 0x1f41f7409f8032 0x2484052cb010372 0x3662cc80071006) (w 0x205a052c5990149 0x19140f780a500b2 0x11406c80450c92 0x20442658b00814b))) (q (q (w 0x1142868599014a 0x11204fc09f0cca 0x27e003809f024a 0x65453684d10021) (w 0x81c13240a581c2 0x6e40a4825e81b3 0x2452083c5991602 0x1c01885770c92)) (q (w 0x41c47f855d0217 0x1c401834b000e 0x1aac31e88fe820f 0x143400386830216) (w 0x1914022410b8c0a 0x1c401810b124e 0x11404f81070cca 0x36600380d8820f))))) (q (q (q (q (w 0x12e022804b020d 0x18f2085c05902dd 0x7540f541138996 0x101a09cc23f0492) (w 0x27c302850d0226 0x12c08580450cca 0x492025c045020e 0x1160258045000e)) (q (w 0x85a025c06f03dd 0x1c401809f88d2 0x1c49089171246 0x224408b4107808a) (w 0x42e0dc822d06a2 0x45c0ff8065015d 0x2be0dc822d01b2 0xd2c00c801312e9))) (q (q (w 0x661db80728027 0x641bd83e909fd 0x8b408b806500a2 0x6e42b38045000e) (w 0x6a41bd40198692 0x6440388130d4a 0x11400381b90692 0x366202825e8033)) (q (w 0x6e4003825306f6 0x4c33289750227 0x35c08e40138032 0x6840ad80fd0022) (w 0x24f432389448033 0x7ba092c013008a 0x311a0a3c06f0ade 0x9fc204843b0032)))) (q (q (q (w 0x2e7442c87bb0322 0x1734251811b052e 0x7a42c2883705ca 0x190400381b90132) (w 0x27c325897d07f2 0x41c0a3856f03de 0x49404f801312be 0x202c32388128133)) (q (w 0x14a04cc0130132 0x191c4ba40538372 0x4e009809912ba 0x1ca04cc045076d) (w 0x42039c099008a 0xc2421c810509d6 0x1a1c26986310ada 0xcf204cc5dd1852))) (q (q (w 0x26a404c409f8216 0x9f4044409994ae 0x1e5c5c487ed00fe 0x8b4487857b0132) (w 0x6e42288649015e 0x27c4af80130bba 0xabc02986491026 0x1cc1a586491026)) (q (w 0x27e04f807280a7 0x20dc052c0a50fd9 0x1ed43cb81091712 0xabc2ee82a30132) (w 0x8b4491895f121e 0x6e400384510c92 0x4c04f88130cb6 0x193c02980730c92)))))) (q (q (q (q (q (w 0x2661b6897a80a7 0x27e14681270161 0x123c1fd81290e61 0x18ea057c66109ce) (w 0x1a841ce4107877a 0x119432c856104be 0x1c47f892306a2 0x1f40a5410b8372)) (q (w 0x362092c81310b2 0x19942b983510372 0x4c302810b0096 0xb5206cc05300e6) (w 0x624099828b0082 0x4245c48265106e 0x204c11681f9055e 0x2dc18f81b9008a))) (q (q (w 0x1e5c38885dd0d06 0x1cfc18b835b0dda 0x139415182f90f6a 0xfe4163821105e2) (w 0x25a44af843f0cb6 0x1814198816b1246 0x4c06c82ef04b2 0x1cc0298935000e)) (q (w 0x104129837a8083 0x1c06c83310372 0xbc0fa811c8083 0x14e22880e1032e) (w 0x1c4c4ce80bd0d81 0x78449a40738946 0x2d1a05ec041016f 0x79c008822f1942)))) (q (q (q (w 0x1f403481eb01ba 0x181448789cd06a2 0x8b402289450026 0x78a034c1b91026) (w 0x98a06cc0770496 0x37640981b901c2 0x3440e3899d0165 0x2d2411887090e9a)) (q (w 0xfe407c82ad1362 0x1bc251830f087e 0x42e0c18b0e8167 0x1cac3df809d0001) (w 0x1d143a3899714ae 0x3f2000c30f0e7e 0x4641728563043e 0x1dc00081f90812))) (q (q (w 0x1bc1fc81b90fda 0x257c151843f0bd2 0x1814013833102d6 0x64098191000e) (w 0x1d344ce815d0535 0x9bc1738b3d0ba2 0x42c2f582a704da 0x2cc42c8001079a)) (q (w 0x20dc251829700e6 0xa8c4af830f01ba 0x1a4198843f02d6 0x6e400986050422) (w 0x17a4013806f07f2 0x248c05e8969128a 0x44a000c007008a 0x1c324864502f2))))) (q (q (q (q (w 0x402080130c0a 0x201c00183248003 0x295c4d4803e8007 0x4e31f8c4a800f) (w 0xfe0008953106e 0x40c470802517e5 0x4074839b0896 0xd2022c8130083)) (q (w 0x3f404681b705f6 0x47c08a818b031e 0x1f421580bf0032 0x98a01ac0e908c2) (w 0x1ce0778069836e 0x502046c05b0239 0x3fc1ba801102b2 0x12b4074808d020a))) (q (q (w 0x3fc023408d8896 0x23402083a1020a 0x1124409839b01d2 0x19a020c9351246) (w 0x115408180cb01c2 0x39411e8a20808f 0x10ac03e811f01ae 0xfca033c00108aa)) (q (w 0x193c08b408d8de6 0x41407f827d036e 0x216204ec0670856 0x6140c08837008e) (w 0x410c404782ee 0x1d943198abc8167 0x2f622187b10a2e 0x1fb408180cb00d5)))) (q (q (w 0xd2a035c18710b2 0x9240e5828b05ae 0x138c3f681b70816 0x25d442c819504fa) (w 0x27403c810d023e 0x243c520804700fa 0x11e40980e1055e 0x1e624a84f70695)) (q (w 0x1ae070818100d5 0x1e64a280791025 0x37608c80710605 0x216408180cb0316) (w 0x1ac03c80bd09c6 0x10420180e1008e 0x204c4a282af12a6 0x478002))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,15033417824),(2,1026939476592099476),(3,4605276765218004650449806731500222392551456812),(4,14631420108),(5,1139536065151549513),(6,4169428084752130842655),(7,76473450434700800018809047),(8,9798992004),(9,14020097521898190766109),(10,3800484190580992712726),(11,2765619112912745900927790506427845119919177873),(12,972888031169339545),(13,70126220906301878401376392),(15,15637618825),(16,7708187196958725059795520710180941),(17,123709488275657),(18,8412688185642255040660),(19,16979255381),(20,2535603288354815978322932972199996),(22,114852565022341691370676284),(23,1013428673951506568),(24,14227914836),(25,15033172055),(26,1085484621674832025),(28,136903493484697),(29,948327659004351385512732008535),(30,4685981957011966451797),(31,14020642474497277927516),(32,136354474934356),(33,107598678058756990325628973),(34,136353871995039),(35,9150593985084505710678),(37,14362312789),(39,132506252427473),(40,1044961570743156872),(41,1117016417075699865),(44,69825498636373),(45,121506840682644),(46,309519165702405850142901272593),(47,38387896287281850947977286),(48,626472622171562600512727212192),(49,31133566534276588088115231),(50,10268778631),(51,8892299034009611214998),(52,1212549),(54,139103053717710),(55,8322211925),(56,10268778629),(57,1745029),(58,12685000861),(59,10268844169),(61,13490069641),(62,13490135177),(63,1013428673683005573),(64,127555161342088),(65,9445854480808057307289),(67,76473450466225446849208509),(68,1013428673683046545),(69,6457081089159628685448),(70,1000363150420646019108818157572),(71,4219246330294658315468693994274948),(73,279806488733480985624857493553),(74,72846488539933675336630447),(76,16912449632),(77,13577312605488242499601),(78,9150670546281862602905),(79,1878070867561537565),(81,314473646385435442613838282814),(82,9150557924401381261328),(83,9445872508401713111253),(84,1139547059999383758),(85,1139547060267884758),(86,38388006981253792948477981),(87,15385156564659925671965),(88,1878070867628875802),(89,140754468864188),(90,21103786612797840941451959653362057278),(91,16644030550),(93,9372081013107238641757),(94,2576116112871617318575345280466976),(95,8892303538159263228057),(96,38388006967745192753856543),(97,10404368998033204142103),(98,972865490711109768),(99,68914417101837637952241694),(100,12986944728738331959313),(105,126112335646474244),(106,8191345248066774179987),(107,10268876947),(108,788221205262049425),(109,123155772538913),(110,720660063086346386),(111,123709689569425),(112,10537345173),(113,123709353599129),(114,10268876933),(115,42208019497997252475074684384140836896),(116,14295441557),(117,14295728281),(118,14295474325),(120,38388006967746293205024828),(121,614083246553952676425574899784),(126,87421443301508),(131,111225861386504544098787376),(132,1711436586065502237),(133,11806425148020893130769),(135,309521886228262385869476298788),(138,132506721820808),(141,572004987136368669),(146,1117024664084357150),(149,257522056942897136030431387656),(150,111225344864159682825822285),(151,7464808182514804135206361469042733),(152,37783101282034714652778525),(154,26125523834744543262775689672621798926481331822614),(155,75264524565492690550710344),(156,8560194563896488370225),(157,287236244847663533455499829268),(158,139103322218702),(159,1135023664799686749),(161,33854018585804027250196524),(162,123708548292761),(165,8855450575808333291656),(166,1044961568394117254),(168,309511609325593316669022961676),(169,1139543211977056444),(170,846825948168123455144152727574),(171,140754200109209),(175,1117016417613045964),(179,16712081641),(180,75264044977217307382284420),(184,139649050722388),(185,139103791513753),(188,1144053407936053374),(190,126035128889805807987368009),(191,11806488226453222842385),(198,77380144848943670346776751),(201,140754200436952),(204,21104030014093996422269803700605632556),(206,1139528367697166352),(209,12986944727638820331537),(210,77380661380308926490812592),(211,3992298951315569400473799488171064050552545296),(213,8458299659200478544801664596746300),(214,15237573618615762698299),(216,132506654728328),(217,314470925711955414151191838752),(218,4685981958111746572326),(219,1351813),(221,963880281621405785),(222,309520072839514951176740634656),(224,314467903397406377028096606240),(225,2924897),(230,11745419399),(231,15503581351),(233,314474552969101674194794111049),(236,716156463324733575),(237,7859218286896838025352),(238,77380587593332631518183569),(239,15637815461),(240,16644759678),(241,96768164659336),(242,127555161342116),(243,127554490237064),(245,127555161325704),(246,8855410020321540079761),(247,1753174),(248,7969714099904673005700),(249,9150629979789415735312),(251,139647976980564),(253,309520072249192119220941848608),(254,121510330744989),(255,16980091054),(256,14295613597),(258,9408979020803646677140),(260,8744747601617900642452),(261,517497323985521333182413652016),(262,20771540443746541889260902150129844241),(264,67),(266,1417364),(269,13577312604388730675217),(273,38552277396537348002961845125104337028),(274,1720444884831576111),(275,13503521126143398363185),(281,38388006967745193223880735),(282,12617719955),(283,1022576860013924958494261960766),(284,574473094970082798192624205956),(285,130568600618777928190623764),(286,968384434159108228),(288,15089914065744040394769),(293,11879702673),(294,16174686383),(295,72845455265533977341075592),(298,16174686353),(300,138552828133500),(301,1044945626281066649),(302,12684927125),(304,12684992669),(305,1343636),(307,1531277205459083284),(308,123709756711065),(313,17114792038),(314,250093207781356225952315768849),(316,16712016073),(317,38388006967745192753618973),(318,1117010915356762244),(319,3449173),(320,38388006981259840396443708),(322,15089819494548569759750),(324,314466089824209518744547098646),(328,106390084249003342296588320),(329,1153058409375506585),(330,1711436586065633325),(334,64077754421530158531510345),(335,16980091053),(336,120960776315033),(338,9187505486533808562308),(341,876646),(346,86871888371745),(347,8892371098751414640793),(348,314474553079768621790251360329),(349,1013428127551135879),(350,70125556787483128968192145),(351,279807395833728110513388732462),(352,12544240881519320178708),(353,38386973837479377283309590),(356,2765583719557137348437813014000414292032331798),(358,37782510954694210686074909),(361,9335065929974743072916),(363,38388006882155357545037856),(364,314470019017617729175188652064),(365,138555177050236),(366,13208377720165559361615),(367,108202919607636519910301769),(368,117111478493317),(369,136355079856230),(377,1116980129031184521),(379,70126184012810432112001160),(382,119860794826897),(384,1013427027905683609),(385,84122438541444),(386,1080982121559097497),(387,1026937276964839556),(389,3579060206902842753046),(390,9298280541413258633369),(392,15200626082875171274800),(396,5192920853160968408155732638793927),(397,76473745582601580787736660),(398,14295408774),(399,572004987136712735),(403,31435871780660690543067143),(404,1022576859644949537476464681022),(405,963883583378350214),(406,9445872500154771898583),(407,1035945575865442438),(409,963886881912619080),(410,136905372737751),(411,716156463458975889),(412,1135037413527888044),(413,277332120254960645426268094510),(415,15975389308679251820561),(416,7969957318475283374213),(421,2064508),(428,16175145191),(429,15053020595190753755202),(431,106389641527147772424486943),(434,15638257865),(435,1135030266232430748),(437,8892303535410215698585),(442,1540244),(443,257522661737848336671320621092),(446,1139528367697264668),(448,136905372737689),(453,3166850113202627131669033295454389267786342420),(454,1139534415749677217),(455,487305287043602413890328299680920874065986),(459,309517654471344368206515503124),(460,13577375657532561621039),(463,125358553669749),(464,67707815603513589610234004),(466,1148554259388268703),(468,1135037413527748797),(470,1032473428561973812063675949092),(471,1117015866312695895),(472,287231408812343685460319772692),(473,315820256148460409418912161102249963167880),(474,5866753748655930482824),(481,8377170021390408568896684271919166),(483,139104932995288),(489,127552476028967),(499,131956026753228),(506,1711436585126035516),(511,12617678981),(512,37783101291044111924101137),(517,12617719941),(518,29319808829440770737152022),(519,118757994471557),(529,38388006967746293205008432),(533,16175145161),(534,1148557009375371469),(538,1026939476592099475),(546,139104261480615),(553,123709823819929),(566,9335137996365679403184),(568,13577312605488040976401),(571,1139534415213011097),(580,14295531673),(584,1144046804959764569),(592,13245311747856249012274),(594,986407079945412756),(606,14020088513050675388461),(607,972895727750684819),(610,37783433390982036238041117),(611,9371662145907978174590),(624,9150296699125889671241),(635,16979828889),(641,12617752723),(643,16980287645),(650,84121028821053),(655,1013396238090027144),(656,812122821726039217393512292420),(662,14295728275),(664,120960776315037),(668,633901471333153050184327495877),(669,9372062992113806794837),(674,38388006981253792948478012),(683,139104932864213),(684,4612122919274195607581),(696,14020097521898996146268),(697,15101132872),(699,4685981958111478079561),(707,16644759654),(721,103367843513966311968006217),(751,12618126937555850543126),(759,34156213156237184156237841),(760,13577312604388730871825),(763,222108462866476),(767,314470925933343354736590716945),(808,1117024664284897353),(820,1711436585663037499),(823,2535603290470878943056945564057636),(824,1121520016568819836),(838,574473094970082794889727213639),(840,7969952790684185141341),(861,1823994134176776196),(862,1842008532686258180),(870,9998612718994336612418),(871,556749474090244277097970156648469169831942),(877,3350811),(878,126035128817741066922393660),(880,3547421),(885,3547423),(887,3219749),(890,3350821),(892,3579082729849721864223),(909,3547457),(919,14942340130748496445506),(942,1013398437112299536),(949,3514721),(955,1032474637598514425730978979908),(956,3449189),(962,3449191),(970,314470926191642825358326612016),(974,3481969),(975,972865490711134341),(985,4422080338314117699579800034803847),(1022,72846340934460285912645768),(1038,2231322579063310946033274303594518),(1054,38387564200851427920691238),(1073,1139534415078301844),(1076,13577366650332836864017),(1090,9371972920119111884869),(1092,13208440776058035019846),(1110,102762421323925919114084425),(1128,8302007697010741919892),(1129,2048751176628746425861783922286597),(1131,210015244501051),(1133,2109610786955935926285395390889992),(1137,1720444883154198590),(1203,633901471333153050184327233708),(1225,3416421),(1230,3416445),(1236,3383679),(1237,3137917),(1250,119307279958088),(1251,14563311688),(1253,119307280056392),(1254,14563409992),(1264,3137889),(1265,2150128559605231334346751075393563),(1269,2941271),(1270,68916815471344631649206420),(1271,3416405),(1275,240188780625111996147993804832),(1279,210015244730462),(1284,84122639433756),(1286,5866771764703841648776),(1289,314470321470415540720478142508),(1292,16711139414),(1295,136349710721108),(1300,1080948033208582228),(1312,119307279974472),(1323,3383655),(1331,9482747966750479745108),(1334,972865490711117959),(1341,3449175),(1344,3449161),(1347,1121528263174127700),(1356,136905304703062),(1367,3514711),(1386,309519165702405850142901403680),(1389,7261716721353962852079567725461605),(1395,107598678099293235598630948),(1396,900799097895395409),(1403,716158662482231443),(1407,76473745654672370307825840),(1408,1153058409375408281),(1412,37782510941183411803652118),(1415,11806425148020893155345),(1418,210015244755038),(1419,1720444885033295959),(1449,972864940955279495),(1452,14020097521898996146236),(1465,62870636594538024132477063),(1466,38388006981251043833643039),(1472,117658348609669),(1477,77681785940487368946647176),(1482,13208332683068834390054),(1487,120960776315013),(1491,38388006850629059836379167),(1493,1720444885033402430),(1494,136905372737737),(1495,1135033560404377661),(1522,8560262138234951237713),(1528,1117025213370474697),(1529,8412688192242478907524),(1542,574473094970082794893887996036),(1547,12987449133546267705376),(1552,107599010100150317097787465),(1553,1067478469435760772),(1556,14093884491596093440062),(1564,107598678058758090038738980),(1567,29319845722928921511714845),(1582,210015244730478),(1584,12618469214426132832278),(1601,14093884498193834369086),(1603,38388006967746293205024816),(1614,1035945575865442455),(1615,160531650748437),(1644,1116980129031184516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711946 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xd940e2883d12bd 0x1f44a9817303c6 0x9f41d0406b8002 0x92c035825d036e) (w 0x67c1a580b303fe 0x25d44a981610466 0x27418286830d5a 0xb8a035c0011026)) (q (w 0x8f43ca8c0d0bba 0x35c0728249079e 0x40c0c7811f0fda 0x2514157806b10b2) (w 0x274182897500fa 0x26a035c0011026 0x257c3f687970bba 0x2b6c190818f14ae))) (q (q (w 0x1ac27180f310b2 0xc144ba894512a6 0x44878813013a 0x1ac2be858680d7) (w 0x243c520809d12ea 0x125c40989530806 0x1044a28047106e 0x151c046406b8002)) (q (w 0x264c1d687770d76 0x1d9406880cf00ae 0xf2c0d1827511b6 0x110c0c284970c86) (w 0xee45b9405785d6 0x35c07283b10022 0x1dc0c78119019a 0x15fc2c3407984aa)))) (q (q (q (w 0x1e43f68057011b 0xbac221864312ea 0x276000810312a6 0x33402a83b50fd9) (w 0x160c09d88db00ae 0x2164081809d0792 0x110c17580bd09c6 0x20dc24b818500d6)) (q (w 0xabc1088813008e 0x251402089530c86 0x278446b40418002 0x10449a40478a36) (w 0xc741ff80108083 0x6dc00840578a5a 0xa64042815080d7 0x30840e18290810b))) (q (q (w 0x7bc3248040813b 0x2ce14b80288083 0xa8205ec00112a5 0x118415040cb8876) (w 0xd6c37586ce819b 0x1d5440e82290392 0x15fc03181c10796 0x3344878155061e)) (q (w 0x122c24d80cb0586 0x84426d8425090a 0x20dc0c289690a7e 0x10442c80f9055e) (w 0x15c12a87b280c7 0x48c1ea8087033e 0x2fc03684af022a 0xebc065842b00fa))))) (q (q (q (q (w 0x3e403182890876 0x61407480bd10b2 0x1041578507106e 0x93c0ff805680c7) (w 0x1fb403b818f03b2 0x1d8c28d80c90772 0xd448783af0652 0x20dc0c282af00c6)) (q (w 0x10426d80e90a0e 0xd2c03789231026 0xc6400440638082 0x2fc5f88357010f) (w 0x2fe000842b00fa 0xebc21a80c90149 0x3a425280bf121e 0x127405640a58002))) (q (q (w 0x1dac05280ad906e 0x136c58b87cd0076 0x248c31f86650082 0x199435480591026) (w 0x10405e868300c6 0x6c0cf406392ea 0x1f4065812300da 0x141c21d83af006a)) (q (w 0x3aa036c35901d2 0xcaa068c1b103fe 0x9142bc81430722 0x27dc11081cf0be6) (w 0xa2c0ff804705b2 0x1fb402b890f0796 0x34403b806500fa 0x614157835900da)))) (q (q (q (w 0x1094283883712be 0x204c020806309b6 0x104037834b1246 0x6c4100405792ea) (w 0x271406487ec80db 0x1b405280770876 0x1f343b580ad0806 0x10426d895f162a)) (q (w 0x1b634186650d52 0x10403680590061 0x15c31f881312ea 0x96a02bc063017a) (w 0x19d415040638856 0x1b613c8b0106ea 0xf1c4088a29121a 0x792052c43b0882))) (q (q (w 0x2bfc0b4844504ba 0x1f4433e825503ba 0x146c06484850772 0x36c19487630a2e) (w 0xabc4e380731016 0x59c34f83c70526 0x141c020864709b6 0x1f448640ad8002)) (q (w 0x1d8c07a8329023e 0xa8424285170512 0x20d454382af030a 0x2b44ae88111452) (w 0x136c1a58507014a 0x109402b804b0c8e 0x111433e40a58082 0x12141dc8aff0102)))))) (q (q (q (q (q (w 0x145c28d825500ee 0xdf40648185033a 0x200c19484f70ec6 0xabc0b3843b138e) (w 0xc44908a67078e 0x12c26d80a504b2 0x296020842500ae 0x7f419c83d50129)) (q (w 0x14c410a8bf3049a 0x403980ed0402 0x127434887f2812b 0xdac1b38c9c815b) (w 0x407482a1004a 0x202400987f28193 0xad460b40138002 0x4c15280350192))) (q (q (w 0x1f1c3e6899d0ed6 0x10426d8425162a 0x25405680730c8e 0x4e00081670cca) (w 0x118c404803b1015 0x10426d8b150026 0x20a009c0010c8e 0x2044543830d0d56)) (q (w 0x199402b86830026 0xcba009c403014a 0x18c6068239039a 0x98c11f8075036e) (w 0x143c50482d706ea 0x1f42a2849d027e 0x200c47f82af0a2a 0x109421d843d0882)))) (q (q (q (w 0xe7c332864709b6 0x303201ac00102ce 0x940db80f518c2 0x403e80e104c6) (w 0xee02c8802804b 0x92031c059104d 0x1b6c061402588d6 0xd6c14780b101f2)) (q (w 0xa542f38a130866 0x15fc0e9830f0b46 0x23fc0188919123a 0xec031802500b2) (w 0x267453d876b0042 0x13143e387c90f9a 0x84432d84db162a 0x10401a8001073e))) (q (q (w 0x164490402182ce 0x15c02080130042 0x4a43664013814a 0x21640b28163012e) (w 0x4b404d87ed03da 0x1bac3c2879d05ba 0x71c3e787c90f96 0x177441e8c290392)) (q (w 0x84430284db0afa 0x860c28969055e 0x6c15e82f507cd 0x6dc66c819f05fa) (w 0x844af836502e6 0x1f4091811f01ea 0x2f4037890f138e 0x1ab4053881301d2))))) (q (q (q (q (w 0x20dc34180130c0a 0x4020834b0a0e 0x153417480928037 0x18a431882bf0c26) (w 0x26a43ce89ff11c6 0x1d943b187691326 0x6cc28d80470bca 0x11041e4858301ce)) (q (w 0x25a441b81850036 0x1a0c1a580bd0a0e 0x844009860509b6 0x1bc4918041055e) (w 0x1454140401b8082 0x2f431f85b9055e 0x10420184db1026 0x2f200dc01b0026))) (q (q (w 0x248a010c923007a 0x6c0104025887a 0x1b200dc0130082 0x2024482802181d2) (w 0x6bc13140358002 0x3a411b877515ce 0x11e0368906807b 0x10ec32380e9007a)) (q (w 0x18340d78138807b 0x8dc3ba879715ce 0x6ec40582790bba 0x11043238425007a) (w 0x9e403e8356807b 0x7b409a884880af 0x2424574882500c7 0xee4288824700ae)))) (q (q (q (w 0x183409683090852 0x177402f80a305ba 0x110421d860509b6 0x191c07480470732) (w 0x11e28384410876 0x6d403d83d30c19 0x202c3e882790bba 0x1e742f880470376)) (q (w 0x1f243e586eb0f0a 0xf431489ff0f9e 0x84432384db084a 0x18c3f0403d855e) (w 0x1e1416e88890852 0x1f3c3e4809b0dd6 0x8dc61481c70f2e 0x181426d85dd036a))) (q (q (w 0xabc220843b0422 0x844128907030a 0x110421d864701d2 0x8fc10540478a0e) (w 0x1ec184808106ae 0x26c3c287d11112 0x30a40e287970f92 0x9e42ee81b5046e)) (q (w 0x16f402381bb1016 0x109401e85ab0b76 0xabc21d864709b6 0x202c0108906807b) (w 0x15f401e40478c8e 0x10ec2208035008e 0xd2c02080130036 0x118c2bb8034807b))))))) (q (q (q (q (q (q (w 0x432388091296 0x860108038806b 0x9e416c807b17c9 0x8440080db0fa2) (w 0x1f243c288890612 0x177461489c70bde 0x10426d85770afa 0xabc00985070806)) (q (w 0x202c23180208073 0xd2c01a86470072 0xf400d80130082 0x9e404188008043) (w 0xd620189c70cb2 0x15dc40584630105 0x10401a86470662 0x8433286ab0036))) (q (q (w 0x8634180130c0a 0x1e140db868d1111 0x1f40e287c903ce 0xec0da8c29138e) (w 0x9e448c84db055e 0x12c01885770666 0x10421280130036 0x23fa018c0010042)) (q (w 0x55c02c829d00b2 0x8400d80410076 0x181401886650d56 0x102009c6830026) (w 0x1aa009c0130066 0x19c191805101fe 0xfa41b5842b00fa 0x3f200dc4510046)))) (q (q (q (w 0x8608e812300e2 0x25444a983811011 0x42011c0010026 0x102c11a80090576) (w 0x1144351832d02a6 0x4843cf83028013 0x64408184bf0063 0xadc00d403388a2)) (q (w 0x19dc1ec818c8037 0xd60ff86a3027a 0x6dc12e827d023d 0x188c00f844503c6) (w 0x57c29485cf08da 0x93401a8061001e 0x25d4351800903fe 0x2342004c4510c92))) (q (q (w 0x14c409400f81c2 0x204a01ac013003f 0x248a004c0130012 0x42288a1f000a) (w 0xd6c37a8c9e800b 0x30e461080430716 0xe614b863f0a7e 0xe5c3778203193d)) (q (w 0x170c61087910cde 0x139c01c833b044e 0x2c5462e822509de 0x1b844d4877905aa) (w 0x1f043da87bb0e36 0x1425182eb007e 0x5ec15882970ae6 0x25a442c88370036))))) (q (q (q (q (w 0x8c01a80131026 0x241a5865b0422 0x140198812800b 0x7ba002c9350026) (w 0x160098005066a 0x204c00d808d0ae5 0xcd400280130046 0x15fc48040098026)) (q (w 0x24d43238bad125a 0x4c01180050012 0x1454c8974800b 0x11740748020800b) (w 0x33461140098322 0x2ac1698679173e 0x4074845d0d46 0xbc179800e8037))) (q (q (w 0x147c28183028043 0x4201ac40b19b2 0x1c4032852501aa 0xd642f981b112ce) (w 0x6201cc001049a 0x66409890f139a 0x98401484850071 0x8401a828b00ea)) (q (w 0xa625180b28043 0x143416d800b026d 0x214a005c001084a 0x33201cc84b002a) (w 0x1094409834b0156 0x204c13480be8077 0x21c1b5403d88b2 0x1f45c580cc807f)))) (q (q (q (w 0x204c020c45901d2 0xee01d8665007a 0x6201ec06f1245 0x46c42c80198322) (w 0xec0a288371246 0x204c009850d0662 0x10e212801a8077 0xa5c5ba848508a5)) (q (w 0x18fc41b8859008f 0x2407180430696 0x1440980130046 0x9ac2508b948087) (w 0xfe429f801504e2 0x84014883680a3 0x138421f805112be 0x18fc491857307f2))) (q (q (w 0x10c01e86650cb6 0x1401188130076 0x14440140218026 0x18fc22d88011016) (w 0xe0400581930cb6 0x8432386a5175a 0x2e00980050046 0x9a41808041007d)) (q (w 0x422c842b07d2 0xa600589748043 0x18fc41a804710ad 0x8c33880e30012) (w 0x4c014800b000a 0x215a01dc00b1022 0x1f441a814b0236 0xec4908005028a)))))) (q (q (q (q (q (w 0x243201ec0130016 0x191c4ae803d00a2 0x196c01186430052 0x2c01d892100de) (w 0x160058811000a 0x8f4082838d0871 0x114411a840b0022 0x1e7409780068017)) (q (w 0x1c4c38b84ef1326 0x2c3c2ff82210e22 0x7fc2ee857d0a7e 0x2c4af87ed0516) (w 0xcc4182864f0336 0x21644b480050c0a 0x11dc49186430066 0x1e00089530026))) (q (q (w 0x17741e1879708e1 0x2243f68587000a 0x4c228840b04fa 0x14302865112a6) (w 0x103c13e400b8002 0xafa011c4bf0062 0x27c3ce821b020e 0x2c3c3898717015e)) (q (w 0x8c0cd87ed0492 0x2c14581ff0442 0x5ec00385730ca2 0x20dc42c8923055e) (w 0x18141a5847712a6 0x114400f8211000a 0x1e00080130066 0x2d643f6833f0f81)))) (q (q (q (w 0x8c14b817b0336 0xabc4a9883710b2 0x7c2288033000e 0x204c0008013000a) (w 0x26ac084400783de 0x252c48c82af1906 0x432d8005105a 0x321c16780f08017)) (q (w 0x1924003401f800a 0x19a40cc400783de 0x26745d584bd0ae2 0x196c38887131352) (w 0x8e00285b90c7e 0x1400f82cb0845 0x36200fc01f058a 0xa2c0604029835e))) (q (q (w 0x37c03b80b88063 0x8fc3f480910336 0x3e45d3817f02ca 0x214414b84ed02f6) (w 0x38c1348009105a 0x1f3c375871b000e 0x4c2ab82db1906 0xabc4a986471296)) (q (w 0x44048001000a 0x155c22988128067 0xca01dc013096e 0x143401d8099003e) (w 0x304429403d8026 0x202c0718009175e 0x26400380050c8e 0x20da01fc0130a1a))))) (q (q (q (q (w 0x24071885904f6 0xcc00380051026 0x4c286803b0132 0x10401e803e8083) (w 0x200a019c03b0066 0x1bc04c89230636 0x1c21280130a1a 0x73c01487ec8077)) (q (w 0xa2c03a8869021e 0x5f401a895f0f32 0x243c29d843f016a 0x1c0098683028a) (w 0x204c4b4865b0422 0x254c2dc82af1246 0x4019803b000a 0x243c21f82b88053))) (q (q (w 0x20dc08d84a3024a 0x4c4a989230052 0xec00380050c0a 0x31a014c0010066) (w 0x29b44828071063e 0x65c0a2802f001e 0x2464404846901c2 0xd600080070026)) (q (w 0x3f411a80310071 0x15cc03880f50022 0x514017800f14da 0x4c23480e1032e) (w 0x191c01d8007000a 0xbc00f880a805f 0xcc323803b006a 0x2d4c0f8402f8052)))) (q (q (q (w 0x11a43ae807700fe 0x42c42987eb1016 0x20bc5d780230236 0xabc00f82ab1236) (w 0x199400280070026 0xbc00586470076 0x84401d80290c8e 0x1f40ed40058066)) (q (w 0x2e00280b6800f 0x9540d280a90199 0x1f42308123033e 0x20dc26e82c90856) (w 0x141c34a8003056a 0x25f442c801b01f2 0x10944098975143e 0x100c1a580bd0016))) (q (q (w 0x2a41504013800a 0xf5c050808e8037 0xa7c125801b06ba 0x67c5c080eb03fe) (w 0x271c03e81230742 0x1094001800d121e 0x2c42c8403143e 0x287c43180050a0e)) (q (w 0x100c1a580131026 0x6e02281ee8027 0x25f4102842d0749 0xb8466c401f800a) (w 0x287c03e8461023e 0xac66c40238806 0x1dc00b808b03d6 0x8fc12487ed031e)))))))) (q (q (q (q (q (q (w 0x287c00f85070012 0x108200bc0230806 0x148428e82e5090a 0x1c5438c8a810ed6) (w 0xafc18840298792 0x2e54185840d14ae 0xb54136826f054e 0x7fc11080170052)) (q (w 0x169c1e480eb0516 0x15f401183af121e 0x20dc0c2801f12ea 0x287c00485070006) (w 0x100c009801b1026 0xd2c05e82110ace 0x12a009c0050002 0x14009892303c2))) (q (q (w 0x1c02d80cc8027 0x54487400781da 0x3c0a2892301ea 0x822007c81301c6) (w 0x41d4821d0672 0x25f42fa89ec802f 0x336200dc0050002 0x3840c5811900d2)) (q (w 0x53200fc81300fa 0x40466c8029836e 0xc4c166402b9026 0x2bdc06e402f89b2) (w 0x3362018c18b01c2 0xc6409803100e6 0x51400180070049 0x9600288130016)))) (q (q (q (w 0x2041b5804d065d 0x10ac12a83ed06ce 0x67c08f84250196 0x10ec03e80e90246) (w 0x278a019c8130046 0x58c1af8519078a 0x6aa01ac6e50eca 0x90c12380350afa)) (q (w 0x1374019897515aa 0x8442b3850d093a 0x25a40058665017a 0x4c0128837052e) (w 0x47c07a812302ee 0xab403e843b01d2 0xce409802310b2 0x15f40d58713161d))) (q (q (w 0x66c4ba87ed006b 0xab401980030042 0x8c091885902ee 0x10ec33280bd01d2) (w 0x20dc14b881300fa 0xce0028013004a 0xc1c1c2868f0a65 0x10ac3fe83410a72)) (q (w 0x403e869d07d2 0x31402481108073 0x66c1f580890172 0x17456a87ed047e) (w 0xab40bd803912ea 0x1f44be866510b2 0x248c25182971026 0xc00cc019000a))))) (q (q (q (q (w 0x20dc0198923087a 0x4c05e8331004a 0x10ec409800b084a 0x77c2444025800a) (w 0x13c00d861d0c46 0x204c134897d0d3a 0x7cc5ca401b800a 0x1c4c3c182d50216)) (q (w 0x6c4ba85a70356 0x216400b82ad02f6 0x20dc00480eb052e 0x10fc0078923143e) (w 0x9448783af0afe 0x199405e85670876 0x4409800b0026 0x1e0038812801f))) (q (q (w 0x20dc24e8559187d 0x2c00984dd000e 0x204c0118859001e 0x1fb414b8034800f) (w 0x840cd883712ea 0xab40038003028a 0x1184091885902ee 0x199405e80e90046)) (q (w 0x14409807d0026 0x6b412082d4800f 0x8ec39f85f70e36 0x1af40678267010a) (w 0x834469835b0e5e 0xa5c0fd849507f2 0xeca010c63f030a 0x1e412a83ed05ca)))) (q (q (q (w 0x8e215807d031e 0x1d344ce802d0db9 0x3ec18a83270862 0x9624a83f90a7e) (w 0x1f4215802b0045 0xae00f88371026 0x1eec13f828504cd 0x16e40de83f506b6)) (q (w 0x843f6802b12ea 0xbc0c281fb004a 0x216400f8837052e 0x14fc10884950df2) (w 0x109405e80130c7e 0xfe400789690ace 0x7e00580071246 0x272c0a28019106d))) (q (q (w 0xcc4003801f0006 0x2c2128013017a 0xe3a003c0051026 0xc2c04e815513d6) (w 0x60426e800d1612 0x15fc212853f01f2 0xcda006c005121e 0x68c2ef87ed01ea)) (q (w 0x2674557876b0cd6 0x2741c787830f12 0xbc0c2813103f6 0x3ac41b828b093a) (w 0x84400688590062 0x3c009863f0a7e 0x243c18780bd0afe 0x204c074800b000e)))))) (q (q (q (q (q (w 0x69c16f400d800a 0x1d343c18b0f05aa 0x25d40d587130e4e 0xa5c156817b0036) (w 0x20dc075801710b2 0xc071845d0012 0x199429f80e9001a 0x3c409800b0026)) (q (w 0x2f4003890f0afe 0x128c0694003800a 0x27bc16088ad003a 0x9c45ca83770f06) (w 0xfe400a832701ee 0x243c2bf80031246 0x2f429f800f000e 0x25f4139800b0026))) (q (q (w 0x5c42444003800a 0x2832003c0050806 0x221403c400981c2 0xbc01087f10046) (w 0x194005c0091076 0x8d42638011006e 0x258c29f89710816 0x255c321804b0c8e)) (q (w 0x249c1fc86f910ba 0x1c0bc80bb0922 0xc1c089490c92 0x4aa006c001000a) (w 0x1fc448983cb0afe 0x255c02a807700fa 0x2a007c001000a 0x2174321853f12e2)))) (q (q (q (w 0xa2c01283f90df2 0x255c0258491001a 0x19240bc80bb001e 0xe044a48007124e) (w 0x14001864712c6 0x404014400b8002 0x2174007800b01fa 0x5e405d83f90df2)) (q (w 0x12440f78007124e 0xe040b389490c92 0xc32389630422 0xa005c005102e) (w 0x47a006c0051432 0x205c49381f708c6 0x2ec37c400f800a 0x244a4885d087a))) (q (q (w 0xfe401384030a3e 0x191c17b4009800a 0x22140d7846b04f2 0x1de42a6854f05ca) (w 0x128c14b83f50f76 0x12c2dc80091076 0x14fc40b800f0c86 0x191c4b189790afa)) (q (w 0x3421289570006 0x2600080050016 0x1440b8007124d 0x52c5c08222801f) (w 0x9e423581570d56 0x100c01380151226 0x258c00480f5001e 0x205c4ab80030c8e))))) (q (w 0x4005800d084a 0x22142004009800a 0x244c00389270096 0x2403b807d0fe2) (w 0x2c4bc800d084a 0x191c4b18957102e 0x191400080050006 0x6)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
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
  intro h27 h28 h32 h64 h91 h122 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u26 := (R u32 (R u28 (R u27 Z1395 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1399 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1400 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1401 27) 28) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2711946 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3928 u12 12),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2080 57),Z2856⟩,⟨⟨Z190,Z4003,Z190,Z190⟩,Z1470,(R u101 Z2311 101),(R Z3210 u122 122)⟩,⟨⟨Z543,Z4104,Z543,Z543⟩,Z1758,Z2418,Z3524⟩,⟨(R u32 Z787 32),(R u101 Z1934 101),Z2653,Z3784⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3947,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1129,(R (R Z2168 u105 105) u122 122),Z2908⟩,⟨⟨Z336,(R Z4023 u20 20),Z336,Z336⟩,Z1544,Z2347,Z3302⟩,⟨⟨(R Z616 u92 92),Z4120,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1799,Z2465,Z3645⟩,⟨Z830,(R u37 Z1972 37),Z2691,Z3831⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3963 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1190 32),Z2228,(R u57 Z2952 57)⟩,⟨⟨(R u1 Z411 1),(R Z4042 u26 26),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1602 u91 91) u96 96),Z2372,Z3331⟩,⟨⟨Z677,Z4136,Z677,Z677⟩,Z1841,Z2511,Z3708⟩,⟨Z932,Z2022,Z2768,Z3879⟩⟩,⟨⟨⟨Z173,(R Z3982 u20 20),Z173,Z173⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2264,(R u57 Z3117 57)⟩,⟨⟨Z497,Z4087,Z497,Z497⟩,(R u101 (R u65 Z1692 65) 101),Z2391,Z3458⟩,⟨⟨Z724,Z4152,Z724,Z724⟩,(R u101 Z1891 101),(R (R Z2591 u113 113) u122 122),Z3756⟩,⟨Z1031,Z2050,Z2813,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3932 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),Z2138,Z2869⟩,⟨⟨Z284,Z4009,Z284,Z284⟩,(R (R Z1496 u89 89) u125 125),Z2332,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z556,Z4108,Z556,Z556⟩,Z1765,Z2429,Z3578⟩,⟨(R Z799 u12 12),(R u101 Z1938 101),Z2677,Z3791⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3951,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1142 21),Z2179,(R u57 Z2915 57)⟩,⟨⟨(R Z349 u69 69),(R Z4027 u20 20),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1557 32),Z2356,(R Z3313 u96 96)⟩,⟨⟨Z622,Z4124,Z622,Z622⟩,Z1812,Z2470,Z3654⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1986 101),Z2696,Z3837⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3969,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1202 32),Z2252,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u65 Z443 65),(R Z4046 u26 26),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1609 32),Z2376,Z3341⟩,⟨⟨Z684,Z4140,Z684,Z684⟩,Z1851,Z2553,Z3715⟩,⟨(R u27 Z956 27),Z2028,Z2777,Z3883⟩⟩,⟨⟨⟨Z177,Z3991,Z177,Z177⟩,(R u28 (R u27 Z1343 27) 28),Z2268,(R Z3180 u64 64)⟩,⟨⟨Z501,Z4092,Z501,Z501⟩,Z1724,Z2399,Z3465⟩,⟨⟨Z756,(R Z4156 u60 60),Z756,Z756⟩,(R u101 Z1896 101),Z2598,Z3761⟩,⟨(R Z1040 u92 92),Z2054,Z2824,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3936 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1105 85),Z2142,(R Z2884 u64 64)⟩,⟨⟨Z300,Z4013,Z300,Z300⟩,Z1510,Z2339,(R Z3261 u125 125)⟩,⟨⟨(R Z564 u91 91),Z4112,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1774,Z2453,Z3614⟩,⟨Z810,Z1958,Z2683,Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1157 85),(R Z2194 u59 59),(R u57 Z2923 57)⟩,⟨⟨Z400,(R Z4032 u20 20),Z400,Z400⟩,(R u32 Z1563 32),Z2362,Z3317⟩,⟨⟨Z645,Z4128,Z645,Z645⟩,Z1818,Z2481,Z3663⟩,⟨(R (R Z904 u20 20) u26 26),(R u101 Z1996 101),(R u37 (R u21 Z2720 21) 37),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3973,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1220,Z2256,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨Z477,Z4079,Z477,Z477⟩,(R u32 (R u28 Z1618 28) 32),Z2381,Z3399⟩,⟨⟨Z697,Z4144,Z697,Z697⟩,Z1866,Z2565,Z3721⟩,⟨Z972,Z2034,Z2794,(R Z3895 u12 12)⟩⟩,⟨⟨⟨Z181,Z3995,Z181,Z181⟩,(R u28 (R u27 Z1349 27) 28),Z2276,(R Z3184 u64 64)⟩,⟨⟨Z507,Z4096,Z507,Z507⟩,Z1729,Z2406,Z3491⟩,⟨⟨Z774,Z4160,Z774,Z774⟩,(R u37 Z1906 37),(R Z2618 u59 59),Z3769⟩,⟨(R u85 Z1060 85),Z2058,Z2838,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3940,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1109 85),Z2161,Z2903⟩,⟨⟨Z331,(R (R Z4017 u20 20) u26 26),Z331,Z331⟩,Z1520,Z2343,Z3295⟩,⟨⟨(R Z612 u92 92),Z4116,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1788,(R Z2459 u64 64),Z3618⟩,⟨Z818,(R u37 Z1962 37),Z2687,Z3827⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3959,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),(R Z2218 u105 105),(R u57 Z2927 57)⟩,⟨⟨Z404,(R Z4038 u26 26),Z404,Z404⟩,(R u27 Z1572 27),Z2368,Z3322⟩,⟨⟨Z660,Z4132,Z660,Z660⟩,Z1824,Z2485,Z3670⟩,⟨Z924,Z2011,Z2764,Z3875⟩⟩,⟨⟨⟨Z154,(R Z3978 u60 60),Z154,Z154⟩,(R u57 (R u27 Z1248 27) 57),Z2260,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z489,Z4083,Z489,Z489⟩,(R u37 (R u1 Z1666 1) 37),Z2387,Z3447⟩,⟨⟨Z713,Z4148,Z713,Z713⟩,Z1870,Z2580,Z3737⟩,⟨Z1018,Z2045,Z2804,(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z185,Z3999,Z185,Z185⟩,(R (R u27 Z1367 27) u59 59),(R u37 Z2290 37),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u27 Z531 27),Z4100,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1752,Z2413,Z3506⟩,⟨⟨Z779,Z4164,Z779,Z779⟩,(R u37 Z1913 37),(R Z2643 u113 113),Z3778⟩,⟨(R u85 Z1066 85),(R u57 Z2067 57),Z2842,(R (R Z3922 u12 12) u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3929 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1077 21),Z2117,Z2858⟩,⟨⟨Z258,Z4004,Z258,Z258⟩,(R u85 Z1475 85),(R (R Z2325 u105 105) u125 125),Z3211⟩,⟨⟨Z545,Z4105,Z545,Z545⟩,Z1760,Z2421,Z3525⟩,⟨(R u32 Z791 32),(R u101 Z1935 101),Z2659,Z3786⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3948,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1130 21),(R Z2169 u122 122),Z2909⟩,⟨⟨Z343,(R Z4024 u20 20),Z343,Z343⟩,Z1545,Z2348,Z3304⟩,⟨⟨(R Z617 u92 92),(R Z4121 u60 60),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1800,Z2466,Z3651⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1974 37),Z2692,Z3832⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3964 u26 26),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1191 32),Z2234,(R u57 Z2954 57)⟩,⟨⟨(R u1 Z417 1),(R Z4043 u26 26),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1604 u91 91) u96 96),Z2373,Z3333⟩,⟨⟨Z678,Z4137,Z678,Z678⟩,Z1842,Z2541,Z3710⟩,⟨Z934,Z2023,Z2770,Z3880⟩⟩,⟨⟨⟨Z174,(R Z3983 u26 26),Z174,Z174⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2265,(R u57 Z3118 57)⟩,⟨⟨Z498,Z4088,Z498,Z498⟩,(R u101 (R u65 Z1698 65) 101),Z2392,Z3460⟩,⟨⟨Z747,Z4153,Z747,Z747⟩,(R u101 Z1892 101),(R (R Z2592 u113 113) u122 122),Z3758⟩,⟨(R Z1036 u92 92),Z2051,Z2814,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3933 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1086 21),Z2139,(R Z2880 u64 64)⟩,⟨⟨Z288,Z4010,Z288,Z288⟩,Z1500,Z2333,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z559 u91 91),Z4109,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1770,Z2434,Z3579⟩,⟨Z804,(R u101 Z1939 101),Z2678,Z3792⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3952,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),Z2181,(R u57 Z2916 57)⟩,⟨⟨Z377,(R Z4029 u20 20),Z377,Z377⟩,(R u32 (R u27 Z1558 27) 32),Z2358,(R Z3314 u96 96)⟩,⟨⟨(R Z639 u5 5),Z4125,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1813,Z2471,Z3656⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1987 101),(R u37 (R u21 Z2710 21) 37),Z3840⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3970,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1214,Z2253,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R (R Z4047 u26 26) u60 60),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u32 (R u28 Z1611 28) 32),Z2377,Z3352⟩,⟨⟨Z690,Z4141,Z690,Z690⟩,Z1856,Z2560,Z3716⟩,⟨(R Z959 u20 20),Z2029,Z2790,Z3884⟩⟩,⟨⟨⟨Z178,Z3992,Z178,Z178⟩,(R u28 (R u27 Z1344 27) 28),Z2269,(R Z3181 u64 64)⟩,⟨⟨Z502,Z4093,Z502,Z502⟩,Z1726,Z2400,Z3467⟩,⟨⟨Z771,(R Z4157 u60 60),Z771,Z771⟩,(R u101 Z1898 101),Z2600,Z3762⟩,⟨(R Z1041 u92 92),Z2055,Z2829,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3937 u12 12) u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1106 85),Z2143,(R Z2885 u64 64)⟩,⟨⟨Z305,Z4014,Z305,Z305⟩,(R u32 Z1514 32),Z2340,Z3291⟩,⟨⟨Z600,Z4113,Z600,Z600⟩,Z1782,(R Z2456 u64 64),Z3615⟩,⟨Z812,(R u37 Z1959 37),Z2684,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3956,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1158 85),(R Z2195 u59 59),(R u57 Z2924 57)⟩,⟨⟨Z401,(R Z4033 u20 20),Z401,Z401⟩,(R u27 Z1566 27),Z2365,Z3318⟩,⟨⟨Z648,Z4129,Z648,Z648⟩,Z1820,Z2482,Z3665⟩,⟨Z920,(R u101 Z1997 101),(R u101 (R u85 Z2736 85) 101),Z3868⟩⟩,⟨⟨⟨Z139,Z3974,Z139,Z139⟩,Z1221,Z2257,(R u123 Z3083 123)⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4080,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,(R u32 (R u28 Z1623 28) 32),Z2382,Z3412⟩,⟨⟨Z698,(R Z4145 u60 60),Z698,Z698⟩,Z1867,Z2566,Z3722⟩,⟨(R Z984 u91 91),Z2042,Z2796,Z3896⟩⟩,⟨⟨⟨Z182,Z3996,Z182,Z182⟩,(R u27 Z1352 27),(R u37 Z2278 37),Z3199⟩,⟨⟨Z510,(R Z4097 u60 60),Z510,Z510⟩,Z1732,Z2409,Z3495⟩,⟨⟨Z775,Z4161,Z775,Z775⟩,(R u37 Z1907 37),(R Z2619 u59 59),Z3774⟩,⟨(R u85 Z1061 85),Z2059,Z2839,(R Z3918 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3942,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1110 85),(R (R Z2164 u105 105) u122 122),Z2905⟩,⟨⟨Z333,(R Z4020 u20 20),Z333,Z333⟩,Z1532,Z2344,Z3296⟩,⟨⟨Z613,Z4117,Z613,Z613⟩,Z1796,(R Z2460 u64 64),Z3619⟩,⟨Z821,(R u37 Z1969 37),Z2688,Z3828⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3960,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1169 85),Z2223,(R u57 Z2928 57)⟩,⟨⟨Z405,(R Z4039 u26 26),Z405,Z405⟩,Z1595,Z2369,Z3325⟩,⟨⟨(R Z665 u69 69),Z4133,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1830,Z2486,Z3680⟩,⟨Z925,Z2016,Z2765,Z3876⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3979,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u57 (R u27 Z1251 27) 57),Z2261,(R u57 Z3106 57)⟩,⟨⟨Z491,Z4084,Z491,Z491⟩,(R u37 (R u1 Z1672 1) 37),Z2388,Z3449⟩,⟨⟨Z715,Z4149,Z715,Z715⟩,(R u37 (R Z1888 u5 5) 37),Z2583,Z3739⟩,⟨Z1022,Z2046,Z2806,(R Z3901 u26 26)⟩⟩,⟨⟨⟨Z186,Z4000,Z186,Z186⟩,Z1447,(R u37 Z2296 37),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u27 Z532 27),Z4101,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1753,Z2415,Z3517⟩,⟨⟨(R u32 Z780 32),(R Z4165 u60 60),(R u32 Z780 32),(R u32 Z780 32)⟩,(R u37 Z1915 37),Z2647,Z3780⟩,⟨(R u85 Z1068 85),(R u57 Z2070 57),Z2852,(R (R Z3923 u12 12) u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3930 u12 12),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1080 21),Z2128,Z2859⟩,⟨⟨Z261,Z4007,Z261,Z261⟩,(R u85 Z1481 85),Z2329,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z547,Z4106,Z547,Z547⟩,Z1761,Z2424,Z3572⟩,⟨(R u32 Z793 32),(R u101 Z1936 101),Z2674,Z3787⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3949,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1131 21),Z2170,Z2910⟩,⟨⟨Z344,(R Z4025 u20 20),Z344,Z344⟩,(R Z1550 u96 96),Z2349,Z3307⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,Z1801,Z2467,Z3652⟩,⟨(R u21 (R u1 Z842 1) 21),Z1983,Z2693,Z3833⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3967,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1196 32),Z2250,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u65 Z434 65),(R Z4044 u26 26),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 (R u28 Z1607 28) 32),Z2374,Z3335⟩,⟨⟨Z681,(R Z4138 u60 60),Z681,Z681⟩,Z1843,Z2547,Z3712⟩,⟨Z936,Z2025,Z2771,Z3881⟩⟩,⟨⟨⟨Z175,(R Z3984 u26 26),Z175,Z175⟩,(R (R Z1339 u89 89) u122 122),Z2266,Z3158⟩,⟨⟨Z499,Z4089,Z499,Z499⟩,Z1712,Z2394,Z3462⟩,⟨⟨Z749,Z4154,Z749,Z749⟩,(R u101 Z1894 101),(R Z2593 u122 122),Z3759⟩,⟨(R Z1037 u92 92),Z2052,Z2815,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3934 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1103 85),Z2140,(R Z2881 u64 64)⟩,⟨⟨(R Z297 u69 69),(R Z4011 u60 60),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u32 Z1503 32),Z2335,(R Z3237 u59 59)⟩,⟨⟨(R Z561 u91 91),Z4110,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1771,Z2435,Z3591⟩,⟨Z807,(R u101 Z1940 101),Z2680,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3953,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1145 21),(R Z2191 u59 59),(R u57 Z2917 57)⟩,⟨⟨Z378,(R Z4030 u20 20),Z378,Z378⟩,(R u32 (R u27 Z1559 27) 32),Z2359,(R Z3315 u96 96)⟩,⟨⟨(R Z640 u5 5),Z4126,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1814,Z2475,Z3658⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1988 101),(R u37 (R u21 Z2716 21) 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3971,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,Z2254,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z459,(R Z4048 u26 26),Z459,Z459⟩,(R u32 (R u28 Z1612 28) 32),Z2378,Z3384⟩,⟨⟨Z691,Z4142,Z691,Z691⟩,Z1861,Z2562,Z3718⟩,⟨Z968,Z2030,Z2791,Z3885⟩⟩,⟨⟨⟨Z179,Z3993,Z179,Z179⟩,(R u28 (R u27 Z1346 27) 28),Z2270,(R Z3182 u64 64)⟩,⟨⟨Z504,Z4094,Z504,Z504⟩,Z1727,Z2401,Z3475⟩,⟨⟨Z772,Z4158,Z772,Z772⟩,(R u101 Z1901 101),(R Z2615 u59 59),Z3763⟩,⟨(R u21 Z1044 21),Z2056,Z2830,(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3938 u12 12),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1107 85),Z2154,Z2897⟩,⟨⟨Z309,Z4015,Z309,Z309⟩,(R u32 Z1515 32),Z2341,Z3292⟩,⟨⟨Z604,Z4114,Z604,Z604⟩,Z1785,Z2457,Z3616⟩,⟨Z814,(R u37 Z1960 37),Z2685,Z3825⟩⟩,⟨⟨⟨Z87,Z3957,Z87,Z87⟩,(R u85 Z1159 85),(R Z2196 u59 59),(R u57 Z2925 57)⟩,⟨⟨Z402,(R Z4036 u26 26),Z402,Z402⟩,Z1569,Z2366,Z3319⟩,⟨⟨Z654,(R Z4130 u60 60),Z654,Z654⟩,Z1821,Z2483,Z3666⟩,⟨Z922,(R u101 Z2000 101),(R u101 (R u85 Z2742 85) 101),Z3873⟩⟩,⟨⟨⟨Z141,Z3976,Z141,Z141⟩,Z1227,Z2258,(R u123 Z3084 123)⟩,⟨⟨Z486,Z4081,Z486,Z486⟩,(R (R u32 Z1630 32) u64 64),Z2383,Z3415⟩,⟨⟨Z700,Z4146,Z700,Z700⟩,Z1868,Z2567,Z3724⟩,⟨(R Z988 u91 91),Z2043,Z2802,Z3897⟩⟩,⟨⟨⟨Z183,Z3997,Z183,Z183⟩,(R u27 Z1353 27),(R u37 Z2284 37),Z3200⟩,⟨⟨Z512,(R Z4098 u60 60),Z512,Z512⟩,Z1749,Z2411,Z3496⟩,⟨⟨Z776,(R Z4162 u60 60),Z776,Z776⟩,(R u37 Z1908 37),(R Z2620 u59 59),Z3775⟩,⟨(R u85 Z1062 85),Z2060,Z2840,(R Z3920 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3943 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1111 85),(R (R Z2166 u105 105) u122 122),Z2906⟩,⟨⟨Z334,(R Z4021 u20 20),Z334,Z334⟩,Z1533,Z2345,Z3298⟩,⟨⟨(R Z614 u92 92),Z4118,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1797,(R Z2461 u64 64),Z3620⟩,⟨(R Z824 u96 96),(R u37 Z1970 37),Z2689,Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3961,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1171 85),Z2224,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z406,(R Z4040 u26 26),Z406,Z406⟩,Z1599,Z2370,Z3327⟩,⟨⟨(R Z669 u69 69),Z4134,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1839,Z2487,Z3689⟩,⟨Z928,Z2017,Z2766,Z3877⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3980,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1331,Z2262,(R u57 Z3111 57)⟩,⟨⟨Z495,Z4085,Z495,Z495⟩,(R u37 (R u1 Z1677 1) 37),Z2389,Z3452⟩,⟨⟨Z719,Z4150,Z719,Z719⟩,(R u101 Z1889 101),(R (R Z2588 u113 113) u122 122),Z3746⟩,⟨Z1027,Z2048,Z2811,Z3904⟩⟩,⟨⟨⟨Z187,Z4001,Z187,Z187⟩,(R u21 Z1449 21),Z2299,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z539,Z4102,Z539,Z539⟩,Z1754,Z2416,Z3519⟩,⟨⟨Z781,(R Z4166 u60 60),Z781,Z781⟩,(R u101 Z1932 101),Z2648,Z3782⟩,⟨(R u85 Z1069 85),(R u57 Z2074 57),Z2854,(R Z3926 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3931 u12 12),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),Z2132,Z2862⟩,⟨⟨Z262,Z4008,Z262,Z262⟩,(R u85 Z1487 85),Z2330,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z551,Z4107,Z551,Z551⟩,Z1763,Z2428,Z3577⟩,⟨(R u32 Z797 32),(R u101 Z1937 101),Z2676,Z3789⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3950,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1133 21),Z2175,Z2911⟩,⟨⟨Z345,(R Z4026 u20 20),Z345,Z345⟩,(R u32 (R u27 Z1554 27) 32),Z2353,(R Z3312 u96 96)⟩,⟨⟨Z621,Z4123,Z621,Z621⟩,Z1809,Z2469,Z3653⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1985 101),Z2694,Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3968,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1197 32),Z2251,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u65 Z437 65),(R Z4045 u26 26),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1608 32),Z2375,Z3339⟩,⟨⟨Z683,Z4139,Z683,Z683⟩,Z1844,Z2548,Z3713⟩,⟨(R u27 Z954 27),Z2026,Z2776,Z3882⟩⟩,⟨⟨⟨Z176,Z3990,Z176,Z176⟩,(R (R Z1340 u92 92) u122 122),Z2267,(R Z3179 u64 64)⟩,⟨⟨Z500,Z4090,Z500,Z500⟩,Z1723,Z2398,Z3463⟩,⟨⟨Z751,Z4155,Z751,Z751⟩,(R u101 Z1895 101),Z2594,Z3760⟩,⟨(R Z1039 u92 92),Z2053,Z2823,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3935 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),Z2141,(R Z2883 u64 64)⟩,⟨⟨(R Z298 u69 69),(R Z4012 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1504 32),Z2336,(R u123 Z3254 123)⟩,⟨⟨(R Z563 u91 91),(R Z4111 u60 60),(R Z563 u91 91),(R Z563 u91 91)⟩,Z1773,Z2448,Z3613⟩,⟨Z808,(R u101 Z1941 101),Z2682,Z3816⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3954,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1156 85),(R Z2193 u59 59),(R u57 Z2918 57)⟩,⟨⟨Z399,(R (R Z4031 u20 20) u60 60),Z399,Z399⟩,(R u32 (R u27 Z1560 27) 32),Z2361,(R Z3316 u96 96)⟩,⟨⟨(R Z644 u5 5),Z4127,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1817,Z2477,Z3661⟩,⟨Z883,(R u101 Z1995 101),(R u37 (R u21 Z2719 21) 37),Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3972,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,Z2255,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z466,(R Z4049 u26 26),Z466,Z466⟩,(R u32 (R u28 Z1617 28) 32),Z2379,Z3390⟩,⟨⟨Z694,Z4143,Z694,Z694⟩,Z1865,Z2563,Z3719⟩,⟨Z969,Z2031,Z2793,Z3886⟩⟩,⟨⟨⟨Z180,Z3994,Z180,Z180⟩,(R u28 (R u27 Z1347 27) 28),Z2271,Z3183⟩,⟨⟨Z505,Z4095,Z505,Z505⟩,Z1728,Z2402,Z3489⟩,⟨⟨Z773,Z4159,Z773,Z773⟩,(R u101 (R Z1904 u69 69) 101),(R Z2616 u59 59),Z3764⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2057,Z2837,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3939 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),Z2158,Z2900⟩,⟨⟨(R Z323 u5 5),Z4016,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 Z1516 32),Z2342,Z3293⟩,⟨⟨Z606,Z4115,Z606,Z606⟩,Z1787,(R Z2458 u64 64),Z3617⟩,⟨Z816,(R u37 Z1961 37),Z2686,Z3826⟩⟩,⟨⟨⟨Z88,(R Z3958 u60 60),Z88,Z88⟩,(R u85 Z1166 85),(R u123 Z2215 123),(R u57 Z2926 57)⟩,⟨⟨Z403,(R Z4037 u26 26),Z403,Z403⟩,(R u27 Z1571 27),Z2367,Z3321⟩,⟨⟨Z657,Z4131,Z657,Z657⟩,Z1823,Z2484,Z3668⟩,⟨Z923,Z2009,Z2753,Z3874⟩⟩,⟨⟨⟨Z148,Z3977,Z148,Z148⟩,(R Z1232 u96 96),Z2259,(R u123 Z3086 123)⟩,⟨⟨Z488,Z4082,Z488,Z488⟩,Z1659,Z2385,Z3446⟩,⟨⟨Z701,Z4147,Z701,Z701⟩,Z1869,Z2579,Z3735⟩,⟨Z1016,Z2044,Z2803,Z3899⟩⟩,⟨⟨⟨Z184,Z3998,Z184,Z184⟩,(R u27 Z1355 27),(R u37 Z2287 37),Z3204⟩,⟨⟨(R u27 Z528 27),Z4099,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1750,Z2412,Z3501⟩,⟨⟨Z777,Z4163,Z777,Z777⟩,(R u37 Z1911 37),Z2639,Z3776⟩,⟨(R u85 Z1064 85),Z2061,Z2841,(R Z3921 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3944 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1112 85),(R (R Z2167 u105 105) u122 122),Z2907⟩,⟨⟨Z335,(R Z4022 u20 20),Z335,Z335⟩,Z1543,Z2346,Z3301⟩,⟨⟨(R Z615 u92 92),Z4119,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1798,Z2464,Z3644⟩,⟨(R Z827 u96 96),(R u37 Z1971 37),Z2690,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3962,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,Z2225,(R u57 Z2951 57)⟩,⟨⟨(R u1 Z408 1),(R Z4041 u26 26),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1601 u91 91) u96 96),Z2371,Z3328⟩,⟨⟨Z671,Z4135,Z671,Z671⟩,Z1840,(R u57 Z2490 57),Z3707⟩,⟨Z929,Z2019,Z2767,Z3878⟩⟩,⟨⟨⟨Z172,(R Z3981 u20 20),Z172,Z172⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2263,(R u57 Z3112 57)⟩,⟨⟨Z496,Z4086,Z496,Z496⟩,(R u37 (R u1 Z1678 1) 37),Z2390,Z3454⟩,⟨⟨Z720,(R Z4151 u60 60),Z720,Z720⟩,(R u101 Z1890 101),(R (R Z2589 u113 113) u122 122),Z3752⟩,⟨Z1028,Z2049,Z2812,Z3905⟩⟩,⟨⟨⟨Z188,Z4002,Z188,Z188⟩,(R u21 Z1467 21),(R u101 Z2304 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z542,Z4103,Z542,Z542⟩,Z1755,Z2417,Z3521⟩,⟨⟨(R u32 Z785 32),Z4167,(R u32 Z785 32),(R u32 Z785 32)⟩,(R u101 Z1933 101),Z2650,Z3783⟩,⟨(R u85 Z1073 85),(R u57 Z2076 57),Z2855,(R Z3927 u12 12)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
