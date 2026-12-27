import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2714885 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 132503030833297) (lf 8781695141208057757862) (lf 16644333688)) (node (lf 7674638256168252850312) (lf 103916399665309) (lf 1085498367919587536) (lf 16107159664)) (node (lf 8117288054694580748428) (lf 13490512069) (lf 3522841) (lf 8117288054694580748428)) (node (lf 100617059377319) (lf 1761433) (lf 3408231) (lf 100617059377319))) (node (node (lf 11074084997) (lf 101716973625493) (lf 66527500509225) (lf 116560447045686)) (node (lf 99516339626131) (lf 105015911309471) (lf 16577781943) (lf 99516339626131)) (node (lf 105014031999119) (lf 15906513101) (lf 3375413) (lf 105014031999119)) (node (lf 101716168335525) (lf 16980353243) (lf 3219847) (lf 101716168335525))) (node (node (lf 11208417415) (lf 7010591510958326464662) (lf 909419) (lf 131954818023496)) (node (lf 47830433718279) (lf 11953868503918762827780) (lf 139104999932092) (lf 47830433718279)) (node (lf 10805829777) (lf 16040714383) (lf 3227973) (lf 10805829777)) (node (lf 1053944579064430754) (lf 14967070879) (lf 13087473688) (lf 1053944579064430754))) (node (node (lf 86321394720901) (lf 1531963) (lf 9298240007368015970476) (lf 131955757547606)) (node (lf 1269787) (lf 127008023060679) (lf 3195139) (lf 1269787)) (node (lf 99517413531813) (lf 696339) (lf 3490133) (lf 99517413531813)) (node (lf 12819243183) (lf 1603340847951945764) (lf 13087522846) (lf 12819243183)))) (node (node (node (lf 1597573) (lf 12550840499) (lf 1908841) (lf 109962437656616)) (node (lf 12013756563) (lf 139100905971885) (lf 1085498367650955440) (lf 12013756563)) (node (lf 8117414157133615890572) (lf 1486246157188972620) (lf 3408159) (lf 8117414157133615890572)) (node (lf 127005875314855) (lf 2040009) (lf 3178861) (lf 127005875314855))) (node (node (lf 13221666949) (lf 828761849185206420) (lf 136905372803303) (lf 138550679928886)) (node (lf 99516339626117) (lf 499761) (lf 136905708339384) (lf 99516339626117)) (node (lf 8191210140627843104910) (lf 8707854109071898083468) (lf 3522869) (lf 8191210140627843104910)) (node (lf 101716168319113) (lf 16980353237) (lf 83572547584016) (lf 101716168319113))) (node (node (lf 22541666164743) (lf 9076653869361651826838) (lf 2056427) (lf 117661971955796)) (node (lf 118208171532435) (lf 125908377247941) (lf 8523735103) (lf 118208171532435)) (node (lf 319523) (lf 16174948559) (lf 3490121) (lf 319523)) (node (lf 11879686309) (lf 122610245099679) (lf 125354526933016) (lf 11879686309))) (node (node (lf 918828892453707908) (lf 12685107355) (lf 132507192058063) (lf 136354743648356)) (node (lf 87421711769747) (lf 127008023044231) (lf 3326211) (lf 87421711769747)) (node (lf 99517413499013) (lf 1531274456545656852) (lf 3473751) (lf 99517413499013)) (node (lf 16040452263) (lf 130307497435301) (lf 136350046027806) (lf 16040452263)))) (node (node (node (lf 1335443) (lf 6863008549520194945170) (lf 66527500755017) (lf 131952670539816)) (node (lf 29138736029715) (lf 1564735) (lf 2023603) (lf 29138736029715)) (node (lf 86441664369572614550765582) (lf 1695939) (lf 3309863) (lf 86441664369572614550765582)) (node (lf 6715398561535624495238) (lf 14967070875) (lf 3342703) (lf 6715398561535624495238))) (node (node (lf 2617434119) (lf 170428463505446) (lf 136905372803301) (lf 14362894422)) (node (lf 1237015) (lf 1630403) (lf 1135045110511911098) (lf 1237015)) (node (lf 18144022470681) (lf 7449731143) (lf 3506487) (lf 18144022470681)) (node (lf 8560081976655523119240) (lf 16980353181) (lf 109960827043856) (lf 8560081976655523119240))) (node (node (lf 40133852274697) (lf 136901614297269) (lf 139104396091621) (lf 131955623329876)) (node (lf 118209782145159) (lf 7822338331541218279556) (lf 1040505) (lf 118209782145159)) (node (lf 1859747) (lf 14027432081) (lf 3244363) (lf 1859747)) (node (lf 11611185293) (lf 1826977) (lf 10201579544) (lf 11611185293))) (node (node (lf 96217938927759) (lf 12550824091) (lf 1080995317913600174) (lf 15436071014)) (node (lf 981886983952621714) (lf 1646665) (lf 3522821) (lf 981886983952621714)) (node (lf 8412490009117514285188) (lf 1540282755446259734) (lf 3318163) (lf 8412490009117514285188)) (node (lf 3288719401) (lf 1062975421309026468) (lf 13423108168) (lf 3288719401)))) (node (node (node (lf 1409359877) (lf 169328347742228) (lf 66527500738633) (lf 116560312827956)) (node (lf 46731190542357) (lf 8523341879) (lf 137455464104114) (lf 46731190542357)) (node (lf 122606352326807) (lf 6241787981) (lf 3506473) (lf 122606352326807)) (node (lf 10920940892388331929636) (lf 68725718556749) (lf 3408249) (lf 10920940892388331929636))) (node (node (lf 13355786375) (lf 101717107957927) (lf 136905372803273) (lf 1597566)) (node (lf 17044108140551) (lf 55530505183301) (lf 139105067180221) (lf 17044108140551)) (node (lf 2214830105) (lf 16040714439) (lf 3506497) (lf 2214830105)) (node (lf 1532077) (lf 1826911) (lf 9664708624) (lf 1532077))) (node (node (lf 110510650499207) (lf 833265998702641304) (lf 139104396091565) (lf 125358687682646)) (node (lf 1261025489527685140) (lf 56630687899719) (lf 991345) (lf 1261025489527685140)) (node (lf 55528088969221) (lf 16174948497) (lf 3178833) (lf 55528088969221)) (node (lf 3288719399) (lf 15504023779) (lf 117658213859356) (lf 3288719399))) (node (node (lf 6493974569610265067656) (lf 4094124085) (lf 132507192107241) (lf 1032299)) (node (lf 86322065875085) (lf 12101532526851584983048) (lf 3375385) (lf 86322065875085)) (node (lf 56628540203047) (lf 1761493) (lf 3457381) (lf 56628540203047)) (node (lf 132503030849705) (lf 1612345848116068390) (lf 14362632278) (lf 132503030849705))))) (node (node (node (node (lf 1106053) (lf 132503030800529) (lf 9076843046387410583718) (lf 16912769148)) (node (lf 7674638256168252833928) (lf 139100906021045) (lf 1085498367919587504) (lf 138555109113976)) (node (lf 8117414157133615939732) (lf 14027399365) (lf 3391773) (lf 8117414157133615939732)) (node (lf 96218610196615) (lf 1745097) (lf 3457383) (lf 96218610196615))) (node (node (lf 11074117765) (lf 103915996881045) (lf 132506789404901) (lf 117659958689846)) (node (lf 117108525670547) (lf 105015642808479) (lf 16577650871) (lf 117108525670547)) (node (lf 7010483411371519295630) (lf 14832738501) (lf 3391797) (lf 7010483411371519295630)) (node (lf 101716705222823) (lf 14832853149) (lf 3416479) (lf 101716705222823))) (node (node (lf 13355901063) (lf 9076653869361651925158) (lf 1941739) (lf 136352864600136)) (node (lf 47832447000599) (lf 125907840344261) (lf 1139548160517701820) (lf 47832447000599)) (node (lf 10805813393) (lf 8781650092566125265038) (lf 3375433) (lf 10805813393)) (node (lf 4094042157) (lf 14967038159) (lf 109961363914776) (lf 4094042157))) (node (node (lf 95118293082253) (lf 4228358203) (lf 1957999) (lf 136353804124246)) (node (lf 17044376608787) (lf 127007083520135) (lf 3227907) (lf 17044376608787)) (node (lf 125905692598437) (lf 712723) (lf 3539285) (lf 125905692598437)) (node (lf 16040468655) (lf 1603338648727093284) (lf 116558836432926) (lf 16040468655)))) (node (node (node (lf 1204359) (lf 12148170899) (lf 66527500755045) (lf 116559507521576)) (node (lf 801725406134829203) (lf 139100905971869) (lf 1085497268139327664) (lf 801725406134829203)) (node (lf 1302559) (lf 1695949) (lf 3522847) (lf 1302559)) (node (lf 100617059360903) (lf 2039961) (lf 3211631) (lf 100617059360903))) (node (node (lf 13221798021) (lf 846776247694688404) (lf 132506789404873) (lf 12214845494)) (node (lf 117110136348821) (lf 401441) (lf 16980599003) (lf 117110136348821)) (node (lf 8191210140627843072142) (lf 1695823) (lf 3359031) (lf 8191210140627843072142)) (node (lf 128105521160357) (lf 14832803997) (lf 86871082516496) (lf 128105521160357))) (node (node (lf 40133852209159) (lf 9076653868811560468630) (lf 1941613) (lf 125358553464916)) (node (lf 118209782145171) (lf 117111747289221) (lf 8523604031) (lf 118209782145171)) (node (lf 1351843) (lf 14027448465) (lf 3539273) (lf 1351843)) (node (lf 12685025453) (lf 1004422578034032798) (lf 126454038577176) (lf 12685025453))) (node (node (lf 1171471) (lf 16845873339) (lf 132507192058031) (lf 138553766936676)) (node (lf 102815008792731) (lf 7896134315035445444742) (lf 3350935) (lf 102815008792731)) (node (lf 125906229502117) (lf 14832804037) (lf 3490135) (lf 125906229502117)) (node (lf 16040583343) (lf 1062977070778040516) (lf 10604232734) (lf 16040583343)))) (node (node (node (lf 1597587) (lf 1482805) (lf 66527500754985) (lf 136350717116456)) (node (lf 46730922074131) (lf 8523341883) (lf 2056419) (lf 46730922074131)) (node (lf 88521357615247) (lf 1794255) (lf 3375401) (lf 88521357615247)) (node (lf 8486285992611741450374) (lf 1126021967399051418) (lf 3482023) (lf 8486285992611741450374))) (node (node (lf 4764917767) (lf 170428463505430) (lf 132506789388489) (lf 16107724912)) (node (lf 17044108140563) (lf 1859779) (lf 2072701) (lf 17044108140563)) (node (lf 2214846493) (lf 14027448519) (lf 3522871) (lf 2214846493)) (node (lf 8560118009301034123400) (lf 139103053717709) (lf 116557896908816) (lf 8560118009301034123400))) (node (node (lf 40134926016521) (lf 136901614297257) (lf 132507057823949) (lf 136353669906516)) (node (lf 7895918115861830975622) (lf 8412634141899923931268) (lf 1040497) (lf 7895918115861830975622)) (node (lf 1351717) (lf 132505178579089) (lf 3260747) (lf 1351717)) (node (lf 15906218149) (lf 1810641) (lf 10940022812) (lf 15906218149))) (node (node (lf 113810124972175) (lf 16845856923) (lf 1076488969238724782) (lf 16108052592)) (node (lf 1286173) (lf 40136939708425) (lf 3547567) (lf 1286173)) (node (lf 1368103) (lf 16577716439) (lf 3514795) (lf 1368103)) (node (lf 3288703017) (lf 1892455) (lf 14227767331) (lf 3288703017)))) (node (node (node (lf 78582687194285503361908741) (lf 1387141674136010772) (lf 66527500738601) (lf 117659824472116)) (node (lf 29138736029701) (lf 8523341871) (lf 16712130791) (lf 29138736029701)) (node (lf 87421577519247) (lf 7315529805) (lf 3522857) (lf 87421577519247)) (node (lf 10920940888539839889416) (lf 51132995575837) (lf 3506553) (lf 10920940888539839889416))) (node (node (lf 10134610055) (lf 101717107859607) (lf 136905372803241) (lf 116561655005256)) (node (lf 30238650343447) (lf 55531042054213) (lf 139104127525053) (lf 30238650343447)) (node (lf 2214797329) (lf 13893165199) (lf 3522881) (lf 2214797329)) (node (lf 1433763) (lf 69825364418591) (lf 85772107743256) (lf 1433763))) (node (node (lf 7379454317793297612932) (lf 1116994424628740248) (lf 139104127590605) (lf 126458199326806)) (node (lf 1261021641035644936) (lf 47833655336967) (lf 1729451534465302640) (lf 1261021641035644936)) (node (lf 55528894341157) (lf 8855378520966094717072) (lf 3211601) (lf 55528894341157)) (node (lf 4228259887) (lf 8634112179769926238370) (lf 136349911810076) (lf 4228259887))) (node (node (lf 7674566190327676371080) (lf 4094074925) (lf 132507192107217) (lf 1925246)) (node (lf 103914386186381) (lf 12101532530700077023240) (lf 3408153) (lf 103914386186381)) (node (lf 56628540137479) (lf 16711868629) (lf 3506533) (lf 56628540137479)) (node (lf 132503030849681) (lf 131407143297191) (lf 1925283) (lf 132503030849681))))) (node (node (node (node (lf 1204357) (lf 1080961229026328744) (lf 9076870068535266164902) (lf 1032227)) (node (lf 1543675923) (lf 139100906021021) (lf 8892402629997261095088) (lf 16644030584)) (node (lf 8117414157133615939724) (lf 15638012101) (lf 3490077) (lf 8117414157133615939724)) (node (lf 127005338443943) (lf 2040021) (lf 3506535) (lf 127005338443943))) (node (node (lf 13221601413) (lf 846777897163571364) (lf 136904835916005) (lf 131953610063926)) (node (lf 117110136283283) (lf 105015844126878) (lf 2039929) (lf 117110136283283)) (node (lf 8191075032088930599054) (lf 15906480325) (lf 3473717) (lf 8191075032088930599054)) (node (lf 128105521160359) (lf 121510733455517) (lf 3383707) (lf 128105521160359))) (node (node (lf 13356032135) (lf 9076653869361651925142) (lf 1958123) (lf 138551887888456)) (node (lf 47832447049751) (lf 125908377215173) (lf 139104060407996) (lf 47832447049751)) (node (lf 725166411895472272) (lf 1712209) (lf 3408201) (lf 725166411895472272)) (node (lf 7315267629) (lf 14967038111) (lf 116558433779736) (lf 7315267629))) (node (node (lf 112710479126669) (lf 12819341499) (lf 69826438291535) (lf 138552827412566)) (node (lf 32437673631771) (lf 127008023109831) (lf 3252619) (lf 32437673631771)) (node (lf 99517145063557) (lf 745491) (lf 3359063) (lf 99517145063557)) (node (lf 12819226791) (lf 13134568226422339960868) (lf 117658348077086) (lf 12819226791)))) (node (node (node (lf 1335431) (lf 12550856883) (lf 57731273498697) (lf 117659019165736)) (node (lf 1220629) (lf 139100905906333) (lf 2056439) (lf 1220629)) (node (lf 86441664369572614550798358) (lf 1679555) (lf 3178789) (lf 86441664369572614550798358)) (node (lf 127005875364007) (lf 1117010369560772760) (lf 3244399) (lf 127005875364007))) (node (node (lf 4764803079) (lf 846777897163456660) (lf 132506789404841) (lf 13423370312)) (node (lf 117110136283269) (lf 1441185969645944864) (lf 16980598971) (lf 117110136283269)) (node (lf 8191210140077751713934) (lf 5436465223) (lf 3408183) (lf 8191210140077751713934)) (node (lf 6789194545579406164104) (lf 16980353229) (lf 10939924496) (lf 6789194545579406164104))) (node (node (lf 40133852209157) (lf 101717107974313) (lf 68726792429645) (lf 126458065109076)) (node (lf 100615985488007) (lf 125907840311429) (lf 8523849849) (lf 100615985488007)) (node (lf 1368227) (lf 132505178595473) (lf 3162443) (lf 1368227)) (node (lf 15906250925) (lf 1827037) (lf 131951596797976) (lf 15906250925))) (node (node (lf 87420906365063) (lf 12819325107) (lf 132507191861423) (lf 15301853284)) (node (lf 120407194837147) (lf 8486430125394151096454) (lf 3416479) (lf 120407194837147)) (node (lf 125906229436549) (lf 120960574849172) (lf 3539287) (lf 125906229436549)) (node (lf 8781505959783715618958) (lf 1062977070778040484) (lf 12080930868) (lf 8781505959783715618958)))) (node (node (node (lf 873787397950718084) (lf 169328817643556) (lf 57731273269289) (lf 138549740404776)) (node (lf 15944596496389) (lf 4228309039) (lf 2056371) (lf 15944596496389)) (node (lf 105014166282395) (lf 1794243) (lf 3408169) (lf 105014166282395)) (node (lf 1384489) (lf 1810525) (lf 3252619) (lf 1384489))) (node (node (lf 10134560903) (lf 170427993604118) (lf 132506789388457) (lf 16644595832)) (node (lf 30238247673875) (lf 1613893) (lf 8389501021) (lf 30238247673875)) (node (lf 2214846489) (lf 16040730831) (lf 3375425) (lf 2214846489)) (node (lf 10994736881380318609442) (lf 139103053717661) (lf 117657408552976) (lf 10994736881380318609442))) (node (node (lf 40134926082057) (lf 136901614280873) (lf 132507057823917) (lf 138552693194836)) (node (lf 7896026202252887867526) (lf 1630279) (lf 1024121) (lf 7896026202252887867526)) (node (lf 55528357437477) (lf 16174948553) (lf 3293515) (lf 55528357437477)) (node (lf 15906349229) (lf 1810593) (lf 13087506460) (lf 15906349229))) (node (node (lf 113811198713999) (lf 9224227824150620029082) (lf 1974385) (lf 16643981419)) (node (lf 85835946946058649289785356) (lf 12101532530700077023300) (lf 3383707) (lf 85835946946058649289785356)) (node (lf 30239321546759) (lf 14967038103) (lf 3375461) (lf 30239321546759)) (node (lf 3288670225) (lf 1612349146718330950) (lf 14228414548) (lf 3288670225)))) (node (node (node (lf 9463472261) (lf 103916265447589) (lf 57731139051561) (lf 136351522422836)) (node (lf 46732801155093) (lf 8523341855) (lf 16712130743) (lf 46732801155093)) (node (lf 122606218076311) (lf 7315497029) (lf 3244331) (lf 122606218076311)) (node (lf 10920940892388331929608) (lf 68725718556701) (lf 3539321) (lf 10920940892388331929608))) (node (node (lf 11208351879) (lf 105015642742935) (lf 9150634525732254580904) (lf 117661166649416)) (node (lf 47830836387863) (lf 55530236715013) (lf 139105000063196) (lf 47830836387863)) (node (lf 88521357631633) (lf 16040845519) (lf 3547567) (lf 88521357631633)) (node (lf 1532079) (lf 69825364353055) (lf 86871619387416) (lf 1532079))) (node (node (lf 1155085) (lf 1116994424628641944) (lf 139104127590573) (lf 14362173526)) (node (lf 1261025489527685128) (lf 56629748359175) (lf 3162371) (lf 1261025489527685128)) (node (lf 55528894275589) (lf 712789) (lf 3391829) (lf 55528894275589)) (node (lf 3288719375) (lf 1876069) (lf 10470015004) (lf 3288719375))) (node (node (lf 7674638247921714299016) (lf 4094074909) (lf 132507057856721) (lf 136355548954736)) (node (lf 103914386137229) (lf 12101532530700077006856) (lf 3473689) (lf 103914386137229)) (node (lf 88858040197222780681601030) (lf 1761481) (lf 3539301) (lf 88858040197222780681601030)) (node (lf 97318390276241) (lf 9076870068535266394310) (lf 16107462768) (lf 97318390276241))))) (node (node (node (node (lf 1335429) (lf 12282405043) (lf 9076870067985174806694) (lf 1335422)) (node (lf 10134659219) (lf 103915996946589) (lf 1085498367919390896) (lf 16912466044)) (node (lf 8117414155484147122316) (lf 13490495625) (lf 3359007) (lf 8117414155484147122316)) (node (lf 100616656707719) (lf 1745049) (lf 3539303) (lf 100616656707719))) (node (node (lf 11074183301) (lf 846777897163571348) (lf 128108608659625) (lf 136351656640566)) (node (lf 99516071190661) (lf 516157) (lf 25233924200) (lf 99516071190661)) (node (lf 8191210140627843104918) (lf 13758931085) (lf 3506485) (lf 8191210140627843104918)) (node (lf 101716705222821) (lf 139103053766813) (lf 3244417) (lf 101716705222821))) (node (node (lf 1122313) (lf 9076626847213796245654) (lf 1925347) (lf 13422805064)) (node (lf 100615985488019) (lf 125907571875973) (lf 8523735135) (lf 100615985488019)) (node (lf 303139) (lf 12396716465226540220432) (lf 3457353) (lf 303139)) (node (lf 7315234853) (lf 14966972575) (lf 117657945423896) (lf 7315234853))) (node (node (lf 774704907479523460) (lf 12685107379) (lf 110621361578709332567638062) (lf 14362329174)) (node (lf 50029859676187) (lf 127007486173319) (lf 3293443) (lf 50029859676187)) (node (lf 125906229469349) (lf 1744981) (lf 3408215) (lf 125906229469349)) (node (lf 11745419407) (lf 128108474179749) (lf 131951999451166) (lf 11745419407)))) (node (node (node (lf 1597575) (lf 12282388627) (lf 57731273498665) (lf 126455112319016)) (node (lf 15944596496403) (lf 851282596235411612) (lf 2023651) (lf 15944596496403)) (node (lf 86441664369572614550798350) (lf 1794253) (lf 3211559) (lf 86441664369572614550798350)) (node (lf 127005875298439) (lf 778331) (lf 3285391) (lf 127005875298439))) (node (node (lf 2617368583) (lf 1499191) (lf 136904835915945) (lf 14228676692)) (node (lf 7822122132367603810436) (lf 1614019) (lf 16846119099) (lf 7822122132367603810436)) (node (lf 1318945) (lf 7449747535) (lf 3473719) (lf 1318945)) (node (lf 8560118009301034123428) (lf 14832738461) (lf 13087408144) (lf 8560118009301034123428))) (node (node (lf 22541666230281) (lf 101717107974297) (lf 110016824881924623630434348) (lf 15772319828)) (node (lf 118209782210711) (lf 125908377182341) (lf 1040509) (lf 118209782210711)) (node (lf 1466531) (lf 16174948557) (lf 3195211) (lf 1466531)) (node (lf 12684992677) (lf 1827025) (lf 136349643374616) (lf 12684992677))) (node (node (lf 113809185431687) (lf 16845889723) (lf 131407143362735) (lf 136354877866086)) (node (lf 837756402579759250) (lf 8486466154191170060422) (lf 3514795) (lf 837756402579759250)) (node (lf 6641602578041397330052) (lf 1761367) (lf 3277149) (lf 6641602578041397330052)) (node (lf 1450033) (lf 1044961022799544484) (lf 1597603) (lf 1450033)))) (node (node (node (lf 1089541) (lf 169328817643540) (lf 62129454227529) (lf 11275321384)) (node (lf 29139004497941) (lf 4228309023) (lf 1859763) (lf 29139004497941)) (node (lf 105014166282391) (lf 1053962173398220994) (lf 3457321) (lf 105014166282391)) (node (lf 26940786663461) (lf 51133398294557) (lf 3375481) (lf 26940786663461))) (node (node (lf 11208302727) (lf 1396149973036613654) (lf 136904835899561) (lf 16913031292)) (node (lf 47830433718291) (lf 46734412161093) (lf 139105067180253) (lf 47830433718291)) (node (lf 2214846481) (lf 14966972615) (lf 3408193) (lf 2214846481)) (node (lf 1433773) (lf 139103053652125) (lf 136349106503696) (lf 1433773))) (node (node (lf 92918464454791) (lf 136901614280857) (lf 139104396091597) (lf 14228111444)) (node (lf 1253401) (lf 56630151028807) (lf 1024113) (lf 1253401)) (node (lf 55528894308389) (lf 14027399313) (lf 3342667) (lf 55528894308389)) (node (lf 1433647) (lf 122060556337312) (lf 116558702215196) (lf 1433647))) (node (node (lf 113811198828687) (lf 1548349) (lf 62129722499121) (lf 16644923512)) (node (lf 85837127663781805736280084) (lf 12101424440460528091144) (lf 3195149) (lf 85837127663781805736280084)) (node (lf 56628540153895) (lf 1108007568553853078) (lf 3391845) (lf 56628540153895)) (node (lf 7583703081) (lf 1612349146718330918) (lf 14362001443) (lf 7583703081)))) (node (node (node (lf 10000343173) (lf 103916265447573) (lf 62129453998121) (lf 12080627764)) (node (lf 46732801187861) (lf 69823216672799) (lf 16577781975) (lf 46732801187861)) (node (lf 105014032031887) (lf 14027432133) (lf 3309867) (lf 105014032031887)) (node (lf 10920940892388331913224) (lf 12839492372788972978204) (lf 3187075) (lf 10920940892388331913224))) (node (node (lf 13355835527) (lf 135802505322663) (lf 893035) (lf 126457259802696)) (node (lf 30238247673863) (lf 55531042021381) (lf 139105000063164) (lf 30238247673863)) (node (lf 10805829789) (lf 14966972559) (lf 3178821) (lf 10805829789)) (node (lf 1532067) (lf 14967070935) (lf 10939990040) (lf 1532067))) (node (node (lf 9887797121271134814221) (lf 1116994424494424216) (lf 8855504637150434525356) (lf 15772336214)) (node (lf 1261025489527668744) (lf 127007486189767) (lf 3187075) (lf 1261025489527668744)) (node (lf 88253503491431971867082756) (lf 745557) (lf 3473749) (lf 88253503491431971867082756)) (node (lf 11879702695) (lf 1603340847951945796) (lf 10940039198) (lf 11879702695))) (node (node (lf 7674638256168252850316) (lf 8389107765) (lf 132507057660081) (lf 138554572243056)) (node (lf 6936696433977169445004) (lf 114912455614661) (lf 3490073) (lf 6936696433977169445004)) (node (lf 88859811084653856798556166) (lf 2040023) (lf 3359079) (lf 88859811084653856798556166)) (node (lf 132503030833321) (lf 9076870068535266394278) (lf 16643981347) (lf 132503030833321))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x922344c3b50bb5 0x8b2120c2410922 0x5a60548169050e 0x15da124c2070489) (w 0x15941b8468b8b46 0x374346c4f909ea 0x1a4604e82168d1f 0x14aa2b2c5a50ac9)) (q (w 0x1a5627c86938b4a 0x27406c86978466 0x1a4037807c8d33 0x3141194069862e) (w 0x9f404b821680df 0x1a7624684bc8d37 0x14da281c5a30a05 0x164c2b4469f8b46))) (q (q (w 0x1a4c29045698b06 0x15762d1855c8d43 0x1a7e156869f0a45 0x89a29ac6930a69) (w 0x14ac11846a38922 0x1a9e22884c48d4b 0x1552277c4ef0a09 0x6d4184851f0ae2)) (q (w 0x155610582268a0b 0x148a354c28b0981 0x18d400a46ab8b46 0x115c26246358c02) (w 0x149a1dbc3b70d5b 0x157a357c5610ae6 0x89a358c5790b26 0x60412046b38516)))) (q (q (q (w 0x15862b985608d6b 0x166235bc2550951 0x16942bf46b98aba 0x1af622884808d77) (w 0x3d235fc4ab0725 0x19f207ac52709de 0x1b0634284ef89a6 0x1aa228fc51f0369)) (q (w 0x3b409246c38762 0x11640ff848a8d8b 0x177c2f080148d8f 0x1b2625182468bc3) (w 0x1862359c2070d65 0x8c212bc5c504ae 0xb141f746cb8532 0x1b362578498858b))) (q (q (w 0x138a029c0530b51 0x428e86cf8b2a 0xfbc0e984608da3 0xa240e046d387d6) (w 0x1b3c2a846d58506 0x8a2367c3090002 0xe9c1c946d7840e 0x116c1f546d981da)) (q (w 0xa1414681c08db7 0x13a627584e8850b 0xf7a275c20b0115 0x702276c4ed0aee) (w 0x8a411382a1039e 0x15aa2bbc2070492 0x1b76298856b8ae6 0x7022aac0a10aa9))))) (q (q (q (q (w 0x12ac24c46df841a 0x1b7636e83708dc3 0x1522371c1f70339 0x13cc28045498ae6) (w 0x1b9605880dc8a03 0x138e27284e30001 0xbe2272c4f50d49 0x3ac09346a5883a)) (q (w 0x1a9602a86a48dcf 0x5340c686df0489 0x1ba610382248dbf 0x14ca28dc4f30a35) (w 0x6140e0453389e6 0x1bb604e82188dd7 0x6d2279c4f30a51 0x5ac37445298da2))) (q (q (w 0x1bbe12886d68da3 0xc220dac51d0369 0xa040e0451d8aa2 0x12541154281850e) (w 0xe4a2a8c28b0d52 0x11c06f46f181da 0x148c2d184fa8de7 0x168e34585448a47)) (q (w 0x16a37ac027044d 0x73c11346f78042 0x2ec14f86988df3 0x151e2c985468df7) (w 0x22410846fd89fa 0x1bfe12886e88113 0xfb2380c2510491 0x126c254470388ba)))) (q (q (q (w 0x1c1e2ae84fa8e0b 0x137626f84dd0001 0x145a26fc2510951 0x1c2627e85178b26) (w 0x37a385c0bf01b9 0xb3c1f7470d809a 0x14ae29582348e1f 0x1c460ab841d0335)) (q (w 0x1fa27ac4f50a55 0x1bf406e452b80c6 0x1c56100807e8e27 0x28c38bc0e90115) (w 0x1c662d285128147 0x126238dc0ed0205 0x85a139c27304e2 0xd7432b46a18d42))) (q (q (w 0xdfc1c2871d8cce 0xfbc19283ec8e3f 0x122419084828e43 0x67602a819c8643) (w 0x1c8e16c83bb06e1 0x892392c087015d 0x73425f84950392 0x3940738504839b)) (q (w 0x126c21484a88e4f 0x6dc0dc82a48e53 0x10941ec84028e57 0xc069472d8936) (w 0x1bd437f40d3800a 0xaec1f146f5840e 0x1cc606586348e5f 0x16c602a804f0b61)))))) (q (q (q (q (q (w 0x1cce0218045048d 0xffa39ac33908e1 0x15cc2bd473787b2 0x160e2c985828e73) (w 0x15e22bfc7190afd 0x63412145798b26 0x9d607582748b27 0x8b238cc2b507c5)) (q (w 0x40a39dc01f0042 0x104c31f473d81d6 0x114425f463f8842 0x13a627480008e7f) (w 0xa923a0c0710255 0x133c342474384ca 0x1d1e0b682288e8b 0x81c12481e5048d))) (q (q (w 0x123425681c103cb 0x1d2e25082488e93 0x1d0e12481e50e85 0x14ea37cc6f90451) (w 0xb641fc453b8a7a 0x8160e482048e9b 0x89c0f285770e85 0x1ce427f474f840e)) (q (w 0x2c00180ae8e73 0x1d4e02082428ea3 0x1d562e684d30ba1 0x114e22982c307d5) (w 0x1a02285c53d0a15 0x19fa3abc4d109b2 0xfc226cc4d509b2 0x1d6625e867f8926)))) (q (q (q (w 0x52c01181d102e1 0x8460a782108eb7 0x11ca258c4490961 0xac41764473888a) (w 0xace15983da85db 0xb42175c2b105d5 0xabc16942d1855e 0x6460a6819085a7)) (q (w 0xbba0c9c14d0325 0x111423842ef8562 0x117e221845e87b7 0x5c2221c44308c1) (w 0x52c0b741718296 0x118624e870082df 0x137a044c2710111 0x111439a4271893a))) (q (q (w 0x113e21f844e88e3 0x5fa0bec14902f9 0x51c0af41498292 0x57e2208466828f) (w 0x1d320bfc2510de9 0x2f43914467881a 0x73614481cc89bf 0x15da36fc4a10dbd)) (q (w 0x3c034457783ca 0x139e273800080d3 0x6a000c4e10001 0x1534184401b89e2) (w 0x13c62a7830889c3 0xc222a6c5530611 0x169428343098aae 0x13fe2b984fe8a0f))))) (q (q (q (q (w 0x138200dc53d0035 0x168427b44e18b3e 0x62d0800089ef 0x1502278c5a109e1) (w 0x163c2a6453d8b2a 0x139e2b884e68a83 0x52188c3110029 0xac400a42af855e)) (q (w 0xc3618680148563 0x5218ac3150029 0x18bc00a454d8c5a 0x154e31b80148a9f) (w 0x522abc6390029 0x18c400a45718c66 0x163e2e080148ae7 0x522cac5af0029))) (q (q (w 0x4c18b40158baa 0x167e2f783168027 0xc5a004c009062d 0x17ec2cf400f801e) (w 0xace0a882b2862f 0x1532044c14f0111 0x17d42a7454d8be2 0x154e30185528a9f)) (q (w 0x15c22abc6070aad 0x17e42b945718bfa 0x163e2df858e8ae7 0x522cac5ad0b29) (w 0x1b7c12040158ba6 0x1a600180688b3f 0xf922d0c1570431 0x55c10a43e582ae)))) (q (q (q (w 0x1be401081708b4b 0x1aac2d245ad8452 0x3c00986348b5f 0x1ba2e0c6770012) (w 0x1284201406f852e 0xd8c16d84e28ba7 0xaec323436386e2 0x59411445d58cda)) (q (w 0x19b22f8c2070bdf 0x1a1a20cc6470832 0x135626a85fb89a2 0x18b6292857907c1) (w 0xb02317c0270449 0xd7c367453f8a7e 0x2641b4463186c2 0x18de38383688c67))) (q (q (w 0x1aac10b463981be 0x9c0e981708d0f 0x130424a8225044e 0x2d427146cf898a) (w 0xfde0bb83f68dbf 0xf2625583c90db1 0x3a410580c90115 0x2d4119408b8142)) (q (w 0x24c05980d88193 0x1b6625684c08127 0x139a37ac1c902e1 0xaec17e408f811e) (w 0x3c2ab470180aa 0x1e2383c67b0012 0x1b7a391c06d00c6 0x3442ab46df817e))))))) (q (q (q (q (q (q (w 0x1d3601282d28e6b 0x972398c0d10e61 0x1d76116822b040e 0x113e2708589089d) (w 0x71621f81c50636 0x156218dc43f089d 0x7a436a443f89c2 0xfe2222c14d088a)) (q (w 0x1672018c0310066 0x1254260444f8a02 0xac15744e18456 0x162602a80de8ab3) (w 0x67a024c0490e15 0x1562384c0df0e12 0x33c12545598296 0x1cc1a6807e8e17))) (q (q (w 0x11ac0c683fe869b 0x2400785728ebf 0x66a3b0c65f0026 0x151c17e476382e6) (w 0xcc41fc476589fa 0xcc60bb840f07ee 0x100c1fe81e90381 0x130422c8493095a)) (q (w 0x12b425f4767898a 0x1ba40bf81708ed3 0x11ac202476b84a2 0x1b5422c84be8edb) (w 0x1cac3b5476f8382 0x15623a1c4610e86 0x14cc2c34771801e 0x37434a82368ee7)))) (q (q (q (w 0x19ec0098706846f 0x87e10f84c08d2b 0x45e090811700f5 0x892090c763048d) (w 0x52383c14f0296 0x1fa00ac0ab015a 0x3c2b8476383f6 0x523bac6730026)) (q (w 0x7a40c84015814a 0xaca3bbc40307fa 0x18bc11342b3888e 0x7ec038807e888f) (w 0x164e15185928c5f 0x1de60558281044d 0xf7a372c5010dc9 0x8ca226c2b9089a))) (q (q (w 0xbda3bdc0bb052e 0x5e411842f785aa 0x5ec11a4179852a 0x147c0da84e70dbe) (w 0xcbc19683f482f7 0x20400e807e852b 0x1fe0e38146803b 0x51e30884d30c2d)) (q (w 0xcbe30984d10c2d 0x12f2308c4cf0c2d 0x184430a46df88a2 0x18560c582408c23) (w 0x182630484110c1d 0xf9e01583e702e1 0x183e11486f902e1 0x1df622a816b07d9))))) (q (q (q (q (w 0x12a23bfc3d907d9 0xf641f547818862 0x1d4c2304783884a 0x18ca3a9c207093a) (w 0x1040c946338576 0x126c21284a88083 0x71e0e3831a8f0b 0x1e1e1b8856907e9)) (q (w 0x1e26228869d0f01 0x64a3c5c6bb07e9 0xea4262478d83be 0x1b4614386d08f1f) (w 0x46608c811d0201 0x36208ec3d90931 0x82c2ac47918c6e 0x362105c22d044e))) (q (q (w 0x82c1b64793812e 0x1e561a283d68417 0xff23cbc35907ad 0x1dc095479985be) (w 0x1e7604f82168f37 0x1e6a3cfc3e906d9 0x13cc2be479b878e 0x1e8e05d82328f43)) (q (w 0x1e8a3d2c54705f1 0x11441f6429f853e 0x1e9e16883ee8f47 0xfb23d4c2990465) (w 0x14406e47ab843a 0x89c0d5822a8f5b 0x1ec620d84a68f5f 0x3623b4c4510ed1)))) (q (q (q (w 0xefc35f47b38272 0xd4c03280828d7f 0x1ede14586a68f6b 0x10f23dcc46d0905) (w 0x166425347bb832a 0x1e561dc87948f7b 0x91a3dfc4a30495 0x1a2c3de47c18312)) (q (w 0x7460e8816e8f87 0x1a0a3e2c4d70ca9 0x153a3e3c67d09ae 0x193c00780090026) (w 0x11ac0fc84828f93 0x6ca3e5c4c5050a 0x5ba3e6c18503f2 0xfac0e787cf8056))) (q (q (w 0x12f424983ed0fa3 0x1afa3e9c4510d4e 0x30c11946bf8742 0x243ba42338d26) (w 0x4c43c946738ce6 0x36422784a68eeb 0x119c2b483708f27 0xd742fb456985b2)) (q (w 0x17ce1c2837f0be6 0x17ba2fbc26f0931 0x4cc3c945ef815a 0x181626886048267) (w 0x1cda227c44f01bd 0x18142ff4737831a 0x13c06f45f38be6 0x17fe0b58702809f)))))) (q (q (q (q (q (w 0x12a2302c19504b9 0xc9416847d58876 0x1db60c2876c8faf 0x1f661ff833905d5) (w 0x1f6e24e82530951 0x1cda3eec3b10981 0xcd423947378942 0xb4219ac4830916)) (q (w 0xd3c24547df8056 0x9443a947e188ae 0x17c612685f08ea7 0x4722c9c4a10b25) (w 0x10b43e6411d8936 0x1db6216876c8f9b 0x1c020e2c4770389 0x9443a14477883a))) (q (q (w 0x1d0e21687ca8e03 0x1006200848f0809 0x1f4a1fbc40f07ed 0x127438044058862) (w 0x1f2e0ab83e28e03 0x23e2f98095011d 0x138204ac3b10f6d 0xa2c1da84c50f3e)) (q (w 0x4c3b8479f8156 0x69c181848908da 0x5c422f82d30356 0x89c0e0802b064a) (w 0x12ac0a581d306da 0x13142248495095a 0x2ac14586a909c2 0x18fc30441a7876a)))) (q (q (q (w 0x16c402985c28357 0x102c3e187ca80a7 0x21401885288893 0x86410a81db04c6) (w 0x13cc11882350332 0x17cc0bb85330a36 0x6640e182148063 0x5dc28d84f30062)) (q (w 0xc400c82188063 0x18c4160401989e6 0x17cc18e851d0a7a 0x13741af853e8063) (w 0xbcc18e803106ca 0x642be83e307c2 0xb41fb84410662 0x5dc20783f90336))) (q (q (w 0x4fc07840198be6 0x41c0848005005b 0x1aa2018c75b02e2 0x1262042c4ab074e) (w 0xc94262419b8566 0x76e19187de8387 0x11443c483eb07da 0xb0621d87da84c7)) (q (w 0x86610c87a107c5 0x36a179c2d907e9 0xa24262431d8186 0x106c30b433188b2) (w 0xe9e169836c86cb 0xfde1a783af07ad 0x22092c1410249 0x37220dc3510696))))) (q (q (q (q (w 0x1c9a220c0bd026a 0x17cc26e45298be6 0x62f9800089bb 0x13a229ec5f30c61) (w 0x17cc27144e98be6 0x139e2f984e689c7 0x6d228fc5f30a3d 0x17cc1b141b58be6)) (q (w 0x14162f9850486c7 0x5f20bdc5f302f5 0x41a0bec4e70a22 0x14013802301e2) (w 0xc26274830881e3 0x6ba0e1c3230385 0x12f229fc1b30042 0x53437545b1892a))) (q (q (w 0xa3a304c4010be7 0x1ba2318c1b7037a 0x93c3a3463f849a 0x9f43ce40a7814e) (w 0x1bae25087c08d53 0xdb22f7c24d0bdd 0x1f7c1f64727815a 0x1e760b983fe8ee3)) (q (w 0x67a3d0c03905d5 0x1141fe47b782ae 0x5dc11847c187fe 0x90c02082448f87) (w 0x1f2e16a84008083 0xfaa3e9c02905a1 0x19ea3e7c3ed0f9e 0xe24175467b89a2)))) (q (q (q (w 0x1c641b647e386fe 0x193c1ae865e8e33 0x19ec33b838506fe 0x4d405e868e8c9f) (w 0x19de02a819e8cbf 0x1a1a33dc1530435 0x168c17a47e5813a 0xfc17645a387be)) (q (w 0x1f9e013816e85db 0x1fe1f1807f07bd 0x1fa60aa81f3033d 0x28a21fc43f068d) (w 0xf8a051c20f018e 0x13a23f5c159057e 0x147a274c0b70182 0xf7a3f6c29b0526))) (q (q (w 0x83c38b41c5838a 0x15461d885508e2f 0xe7e2a0856f073d 0x1506353828b0bb9) (w 0x15be09c84d10bb9 0x37a3f7c4d10c3d 0x10cc24547f18272 0x13442e847f388a2)) (q (w 0x1d2632787488feb 0x1d623fbc18f0805 0x114435382770cf6 0x74601181d08cf7) (w 0x1fe60a7814d0485 0xfaa3fdc49307d5 0x11740b747fd8846 0x1ff61ec87fc8fff)))))))) (q (q (q (q (q (q (q (w 0x1a20e0c64f0381 0x193c2cf40698c9e 0x15de32785768b3f 0xa02142c64f0509) (w 0x193c36942818c9e 0x1b5632786d48da7 0x223a7c64f0e9d 0x193c00740098c9e)) (q (w 0x4e3278012801f 0x1dba3b3c64f0ecd 0x193c3bc476f8c9e 0x1d0e32787428ef3) (w 0x182220dc64f0835 0x193c2f946098c9e 0x193e06682408be7 0x9e613c827b0a3d))) (q (q (w 0x9ee0a7814b0451 0x147e0fc81ff0381 0x7023bac0bd0ee9 0x424081806301d6) (w 0x2f40994801850a 0x18fe0b3863e8267 0xa8615182a10381 0x163a401c1cf0989)) (q (w 0x20162dd80a10152 0x702375c2070dd5 0x193a39ec2850e7a 0xa8435a464f830e) (w 0x6b2403c2890daa 0xa8c35a4809808e 0x202e1a483d68d6b 0x1b9e15086e70381)))) (q (q (q (w 0x1b7c21a84510ff5 0x17b437786008ff7 0x31c31a480d8296 0x1f64201480f819a) (w 0x176c04c85ce8fb3 0x177404c85d09023 0x1c1621787049027 0xffa0b1c1630e05)) (q (w 0xe8c2e0481588d6 0xd2c1a885c0902f 0x7e40c181b29033 0x206e1e385c08307) (w 0x1c8a40ec3c71015 0x10d41f6405780ae 0xc8c168472388a2 0x190626986408647))) (q (q (w 0xfbc1f680290fad 0x123c24882290faf 0x15e0fe8056903f 0x7f61d183af0025) (w 0x17323b2c76501b9 0x201c2f445cd89a6 0x93430080b1017a 0x59c40f86b69043)) (q (w 0xebc40b4823886e 0x12d625a83de902f 0x2052411c2551045 0x124c25681c10be6) (w 0x209607486348be7 0x1aa2413c7330561 0x133c34146af8d5e 0x1e9616c87a49053))))) (q (q (q (q (w 0x1a0a415c2a30495 0x10dc3ed482d8e8a 0x20be12987048fb7 0xa5e09a82970d31) (w 0x1a661d083ad0b81 0x20c636f84930e45 0x702419c2770211 0x92c24b820d102a)) (q (w 0x1772106c4a10542 0x1c8c2fe409f813e 0xccc1eb44978296 0x21c1234337866e) (w 0x5cc39647238326 0x1ffc1f7483585aa 0x5b41f747ff87d6 0xd9433642c7858e))) (q (q (w 0x1fce1aa87f286cb 0x4c004800f0a99 0x148e291821a8a9b 0x4b241bc2030915) (w 0xb0c36d48398162 0x1b6e22b848a8587 0x12dc2e082df0ecd 0xb7e24686010956)) (q (w 0x1a123b3c4690d29 0x11640e0483b8712 0x12b43af84c5107b 0xbaa41fc4c10926) (w 0x2074200820d019a 0x836142813f031a 0x120a3ccc4690f31 0x115c34a484183be)))) (q (q (q (w 0x21161c582589087 0x92c0f481df0911 0xf82423c1c10542 0x11b424043e1881e) (w 0x21060f488409093 0xfb418181c90915 0xc0e21883eb0f9e 0xd1422582d50b45)) (q (w 0x12b43af81c08b47 0x11ac106484b8926 0x13ea106c285051a 0x2114394484d8d0e) (w 0xfb40e187de908b 0x114439f849307d6 0x108c3bf484f8862 0x112c31682148eff))) (q (q (w 0x994147462d84ee 0x20ae0c6882a90a3 0x214e00182d10ffd 0x117622e88030e05) (w 0x17ba381c4a11055 0x81c05345ef840e 0x1bae12686ea814f 0x1d7a24bc151092d)) (q (w 0x10ac3cc475f8942 0x15de13d85768857 0x98a14bc0bb052d 0x9ec3a742638862) (w 0x4ce04b813284f7 0x117a00cc1570031 0xb4c18383050306 0x1c1c10481c1064a)))))) (q (q (q (q (q (w 0x82c00181d302e2 0x1254261836d07d2 0x2ac11683b5044e 0x1e7c0d341838516) (w 0x82620682f2834f 0xc7202bc13d00ad 0x123c131420b80aa 0xec4367422d8f02)) (q (w 0x2c39142638516 0x89c3b580af036e 0x81c24e825102fe 0x1314256883c860b) (w 0x37a142c2850982 0x20da183c13b00a2 0x1254125431d86b2 0xf0440d43e9891a))) (q (q (w 0x7e429f880e88bf 0x180436a88070302 0x1624309453f849a 0xa843a086e68e47) (w 0xfe63b983f88e83 0x13e23a7c4330d79 0x11b40e044f589ea 0x1e661f0866e8ee7)) (q (w 0x138425681d30061 0x1b0c1458085098a 0x134c33940318762 0x1906320864689c3) (w 0x1e7e09f845f07ad 0x19c2401c5010f59 0xb42403c6170826 0x1dfa17fc2ff063e)))) (q (q (q (w 0x19c218fc3d90fa2 0x1aca205c66d0816 0x7022ddc5bb100a 0x1822359c6d50db2) (w 0x6f423587cd0f42 0x1f3624984c08db3 0x1f4632183850c75 0xec4106c20d107d)) (q (w 0x206e25085e30bae 0xea42f4820d0bb5 0x4d409c881b070a 0x1aac2d0420d8942) (w 0x1a3634680d89057 0x145241bc3890ca5 0x18ec02a819f1056 0x1144181483d82ae))) (q (q (w 0xc7c353430387b2 0x122241fc42308a2 0x534123485588d6 0xe0c3234857829e) (w 0x46c20d807a90b3 0x1cc095411b81da 0xeb43e4441b878e 0xb241f8485b8742)) (q (w 0x7840e0485d88b6 0x207425587c890bf 0xec409f83b70982 0xec42eb48618bae) (w 0xd6442a48638752 0x46a42ac2850406 0x85a08dc061027e 0xe0c321427984f2))))) (q (q (q (q (w 0x14c427f820b10cb 0x82e309835d0ca6 0x30c10587a90d09 0x219e1b181b48417) (w 0x11ec0d887a10801 0x10b41eb880b08fe 0x11fe0a087968363 0xaba3d0c1430f2d)) (q (w 0xb2418b800f0026 0x63414242cf859e 0xb6c3474317829a 0x12ac37842db8096) (w 0x11ac3e543b5876a 0xc5c05e83bb0d1e 0x218c40d8055050a 0xdbc41b820d0fa2))) (q (q (w 0x8361ae85d70bea 0x13fc18bc13b0f59 0x1ea442a85310b66 0x18ec2fa822f04b2) (w 0x1bc62eb883710c6 0x185c2dc842d10a9 0x1eb6303805500a2 0x1ea3e5c13d1001)) (q (w 0x1a2426047d180da 0x1a6a344c27704fa 0x1dd4400c4fb0d56 0x206e42680d88eeb) (w 0xc7e2288423063d 0x1be06286dd00dd 0x190a062c08d0f25 0x1a236ec5b700a2)))) (q (q (q (w 0x72c24340398072 0x124c39f406988b2 0x1f0c15385a490ab 0x1302153c53309e6) (w 0x92c1f485b10c5a 0x119c2bf87108b4b 0x25c29180de8aff 0xdac1f5452384fa)) (q (w 0xbee38982fa86d7 0x1b7c3fd84ab059d 0xfe61fc82348c5b 0x1a34026809102f9) (w 0xf92048c2db0d1e 0x1e3c225836d056a 0x20ac04685af04ee 0x16640bec68b0752))) (q (q (w 0x23433d42db894e 0xcf424343e586da 0x1a361a4880b0cf7 0x1c461f887e706d9) (w 0x19b2389c38704bd 0x13441b2861705b6 0x148c2ed42db8fde 0x17a4155845f076a)) (q (w 0x190c02a8441033e 0xe0c27d85150b9e 0x16be0ab85af070e 0x16bc3f3c41d10c9) (w 0x115c30e861304ee 0x167c05880d88b5f 0xf84337820b0c4e 0x4e410d85250af2))))))) (q (q (q (q (q (q (w 0x9dc42885db012e 0x366309861d02ae 0x50c04080470881 0x7bc0fa806b0b6e) (w 0x4d405e82ad0222 0x1e7c2f483bb053a 0xe1c12f85cf01b2 0x5f429b84fb0a12)) (q (w 0x187430982770752 0x16bc2e087e70692 0x184c225845708b2 0x122c235843c81b3) (w 0x1540cf81ef090e 0xe0c105c6130c86 0x12ac2e0834f0b3f 0x167a2d7c3a9097a))) (q (q (w 0x18040e085af0692 0xea425e84ad02ae 0x5f41c385cf0a2a 0x167e309861d0cd2) (w 0xe0c2d7c7230c85 0xa342ed80970272 0x13ec1c385cf0b3e 0x19a430e861302fa)) (q (w 0x19a434280d90fce 0x1e6206cc2db0c26 0x16bc292842b0af2 0x9f404b81390436) (w 0x1102292c61302ae 0xe0c2bcc64300aa 0x14942ed879f0bd2 0xea427d83870b9e)))) (q (q (q (w 0x190a292c3490c26 0x102420e866f05be 0x1494345817d07c2 0x187433485c102ae) (w 0x123425582db0c26 0x13043e6844b08ae 0x3661d480d90f1e 0x1540bec3870ba1)) (q (w 0x15241f282b505f2 0x129c2ce859b09e6 0x185c338864705b2 0xe0c41f81ab0c3e) (w 0x1f0a0d5c4d10752 0x4dc31382ad0a6a 0x17a42db8243053a 0x7bc0ef81fb03c2))) (q (q (w 0x11b41a484870f3e 0x1c440e082cf0592 0x184c3008277051e 0xbe437e85ae8593) (w 0xe1c2e78055012e 0x170415a868d025e 0x72c2ed885d0eb2 0xb64164828d039e)) (q (w 0x1a143378643082a 0x1c4c0d586130c3a 0x124c25684ab0706 0x1a9c41f85b1091a) (w 0xea406c84510dbe 0x6ae0bb846681b3 0x21620e7c4d102f9 0x140406e828d80aa))))) (q (q (q (q (w 0x177409c87b10b3a 0x69c06186170cda 0x2c438186708593 0x110406e82d90bd6) (w 0xad432380550d4a 0xb6e1d4836d0706 0xb7e03b83c70259 0xb6c046828d01bd)) (q (w 0x16742cd85010a92 0x4e435984a7040e 0x181c1b285dd0c56 0x69c164866d0c2e) (w 0x902146c3a90662 0xa3210fc3e9043e 0x73e06c81cf09a2 0x15406e823309f1))) (q (q (w 0xa6406183830c86 0x173c09c86130c4e 0xe1c34281a70bb6 0x1fa407281b4851b) (w 0x159428b810d06c6 0x15e427c84fd0a0e 0x19d41dd829d017a 0x190c02a841d0272)) (q (w 0x132c149886681cb 0x1fa42db81f5055a 0x159428b85390282 0x13e427e84ff07ae) (w 0x19d43b280dd068a 0x1c620dac055083a 0x119c3f682ad032e 0x146c34586bb0fd2)))) (q (q (q (w 0x152c2a285430a76 0x139c33782d90d4a 0x2c405b80c10e06 0x3942f4845f036a) (w 0x5c015875d04ee 0x4e40eb867505a6 0x19a420e82b5040e 0x173c309864300aa)) (q (w 0x56428b820a802f 0x75c2bc80e509fa 0x19a43098643083a 0x1c0c21e88468057) (w 0x123401585e9101e 0x115c1a782cb097a 0x176c1b68383002e 0x180435981bd034e))) (q (q (w 0x1a142e783a90662 0x73c1468207070e 0xaf41f1401781b2 0x190c072841d02b2) (w 0xa84407821e8057 0x1a2c01540b78c02 0x4e430985af09f6 0x62c05b85e90706)) (q (w 0x23405280ad0c6a 0x173c342828d002e 0x176c35981d7070e 0x69c0e786010cd2) (w 0x5e06c83a90662 0xbe41f486e50a95 0xae11482d904ba 0x78421183e70ce2)))))) (q (q (q (q (q (w 0x11b4243848103be 0xdb415a82cf0692 0xe0c32383870ba2 0x19c415a87a4816f) (w 0x37c3bf875909fa 0x15405b808d0446 0x191c35981390842 0x150430b86070ba2)) (q (w 0x12ac22885b10662 0x1b7c1c183870d4e 0x36400b84d10752 0xf9c015866e816f) (w 0x77c0f084090846 0xd2423684870902 0x1541b682b5059e 0x173c30983830c86))) (q (q (w 0x10243d2402b870e 0xfb427e866f056a 0x88c2d7877f0eb2 0x4e402a802b011a) (w 0x176c2e786430d66 0xe0c05b86010c26 0x16c424984ab070e 0x5c22886df0d4e)) (q (w 0x3640d383a90662 0x147c3dc81c0802f 0x114424984ad02c6 0x144220402b886a) (w 0x1eb416c8670816f 0x30622085dd06e2 0xf042f58133017a 0x15942ce85010772)))) (q (q (q (w 0x16e206cc4a70b2e 0x3b43d085eb016e 0x3641c98269051e 0x12ac25e84c108b2) (w 0x1674280861f0752 0x82433840b7894e 0x1f84243842d08c6 0x12f4256851f01b3)) (q (w 0x2dc34a8457069e 0x106425385970d76 0x5f41d4866d0c8e 0xe9a05bc6070706) (w 0x3960778005014a 0x2341b682b507bd 0x166434580c30f26 0x202406f40ef894e))) (q (q (w 0xb4c1b6808d0446 0x18ac2f7824d0302 0x12f4260844b01de 0x7e41d4830f0956) (w 0x1064253859d0a02 0xd3c06c40ef8cda 0x1aec077869508ae 0x174409c84a70b2e)) (q (w 0x191c20c85dd070e 0x1acc0fc81a70cda 0x181c1c183a90662 0x12843b640b7816e) (w 0x2de26880b681b3 0x17ac05e87750181 0x16e2060c3b9078e 0x11042ee80510f42))))) (q (q (q (q (w 0x129c2ce85010266 0x16e404b830681df 0x17ac09f81410bba 0x1594060880b01de) (w 0x129c2ce85970a02 0xea432384190c3e 0xbba060c3870ba2 0xd8a01cc3430072)) (q (w 0x163427884e9071e 0xae40af858b0b22 0x1aec1ef83f5057a 0x16642cb868b0aca) (w 0x174433882d9094e 0x10b433686790c8e 0x121c244844b0812 0x1acc0eb81f908da))) (q (q (w 0xcc41a4832b08ea 0xea406083870c0e 0x38c18440c18706 0xaf415c802f01ce) (w 0x13241ef8111021a 0x15a43c3850b0d16 0x2f4098856d0ace 0xbe16c83bb09be)) (q (w 0x2de05b84d10181 0x2341b6874d0201 0x176c34483d11036 0x1dd418784ab0722) (w 0x17a41e58135017a 0xdbc1c385cf0752 0x30c1f486268183 0x7ac0f487870162)))) (q (q (q (w 0x10b4337847305b2 0x121c24584630812 0xd3c25e84ad0a3e 0xee4060845f08ae) (w 0x173c32186010752 0x36431340c1870e 0xb5416c82330cde 0x144220868f09f2)) (q (w 0x176c14287a10b6e 0xeec14e80bd0eea 0xa3a06cc601026a 0x12f4260826908b2) (w 0x38e1d484ab0726 0x1b1c034842d08e5 0x12f431884ad0382 0x170422b834f0f1e))) (q (q (w 0x1a630083a901c6 0xed409f83f70b81 0x30406c85e900d2 0x1a1432183a90c3a) (w 0xba034c3870b9e 0x19bc16c878708ca 0x176c33a8409085a 0xb643c340c1817a)) (q (w 0x11ac337840d01c7 0x112c060848908c6 0x2f425584bd079e 0x190c33485e90796) (w 0xdbc1c385cf0d0a 0x180435981f9034e 0xea405b80690662 0x189a060c3b9002e))))))))) (q (q (q (q (q (q (q (q (w 0xb643c380c31042 0x102421684630cde 0xd3c3f0878f090e 0xee4060845f08ae) (w 0x7e41c385cf0c86 0x1a419886010d66 0x30600b83a9016e 0x170425580e50725)) (q (w 0x118c071866e81cb 0x1f842438409085a 0x2f40728457069e 0x69c32185e90776) (w 0x180435981f9037a 0xbea071c3a90662 0x14fc02886270186 0xd141ac847d0b6e))) (q (q (w 0x30c14c823681cb 0x1440b981810c4e 0x44c08a85b703da 0x182433740e78282) (w 0x6c2077c2d505b2 0x5cc33786d9043a 0xa640728237081a 0x14431380ef0186)) (q (w 0x1e5c23e85b70a7e 0x190c1b780e707ae 0x180435981f9037a 0x200c2c340e58662) (w 0x103417985b70186 0x14fc33781410c4e 0x11ec23c846b07ae 0x12f426080e508c6)))) (q (q (q (w 0x1acc32184ab0726 0x4e41d483310c02 0x19a072c1a70bb6 0xbe415a83290e4e) (w 0xbcc02885850a92 0x50433785b705b2 0xf5c204842d08c6 0x115c1a787e1090e)) (q (w 0x30407180e50b82 0x69c19886b303f2 0x1a141c385cf00d2 0x19a430083a90c86) (w 0x19e1c18017016e 0xb642b4806f0121 0x7e4244842d0cde 0x1dd42ed828503ae))) (q (q (w 0xe1c2e780bd026a 0xee41e3833d0bd2 0xd2433483a9032a 0x1a6300861d0c86) (w 0x16dc04b8801060d 0x17a409f81410bb6 0x202c1c385cf01b2 0xea430e868500d2)) (q (w 0x5c05b864300ce 0xf1c01785e880d3 0x173c2ed832b0cea 0xbe216866f0812) (w 0xc4c18580750071 0x13e4263878a8073 0x30c037c0dd0d1e 0x10c16f82a10c4e))))) (q (q (q (q (w 0x1dc073834305de 0xe42db814500a2 0xb64342802f1016 0x1024216844b0cde) (w 0x11b409c8489090e 0x1acc2ed85cf03f2 0x1a40d38331070e 0x18041d4836f0c86)) (q (w 0xd2400b80b70cd2 0x18b2017c38300ce 0x125c015c6df0056 0x11d400b83a9005e) (w 0xb6406183f8802f 0x5c3ab402f82ee 0x110200bc0170d82 0x6aa01cc23309f2))) (q (q (w 0xdc2028c2a70b0e 0x160c16c8209098e 0x19e298856b0a5e 0x1a609c81570a45) (w 0x1a9c20284930f55 0x10c422886df0f12 0x2de269866c8123 0x17aa05ec4e10d29)) (q (w 0x5a060c5e709a6 0x134432b4017870a 0x5c071c65301b3 0x5c06c40e586ba) (w 0x211432640d986ba 0x8bc305821300a2 0x1712028c01706ba 0x107401780e78716)))) (q (q (q (w 0xd7400b864b0c16 0xe614c803881df 0x436061869701b9 0x4462eb828b10c1) (w 0x178a089c3310d65 0x43401c81390222 0x1934394825700aa 0x1944028861901de)) (q (w 0x18ec32b84d30532 0xd7430580e50c96 0xeec32f4039802e 0x1a3c3ca82fa80a3) (w 0x1e84030811881df 0x4ec41e85b3011a 0x3342a780ef0556 0x4fc2d280b1018e))) (q (q (w 0x5cc02885e30542 0x127420e82d90afe 0xa140db865702ae 0x15403485d710c6) (w 0x18841c585c50c16 0x17d4325863b0072 0x3be072835d002e 0x3bc32684290419)) (q (w 0x15403484a50cae 0x18841c585c50c16 0x192c31d80e50072 0x195a034c35d002e) (w 0x43632880ef89a6 0x1a600b835d00d2 0x1b540f280b100dd 0x1ca4326830505b2)))))) (q (q (q (q (q (w 0x175c26981390ca2 0x186412882630cae 0x12742e2805500d2 0x107401c86210716) (w 0x192c31d85f50c16 0xe6072835d002e 0x192c033c0670f51 0x5c1ae82c10c42)) (q (w 0x25c35087a880d3 0x193439486f104fa 0x1714061865700d2 0x10ec160838b0c42) (w 0xd7400b8213094a 0x1a61ae8017021a 0x171432b80c300cd 0x1934160838b0c42))) (q (q (w 0x5c1ae82550e0a 0x192c0348619021a 0x39401c835d002e 0xe61ae80170c76) (w 0x178a017c415005d 0x1714094805500a2 0x2144134838b07aa 0x193436a81c105b2)) (q (w 0x11a40f18341067a 0xd2424584810396 0x213c1d8885b0cae 0x17d422884310122) (w 0x39430580390c76 0x5c086801706ba 0x54c418405186ba 0x9dc34d821510c6)))) (q (q (q (w 0x1944296884f0d56 0x30c32b84d30f52 0x18641c586210b8a 0x36432988230fb6) (w 0x5c1ae803900a2 0xe406c88368073 0x70200bc35d002e 0x1c1c2f6403983f6)) (q (w 0x19c4208864680a3 0x125c1d4802a80cf 0x23c386402b88ea 0x1a628785110002) (w 0x44a00dc1590035 0x862037c1bf037a 0x23e0ab841d0576 0x129a061c4d10ce9))) (q (q (w 0xdfc06140d9889e 0x642061c65d0cf2 0x3961ff83fd008a 0x446246849104e9) (w 0x199a08ac4d30cc1 0x134c333411989a2 0x1922099c6610263 0x4d42d54157802e)) (q (w 0xd7430d41598276 0x5c2fc415f8c32 0x64615d83de82fb 0xf7a0cbc339090d) (w 0x1a2c0d5c4c50896 0x1d841ae87c88363 0xd441bc87c8836b 0xf6421283fc837f))))) (q (q (q (q (w 0x10b42f941cf8936 0x7b6268855683af 0x7ee311835d0c41 0x1952104c42507dd) (w 0x82e32b8017099e 0x37c058808d0aed 0x54420140dd81ba 0x134c2fe420d829a)) (q (w 0xe2c30042158c0e 0x11443bf421d8b7e 0x88e2688606843f 0x5440a6800d0fb1) (w 0xa5416b82f4829b 0x876111821c8467 0x129a11bc45b07e1 0x10cc16242578826))) (q (q (w 0x1c82134c1510296 0x8a20a8c1510296 0x52c006814f002a 0x23e04e808e802b) (w 0x13a0a7c4d30c0d 0xcdc175404f8276 0xa36269855684eb 0x100c1fe81e907b5)) (q (w 0xa3e00b868283d3 0xa3214ac6ab0d51 0x1f42153c6730012 0x74c19a405980b2) (w 0x1a12155c1b70392 0x148a15cc657070a 0xde432b42bd8272 0xb260658734858b)))) (q (q (q (w 0x135206cc05501b1 0xae41628667002e 0x1f9413b81aa8573 0xf6410441ab8d16) (w 0xb161a986da8413 0x57e1b3837f02bd 0x57e0af83850c31 0x13d2165c2dd05f1)) (q (w 0x12602480bf02ea 0x73c1ff804504e9 0x126c1c4842507b2 0x33c2518376808b) (w 0x13402584e282eb 0x1fbc0af861c839f 0x83c065824682bf 0x7ac1ed420f8946))) (q (q (w 0xf64213816284eb 0x9419382d082c7 0x9940e5885e804b 0x138a132c1ad0397) (w 0x1fda059c0b30172 0x13aa05cc4a105c6 0xb3e10382270476 0x63439b81eb0495)) (q (w 0x10ac00942d38942 0x114c17542d58886 0xce423880cb0026 0x2c2e983ff0496) (w 0x81c24c826f095e 0x6f60de84a107b2 0xfbc1f6832505a9 0x21c3a582210fae))))))) (q (q (q (q (q (q (w 0x9bc0de82cf014a 0x9cc256826b095e 0xf6425081b90932 0x13643e341bd840e) (w 0x75422a86ff04df 0x7040b585ff07da 0x6f400883d9031a 0xfb422a827484e7)) (q (w 0x92c12381c10442 0x44103808705a6 0xffc2e98339037a 0xb3e25083d904e6) (w 0x5ac1f681d50455 0xb0c255801283ab 0xc3c18086d28587 0xbac24c82c30962))) (q (q (w 0x70440a82d30196 0xffc19c82cf03aa 0x440de82730ba6 0x81c1ec84a10016) (w 0xb1c3eb8746837b 0x17ec341427382da 0x130419183ea8587 0xf6c36a84511096)) (q (w 0xffc02182e705a6 0x128405c818f0ba6 0xb3e1ec85ff040e 0xb3c2a7835d0ae5) (w 0x87c2fe42cf837a 0xb56301814b029e 0x1cdc23782eb0ba5 0x1f5c11586d5031a)))) (q (q (q (w 0xb3c001816d058e 0xaba167c20707b2 0xfbc01487d70172 0x81c1ec816b03aa) (w 0x93c1c641d5837a 0x63c2e9873304a2 0x81c1ec84a10172 0x93e26686348173)) (q (w 0x155c16cc55304e2 0x2e616781bd0172 0xb1c13982510719 0x81c1ec80b9014e) (w 0x9c42668600814f 0x29c05cc60705aa 0x17f4134814c814f 0x17dc125414d829e))) (q (q (w 0x81c1fd82eb0086 0xf643af877d0382 0x11a425080a7029a 0xae41278552829f) (w 0xaba127c18f02da 0x93a134c3ef0e1e 0x9a41b3845104e2 0x6f40a78403031e)) (q (w 0x1284053814d07b2 0x63c134855907d6 0x6f41ec814f0806 0x53e25080a7029a) (w 0x63c158816d04d1 0x6f41ec83ff07fa 0x93e25080a7029a 0x5b4139c28d0ae1))))) (q (q (q (q (w 0xb4c23842c784d2 0xb1c0c785d30086 0x5340de820707b2 0x53612784a1014e) (w 0x93c0a68383029d 0xb643b340a7814e 0xc3418a884b07fa 0xb1c0b6816b0562)) (q (w 0x81c24c81bd04d2 0x2e605c84a107b2 0x53625082e90fed 0x2414184690885) (w 0x1564166822b07da 0xa61ec82af0052 0x15c43b3845105b1 0xfac0b6828d061a))) (q (q (w 0x704366802907de 0xff4106818d03aa 0x6f410384a10806 0xf64053814d0172) (w 0x205425c84428053 0x1b340e08499031a 0x1f5c166822b0012 0xac40b683ef07da)) (q (w 0x6f410384a103aa 0xb841ec814d0172 0x53e053802905ca 0x1c0a581510f4d) (w 0x2e401482e1029e 0xa61ec80a7029a 0x5b400482cd046d 0x3b41e08124814f)))) (q (q (q (w 0x5ac144822a8173 0x12c418983da824b 0x53e1d984c2829b 0x54630686e30cc1) (w 0x108c21287570d81 0x88409040298052 0x9ca090c20702a6 0x171a0b5c0a10152)) (q (w 0x7562e281bd86ba 0x836305835d0c19 0x886329835d0cc5 0x11443fe81db043d) (w 0x14341b084dc83b7 0x4a210fc04b009a 0x50420d40eb81d6 0x93e1d887a0846f))) (q (q (w 0x6fa134c4a30e15 0x12340eb41bf8696 0xa3609e874083af 0x12141ff81df01c9) (w 0x3c01f86c481cb 0x3a415342af85d6 0xd7432542c781da 0xa2c08442cd8cb2)) (q (w 0xd442a642cf8762 0xbfc07242d38696 0x127c1fe816d02ce 0x108c3fe877f07b2) (w 0x5b61ac876281cb 0x147429e81cf0595 0x73e1af83610466 0x19941ae83850ca9)))))) (q (q (q (q (q (w 0x19941ae86548597 0xb2e1bf82ca85ab 0x6216cc41d0f6d 0x14b435585a10136) (w 0x6629785830a2e 0x7a204dc68b0e5d 0xe8c1c942db85d6 0x81c36440ed81da)) (q (w 0xb7e09c863885bb 0x134c18d42e1873a 0x11dc352832d07be 0x1a2c28b85470fd2) (w 0x13ec27e839b072e 0x107409c80df0c72 0xaec17080550576 0x133c33342e180aa))) (q (q (w 0xb8c131866485c7 0x654047861b07ba 0x1764170866685cf 0x1fac29e42e185ce) (w 0x11dc3528049065a 0x13f41cd868b0a8e 0x4e406f863909f6 0x12602a82bb083a)) (q (w 0x112c15d841d07bd 0x1242ec828b098a 0xba6047861b0cba 0xcb418c835f073d) (w 0x158423b86a506d2 0xec4174857b0a92 0x94431180490bb2 0xaec32e866505c2)))) (q (q (q (w 0x35c1c6808f0c36 0x10fa024c2f106ce 0xda41af832d0732 0x158402784770d4a) (w 0x15f42bd85010a92 0x12d41b442e18576 0x135c17082bb083a 0x17c00d42e98cba)) (q (w 0xd1c2ad84f70002 0x94431180b5089a 0xcc19685d905ce 0x1fa423b86a50272) (w 0x151c06f80db009e 0x158c2af85010a36 0xe3402a82bb083a 0x135c170808f0c36))) (q (q (w 0xd9c17880d70092 0x602482e90cba 0x23404c80310bb1 0x65417186650002) (w 0x61ee808f0c36 0x126200dc2010071 0x18c38a40338112 0x13410f807e8073)) (q (w 0xbb2024c13901be 0x1a9c367404f8676 0x9f434f821680bf 0xe841d6876080ff) (w 0x2d600086488113 0x36e1ec84230ef9 0x4f409480fb0c5d 0xe9438d40fb80e2))))) (q (q (q (q (w 0x6600c87c28253 0x48a076c3c101d9 0x90209ec127067e 0x57a10bc037006a) (w 0x5c32c421f8ede 0x2e00587e285c3 0x58c0eb81db0dbd 0xb8e0ed809082c7)) (q (w 0xb9e1c2837f03f5 0x213a174c4430f9d 0xbae01482c1063e 0x5bc185800305b5) (w 0x1e0c10486d303a6 0x5be21283d90936 0x12640e9c2390f09 0xc4c17481b90962))) (q (q (w 0xff401487e30616 0x126c21283ff031e 0x74c08e418f87b2 0xc2c17481b9029a) (w 0x126c20181e9031a 0x536014842507b2 0x6dc3e7832505d1 0xe240b7814d08e2)) (q (w 0x63c014842507b2 0xbe20a6c2e706fe 0x14542a28151106a 0x183420f80550fca) (w 0x12b401641518cc2 0x1408381090956 0x1f4c16883b10fba 0x9dc13e81c30bb2)))) (q (q (q (w 0x192415a802502a2 0x20cc10d40258c7a 0x4bc2ec86ab0762 0x67c38482bd0a2a) (w 0x1ffc0a981d1004e 0x15420f80250412 0xe24324863d013a 0x18342e381f7070a)) (q (w 0x5341c580170cc2 0x57c21283d906fe 0xbaa012c2e70052 0x1144048830306d6) (w 0x9e014842507b2 0x195a016c4cf0bd5 0x133c38f4107899e 0x9c0a8c2cb029b))) (q (q (w 0xb9c41782e7004a 0x9e41782e6804b 0x5be26b80170c51 0x6c20c6c3b10989) (w 0x37c31c84fb072a 0x67e1bf8622831f 0x67a0d8c21304b1 0x5bc311419f86ba)) (q (w 0x67c310862506f6 0x67e1bf863c82df 0x7dc415851505b1 0x3ba0cfc19f00aa) (w 0x5c0af819f013a 0x8320cfc0b70712 0x7520cfc19f06fe 0x940cf81b986fe)))))))) (q (q (q (q (q (q (q (w 0x135c165838b004e 0x175c1ae85d8833f 0x9441bf82630387 0x5bc0138025033e) (w 0x3720cfc4d70596 0x48428c84ff0272 0x21c041870100a6 0xf4c3a880af0dee)) (q (w 0x1dac3ad81c907aa 0x1ba40bf86cf044e 0x9c4204820701e6 0x9441bf81d5041a) (w 0x1c9430740538716 0x1b540f2859301a6 0x944103837f00a6 0x3cc1c4838b0936))) (q (q (w 0x1924047863c80a7 0x20e106865903aa 0x3bc05b808f0c81 0x14c3aa815f028e) (w 0x9c10a8025033e 0xb2c1c4816f0716 0x1a02013c38509ae 0xd743304053899e)) (q (w 0x9c1c2865106fe 0x21e26b82ca804f 0x57a057c4cf0595 0x82c32440b784e2) (w 0x191c04785d081a7 0x20a06ec6170cda 0x9a077c15f002e 0x133c06e41218e52)))) (q (q (q (w 0x9406980ef0596 0x9c40af83850716 0x48412980270852 0x96173837f0712) (w 0x9e32280170c79 0x214a06ec35d0ccd 0x11c41ed87770616 0xdfc06e40ef87b2)) (q (w 0x4860c2881481bb 0xe2c0a3c3850371 0x126c23780ee82df 0x3be2128025045e) (w 0xa9a0cfc2e10cd5 0xebc0fe83a3001e 0x2d605a86588393 0xb1c080806106b5))) (q (q (w 0x5c0a841018006 0x18f20e8c37f0c92 0x18341c482e3016a 0xb2c00b837f02de) (w 0x126c21486b7029a 0x134c38f414d82be 0xd740a6837f0cc2 0x9a0a6c38503a2)) (q (w 0x20e2013c4b30712 0x8c411a85e50522 0xdfc01341d1853e 0x74e00b8114804f) (w 0x76427d80690291 0x27409c807f052a 0x1d841e082ae80d3 0xa1440e84570eda))))) (q (q (q (q (w 0x70c1d8813f0e86 0x2c405f81d300d2 0xa643d486cb0192 0xe143248083016a) (w 0x126c1f9829f0bca 0x5c2fc802705e2 0x940a6816f01ae 0x1984090828480d3)) (q (w 0x1f340e181ab082e 0xda413b869b072a 0x27415d87e5085e 0x126c1c286490106) (w 0x19642fc802705e2 0x5bc06b814d002e 0x1a4296855d0d56 0x2c10840698e3e))) (q (q (w 0x130408e81e904ce 0xcf40da84ab0dbe 0x9411783d1008a 0x84c034842507b2) (w 0x1792005c49b029a 0x9d40968693053e 0x10c3e0803f0a42 0x7a413b87e30d22)) (q (w 0x12ac36f80330982 0xf64012822f036a 0x1a438f8649084a 0x5bc0a68213002e) (w 0x74201fc00b0936 0x10e19d83390f3a 0xff40b9834103a1 0x148434980430e5a)))) (q (q (q (w 0xcc26082770d22 0xf64012822f0936 0x84c00b8649084a 0x962022c16f029a) (w 0x70423783ff030a 0x2c01f8045095a 0x1e142fc8025045e 0x1c7c21283d908ba)) (q (w 0x534109801700d2 0x2e24d816f01ae 0x116c3e781630229 0x17e422e871f0016) (w 0x84c00b842507b2 0x1a401382f1029a 0xf643b887828017 0x684077403f884a))) (q (q (w 0x1a4c021872d07fa 0x126c0a986ed0a42 0x192421283d9004a 0x5bc0a68213002e) (w 0x9b409e85e48087 0x14cc08e829f0422 0x14001856301aa 0x82415a82d106d2)) (q (w 0xfc25b80330086 0x76c04483cd0e3e 0x2c1ca83ad07aa 0x126c324809d0f0a) (w 0x84c00b8025045e 0xbc40b780d7029a 0xe1403483d9004e 0x57a002c15106fe)))))) (q (q (q (q (q (w 0x5c099400b84aa 0xdfc1ae863c804b 0x9e1c483850c76 0x86200dc01b0039) (w 0x57a019c2bf02ba 0x7402d403f888e 0x2ac0af40438102 0x183400b8610808b)) (q (w 0x57a034c32f06fe 0x5fc0af407f88c2 0xf240df83d68157 0x3cc4318141078a) (w 0xa1c0af40bf82ae 0x3be0b0815e81ab 0x57a08ec22502bd 0x5a40af41218452))) (q (q (w 0x4f6124815e825b 0x57a0a4c22702bd 0x8ac0af414d84a2 0x2a6054815e82a3) (w 0x57a050c0a102bd 0x2b40af40a5814a 0x5760b2815e815b 0x57a0b0c24d02bd)) (q (w 0xa0c0af4163840e 0x59e0b3815e82cb 0x96a0b4c21304bd 0xa2c0af416f8426) (w 0x686144815e82ff 0x57a0dfc6e902bd 0xa040af41d18dfe 0x766377815e83a7)))) (q (q (q (w 0x57a0f4c73b02bd 0x1be40af41cd839a 0x7f636a815e83ef 0x57a103c27b02bd) (w 0x1d1c0af41e583ca 0x22e045815e8413 0x57a105c5f102bd 0x1d740af420d8b5a)) (q (w 0x86e222815e8423 0x57a112c77902bd 0x1d4c0af42278d86 0x8ae380815e8453) (w 0x57a118c6d102bd 0x2540af42358dae 0x216042815e812b 0x57a0d3c1a702bd))) (q (q (w 0x15440af42398e92 0x9363a5815e8493 0x57a128c80502bd 0x15540af42558dd6) (w 0x96e31f815e84b3 0x57a12fc6a302bd 0x208c0af4263903e 0x60e0c1815e84cf)) (q (w 0x57a018c03102bd 0x84c428426d8b76 0x9c63d7815e8427 0x57a037c06f02bd) (w 0x540af41138226 0x29e053815e802b 0x57a092c12502bd 0xa40af416b82d6))))) (q (q (q (q (w 0x396072815e8053 0x57a13ac2cf02bd 0x17c0af427b85ba 0x36e06d815e80bf) (w 0x57e32980050c99 0xe540c886b10c65 0xa0625f84c10896 0x57e0af835d0cb5)) (q (w 0x50c0ef81e70101 0x162432141e783a6 0xa1e11186008507 0x9ca144c13f07ed) (w 0x1244090428b81d2 0x10e1ac80428523 0x9fc2ec818d0cc9 0x198a0c6c27704fa))) (q (q (w 0xa7e08c827f8716 0x7f2153c0170231 0x5c33142af9092 0xaf604e8306856b) (w 0x42603080a90211 0x12215fc17f0989 0xeb435640498132 0xb3e1df85c0858f)) (q (w 0x199a08ac7d50229 0xa040e142d18532 0x12940af840d0fba 0x123408a4281800a) (w 0x5c32486670502 0x75208ac00b070a 0xe1416681150716 0xa0608c8662822b)))) (q (q (q (w 0x73a08ac115002e 0x37c319804d0736 0x140435d85490ac2 0x10342be85750af6) (w 0x6ba0e7c0990576 0x198428f843b1082 0x1cbc098844b02a6 0x192420681cf0322)) (q (w 0x1400583850cb6 0xa0409c85f90cba 0x19642ec85c703fa 0x5fc0b280170bf2) (w 0x45600b829f022a 0x4c600b83850cc5 0xb1440e83c10ec1 0x16d428f814108fe))) (q (q (w 0x3240bd82bd04c2 0x6ac29684fb02f2 0x179401985f90cba 0xaec10c815b052e) (w 0x1762019c09d081a 0xe541d883690d5e 0xaec04e82d10066 0x10ec0ea80170c92)) (q (w 0x140af80250716 0x45409882cd0442 0x57a012c0170232 0x75405a8005005e) (w 0x9403481310442 0xcc00b827e8067 0x96401f86348067 0x58c30086b503a6))))))) (q (q (q (q (q (q (w 0x82a064c1610c9e 0x326064880f0152 0x1efa08ac2650485 0x4c6068818b0546) (w 0x6420adc25b00d1 0x124c25f415f881a 0x5e6228843107da 0x6c416683890459)) (q (w 0x660ca822f0032 0x2440448349055d 0x17e422881790862 0xcc1c4863c82f3) (w 0x196c00c817902f7 0x129413f85c7000a 0xcc31e4179832a 0xce25284310872))) (q (q (w 0x1dca0bdc4a502f5 0xabc15586bd0ed2 0x22400c81790692 0x5ec22880910752) (w 0x9fc2e385f90532 0x196c0ca8033094a 0x16d200cc667000a 0x149c27f82bd063a)) (q (w 0x1924133818d0d22 0xbc401284510056 0xcc00c8069004e 0x66252827f0b8e) (w 0x1a1c2ec84fb0fe1 0x24402a82770762 0x274041863d109e 0x2dc1c286490712)))) (q (q (q (w 0x1a4252827f0b8e 0x9600c86230582 0x10e431e83850169 0xb0403480250862) (w 0x9fc2e380190c46 0x1a200cc133094a 0x39c329402582ce 0x49c0368824804f)) (q (w 0x60408a402b8256 0x82c01f801f03fa 0xce0ae816102c6 0x16ca000c0010c79) (w 0x1c72041c5b506ba 0xe041c3808989a2 0xe2c1c083870442 0x2de24e82068123))) (q (q (w 0x45609a80910fe9 0x45608a84d10bd5 0xa8c2ac80cd0c29 0x894051836d0522) (w 0x58c1d58045002a 0x128c08a808901e6 0x3e41a887d0802b 0xdc11b8123001e)) (q (w 0x1b424680ed047e 0x49e1ab82d28147 0x2d409380590001 0x3fa000c6490cb2) (w 0x16603081e90236 0x135205ac0370fa1 0x5d2044c0890306 0x4f4150812d104e))))) (q (q (q (q (w 0x33c1e2808b10ae 0x58c08a80150112 0xd5c0e48100802b 0x740b6834b06a2) (w 0x7603880a900c2 0x203c13983890085 0x3340c081df003a 0x1ea021c071018e)) (q (w 0x2a41048061041a 0x3b440788190192 0x10c121848d093a 0x10e0b182a300e2) (w 0x6d202cc0a900b1 0x16418a830d0622 0x33c0b1822503a6 0x45a02cc0c7019a))) (q (q (w 0x3f4160804100b6 0xe24002849d03a2 0x854300880d06b2 0x10c02c80070296) (w 0x177a020c163019a 0x1792021c5bf026a 0x1784068805986ba 0x89409a85e304b2)) (q (w 0x24402181d302c6 0x94406881bc80b7 0x3cc02d80270292 0x10c0e98163044a) (w 0x24409780150082 0x17a409a85ce804f 0x34402c85e28087 0x52412c85e1008a)))) (q (q (q (w 0x10c09a81630156 0x24400a812f0082 0x5fc01682ca80b3 0x104021813500b2) (w 0xb60488015025e 0x166079826d015d 0x20202dc3590ea9 0x8a4013805b03c2)) (q (w 0x164001803b006a 0x10401685d10086 0x9e0978091002a 0xe2435d84670b85) (w 0x7d40b981990a26 0x17240348243081e 0x82410582a102a6 0x9442c781f703b2))) (q (q (w 0x33c06680c70b8e 0x127409b85cb0b7a 0x8742e785a9000a 0x54079809102c6) (w 0xd74069402d804e 0x16dc06785b5070a 0x9c016813b02b2 0xd742da4027802a)) (q (w 0x2dc02285b306fe 0x9c00a813b0b6e 0x2dc02281b8805b 0x54048802d0b9e) (w 0x1e0437a402d804e 0x7442e683590102 0x74c01b803d030e 0x91c0f280a904a2)))))) (q (q (q (q (w 0x173c2e8849d016e 0x2440978163043a 0xb4013801501e6 0x18c15080c0806b) (w 0xf40c3820500f2 0x2a40978273006e 0xde0e981d10142 0x64c115875b0169)) (q (w 0xdc1ac82c10f02 0x91c0f281d303a2 0x127403f80b710ae 0x9c0978163000a) (w 0xde01a8135005a 0x85c22f80650fa1 0x1b401c82a1051a 0x170201dc3590c02))) (q (q (w 0x64c076862f00ca 0x90411b80c9091a 0xec1ac813d049a 0x4b412c8634807b) (w 0x10615182a103a6 0xee300803b007a 0x18d201ec6010081 0x64c3c68717003a)) (q (w 0xf412682410192 0x97a00ec03b02d6 0x90410b80a303ce 0x1bd408e403b827a) (w 0x74c11880570a56 0x206401d82a30542 0x74001806d0172 0x4d401b85e90c02)))) (q (q (q (w 0x54013802d006a 0x173a001c12f02c6 0x15ba00ac5db0272 0x7604887f50006) (w 0xc00e81470029 0xe140e140278122 0x54013813906fe 0xe0488003003a)) (q (w 0xc0a6856f0029 0x53400a87f50122 0x173a00ec0910006 0xc0a680278fea) (w 0x116415f402d8122 0x743ab80358762 0x16dc40c83d6806f 0x4bc1e283c9006e))) (w 0xec4016813b029a 0x1bc003003a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2542581714417595250746558422884038417156743193),(1,101167351103521),(2,2040039),(4,119860593524869),(5,136901614182452),(7,119860593524871),(9,119860593524883),(10,1116978479696379937),(11,2072663),(12,139104932773974),(13,596749969941091719748711989381),(14,100615783350305),(18,125905154768936),(19,16644243480),(20,127008962437172),(21,41210571034729980558852987841370161272),(22,100608803872792),(23,3800421132487614603289),(24,9335079414381587628084),(25,76473634712961211813634100),(26,1139543208487002164),(27,76472491014830840642699297),(28,72845455256526777952116878),(31,846777896961876020),(33,1116979579208007713),(34,117108525670452),(36,484608615584889532387473642854987707162649),(39,126457260597391),(40,103366442377268),(41,16107151472),(47,76473450412164107767971892),(51,1035937873914699881),(52,1376296),(55,1139543211641364532),(65,117661972430864),(66,139102919041076),(67,16913473649),(71,3726625148993387438105),(72,153),(73,10330559504839942021139),(74,1139543212245098548),(77,15385052987366054633508),(79,702630816807034901),(80,86321663205428),(82,117107988783156),(83,76473007717344430653481012),(86,117107988668468),(89,1787946096174227460),(90,62870304553144697360580743),(94,131956026753228),(95,9335007351839747350612),(97,876630),(98,5497674726697110544406),(106,103915459944500),(108,36573843294895179055702036),(109,1085494519158644788),(110,16711139413),(113,16644735060),(114,4888650045273899197649841059971124),(115,136903425425432),(117,67102393593621030745907342),(119,95119098552372),(120,544759510679549850211432243333),(122,93391733318650081631698956),(125,4888610422728648514998616997470353),(131,14228103252),(132,66497856775238581174181940),(134,16107864148),(136,9113547359708362563741),(137,9335137989765186732084),(138,10604191777),(140,14362288214),(142,846777896962129972),(144,828760198978109492),(146,9335083923479846879284),(148,66196547783641049131622548),(152,7932924208295196221575),(166,136901614297140),(167,9335178530960543686844),(168,846774597487591476),(171,139102583947348),(173,1031427681042202664),(174,92919806599220),(175,13134568225872584286281),(176,101717107875892),(177,12282388532),(178,139100906020916),(180,1116994423688986677),(181,1080950232232017972),(182,8892118861433455886476),(183,1116994424628510773),(184,1026915284316102788),(186,999917328065290399),(190,16980295843),(191,139100905775156),(199,42040648717225507679179721829435736072),(203,8892393607403165769904),(205,1126035162209747122),(206,89464347903039054343880729),(207,125358687879268),(208,139100905906228),(211,139102516387892),(213,8458391268877382425687335111139353),(218,981902380739707084),(223,846777897297674292),(224,102266259734690),(226,7220844859465535402885146231734321),(227,37480832969667857997201445),(229,105016045478050),(230,1139511872674177076),(231,7241082702925541322193140550180889),(233,851275997957562420),(234,117661972496408),(235,76473819441644812828483746),(237,76473450461726246140805320),(242,9076626847213594787892),(246,80273342496889),(253,117661972742198),(254,1139514621251829812),(259,9076626847211917049908),(263,968375087236694163),(264,74960337548573631176671284),(265,860291444220592181),(266,1966243),(269,1139542110049198132),(271,76473782548131926531915828),(272,136353804877944),(273,1335417),(275,139104999415860),(281,108210962388052655999623236),(282,828762947757178932),(283,932349587141869713),(284,626473526762809309505466318900),(292,1139500876215517236),(295,1139543211775336593),(298,1040432130579152948),(299,206716307038249),(301,1031427681043161140),(305,611612505554079163135789662260),(308,7932955736241568268447),(311,16913465584),(312,8597029512946474188852),(314,9334773163559008436276),(316,14906356378520221237268),(317,7932928714642998607924),(319,117658012811350),(320,16644751446),(321,693321382779867144933582512148),(322,9335137989765186732189),(323,2031779),(324,1085489569745592477),(325,8855153314043402436740),(326,549700692145365843257385468049),(327,136347764326487),(330,229253879078941),(335,14362550358),(336,860288145685758111),(339,16980295801),(343,5132046388157991753927013124292660),(344,896305396087570564),(345,15436906723),(346,139104865665144),(348,1032276),(350,10330559527381406785553),(351,1139540462862049332),(353,16913465468),(355,139104395829436),(356,968374535333118078),(357,16913473660),(359,9150589481488167305336),(362,138552828133500),(367,27808430103889720899698696),(379,12101960372664677203976),(390,923326993851793540),(392,932334193106534532),(394,986377388634980484),(395,1261048029516054545),(400,1085498367650930864),(422,72845418376549429549342860),(434,1026913082473914473),(475,1139543210634739869),(484,1139531116677685405),(500,1130507972356915350),(512,1071984270166769830),(517,1035953267077488745),(524,1026930674659958889),(543,33853834064321745236099088),(548,4464575992129231691817),(559,1117015316825890936),(569,131407076245678),(571,99135643833552435346219033),(575,1085489570752225425),(618,2064505),(626,227053312335910),(627,222652312633348),(630,1878060425221546052),(631,136355549012088),(639,3514649),(640,3547417),(641,3416349),(642,32039854985043497118449708),(651,3481897),(654,1783483732595425356),(655,1085469776657326242),(660,262466865186095392525568417819),(675,3481929),(681,1134987379439861884),(683,80273342496894),(686,3416405),(697,963850593599782998),(714,657604719426961424),(721,71636566447463096423882820),(728,139104060407987),(736,1117012568181407864),(746,1026930674659663941),(770,1116994424628510761),(791,72845455265533977341075596),(793,102762421323924269040902169),(794,1116972980930379896),(795,1265562078530797588),(796,27808430103891370167140360),(827,89464347903039054343864345),(829,8892393615649570152624),(831,1130533264211607716),(835,229252201357332),(837,3416421),(841,3383607),(842,119860593524862),(844,1139547059999326328),(846,139104798736604),(851,1139543212245614780),(855,187472437223453),(860,3088725),(861,3383655),(863,139102919516314),(864,16644964472),(878,9150485859658302169097),(879,1139548160853319900),(880,1139545960823349426),(883,4503148070659668846165739286274198),(889,1261083214357930004),(890,1026918033095172228),(893,38386530966984125631946777),(897,8523220018653901873302),(917,12819210398),(920,9150553435095270719608),(924,2924825),(926,5131994375935777747448446611333268),(927,1139548160853319868),(930,16644022392),(935,9335137999664482746569),(939,1966201),(947,8892407130847169839230),(948,1139543212245352635),(957,170427993546777),(960,1121531563320582328),(968,27808430103891370167156756),(973,7637807826662960914582),(977,9335137996365948010660),(985,1261023840260243476),(986,72845344589573134576918664),(989,9150634525732254580777),(990,27918278760),(991,7932955736241568268438),(994,138552693104724),(997,626464157218677831915835392145),(998,139103456428220),(1001,954875284611965077),(1007,954875284611965093),(1008,1139543212446818480),(1010,1878047777884643353),(1017,1139543212245459120),(1020,1107989974287311011),(1027,1035920281728655465),(1029,1085489570752618656),(1031,9150409306713055330424),(1032,9150287705672744869909),(1033,702645113209921557),(1034,74357830281905344559308966),(1035,1117014217448464504),(1038,1085488470368190623),(1044,138555109138552),(1046,16913465464),(1053,13489913976),(1057,9335137999113988718718),(1060,8892393620597372477615),(1062,154485410668564),(1066,1139543212245672124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714885,get4 s2714885 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714885 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x16dc11080450f95 0xc0a680370eae 0x6dc1d8802d0276 0x88201bc01d006a) (w 0x116c0a7403b8eae 0x1e6c0c580bd07d2 0xec02281290e7a 0xa8406683b102fe)) (q (w 0x48c07c80008077 0x2fc03683c106ba 0xc40d38083051a 0xa8403480cd0076) (w 0x40c011828a8003 0x5fc0b582750422 0x4c437340238762 0x8c0668001078a))) (q (q (w 0xf140ba400182c6 0x6d4009800f0562 0x12ac22b81a70012 0x411382bf103a) (w 0x584048812f006e 0xb409d8003029a 0x93a000c01d0762 0x5c2ca85f9078a)) (q (w 0x44003800d042a 0xb409d801d0002 0xa3406a81088003 0x2d431a40238056) (w 0x19431781d30212 0x8dc40b802308be 0x8e1ac81630496 0xd3408f88170209)))) (q (q (q (w 0x74c03182010072 0xc61ac82a30542 0x444032862f0381 0x1b4011845f0072) (w 0x42431a880f0056 0x117a011c03106b2 0x3ec038816d00ca 0x6a015c35903a6)) (q (w 0x8dc039880f01d6 0xd641d7881708be 0x3a405081028037 0xc4015801b0046) (w 0x53409784d50b6e 0xb409d801d0006 0xc0a682870002 0xc0a6800104de))) (q (q (w 0x408a80428003 0x60488003029a 0x14412a82390335 0x6fc077825b02c6) (w 0x1344164400382c2 0x128c01f80030037 0x6a001c16302c2 0x1fe200dc4a30066)) (q (w 0x79200ec1bb054a 0x59400e81fd0036 0xa9c0b084a30006 0x6e1aa874e8007) (w 0x201a00ec0d90c8d 0x1f32011c3650052 0x101a015c6e10742 0x11a417283770476))))) (q (q (q (q (w 0x72016c4a30786 0xc61d8881306fa 0xc2019c0d7098a 0x3c437a403181ae) (w 0x23440984890422 0xb421e801d08da 0x17c3e6837d0226 0xcc228803100de)) (q (w 0x8c32b86950692 0x35c00084d10446 0xac1bc8069094a 0x42c00182a70946) (w 0x17a001c2c702c6 0x314138402384ba 0x147c0eb84890816 0xc31580bb0046))) (q (q (w 0x44c260846d092a 0x1164303834900de 0x35c35384a5098a 0xdfc3004003826a) (w 0x8e2a9817d03da 0x15ca015c0170aa5 0x1702015c02b06f2 0xc540da81ed06fe)) (q (w 0xac0118311061a 0xb600b80188057 0xafa011c0110045 0x12ec15740318762) (w 0xde0ff80688067 0x1a201cc0ef00d1 0x10d4034403b886e 0x1062168068807b)))) (q (q (q (w 0x1a2022c25300d1 0x7e403440518406 0x1660d1806880af 0x1a202dc15d00d1) (w 0x694034405f82c2 0x18e0c0806880c3 0x1a2032c18500d1 0x6a4034406d8312)) (q (w 0x1e60c3806880e3 0x1a2005c00b00d1 0x6b4034407b835e 0x1a60d9806880ff) (w 0x5a2041c19502e1 0x133c0154089832a 0x1c4107802b8aae 0x15c0e040218042))) (q (q (w 0xf0c1674037806e 0x115c35f85c080e3 0x22e267848b0d06 0x4c00780090055) (w 0x16dc028848a8013 0x4e01682ca801f 0x8d201dc03b0951 0x72c03d4091804a)) (q (w 0xccc0cb407b8486 0x28e33d83768143 0x8e003800d0045 0x57c1f18233038d) (w 0x28605080a28153 0x28e02080651029 0x2ae1d683a10011 0xfac3d187e10fbd)))))) (q (q (q (q (q (w 0x1b7c1358493006e 0x114425980230d4e 0x19c25340af807a 0x27c343859903b6) (w 0xdc3b4816504ee 0xec405583490916 0x195c2598023015e 0x1d5c01e845109a2)) (q (w 0xde00b811906fa 0x1744409809d0061 0xf5c1e285ea80cf 0x19c06c812f026a) (w 0x1a541a783810ba2 0x191c21080170232 0x19c06c409f89a2 0x202c1c0812f0ba2))) (q (q (w 0x1b7c255809f0786 0x108422880170232 0x36205ac4d10c8e 0xe042e880670272) (w 0x46405a83b10bba 0x191c2108451002e 0x1d5c268865709a2 0x5c08c837d006e)) (q (w 0x17742258030806f 0x1a2c0d5804902be 0x129c2ce85990a02 0x1742024c4d10ce2) (w 0x46402480678702 0x462024c4d1002e 0x18ca05ac0170702 0x2d42e884a70d72)))) (q (q (q (w 0x13441ca83b10bba 0x27c1a48848816f 0x112c34e85b10dc2 0x44c2cc868b02be) (w 0x1243dd844904ae 0x129433882b3016e 0x175433684b30046 0x12626886470832)) (q (w 0x122204fc1ab0f79 0x15c20084830b46 0x2de020806508d6 0x2dc089809f00cd) (w 0x46426884b30046 0x2144214067802e 0x4e400e409f8062 0x23c04f85dd1026))) (q (q (w 0x134432380b50ba2 0x5140bf8002803b 0x44c03b80750bd6 0xd0c1c085d1011e) (w 0xd2423482e51016 0x8c033801d0786 0x191c00b81190966 0x13b43de400389a2)) (q (w 0x7602084810896 0x1744409805505bd 0x1d9c1a4801d0702 0xec41d080ab0bba) (w 0x1240018395075a 0x46432385d50832 0xdf4268866d002e 0x13443ab8657006e))))) (q (q (q (q (w 0x1e8a001c0170232 0xde4001401d90aa 0xe26a80170232 0x9ea011c039037d) (w 0xde02f807901a2 0x8e02f81a10045 0x44003800d0055 0x8f40e5807e800f)) (q (w 0x15c0328068801b 0x11cc19040118082 0x914031806100b2 0xea01cc4a30f7e) (w 0xde43294045808a 0x2202cc37f0093 0xf1409f82891016 0x37c3f284fa8013))) (q (q (w 0x9dc25580090086 0x23c33486a70dbe 0x2741be864300aa 0x10c37940618b9e) (w 0x1441e280710f6a 0xaf42db824f0286 0xa12033c5cf013a 0x1f34337849f0146)) (q (w 0x1f940d58277081a 0x19a415d806709f6 0x1841be8643015e 0x18600383670b9e) (w 0xdfc02c839509de 0xdfc342837f1052 0x1cac10940598702 0x1bec313824500d3)))) (q (q (q (w 0xdcc1ba85b10ca6 0x1c422b82c706f2 0x1d61e285e90d0a 0x54269867d0112) (w 0x1de2e7882d0d0a 0xdd401c806d0495 0xf0c2e7807502de 0x1a422b85b10d3a)) (q (w 0x1dc1e28071058e 0x1a1441684d30cfa 0xa5427d4039802a 0xde41be86530506) (w 0x176c2e78097002a 0x3d2034c37f00b2 0x77403e827900ba 0x17613e810f00d6))) (q (q (w 0x10433781cf0151 0x174070808b0812 0x11d414e83bd055a 0x16042a285090a6e) (w 0x1441ac80470576 0x24c27382bd0b6e 0x2cc28e832b0096 0x13ec3d980df009a)) (q (w 0x19d404b827d0fca 0x17a405985a709b6 0x37c2db804d08fe 0x13ec33487b3057a) (w 0xe7434187e5015e 0x194c32183970736 0x11d4034837906fa 0x173c04b801504fa))))))) (q (q (q (q (q (q (w 0xdfc02c80390bb6 0x1a141bf84ef072a 0x5d201cc38106fe 0x1c0e04041809e) (w 0x13600381fc8097 0x8e2027c007043d 0x1c1504059800e 0x1a6003828480bb)) (q (w 0xca035c0070225 0x1c0064033800e 0x1e003807a801b 0x13ec1a482bd001d) (w 0x194c05787e50d32 0x190c2e7845106f2 0x9f441686c1007a 0x1abc319400f8bb6))) (q (q (w 0x19a402485cf0c86 0x3e01c85db001e 0x20b41d88379015d 0x19a024c00f0d82) (w 0x194c04e82bb0c6e 0x20b42e7803906f2 0x1b0400780490cd2 0x2134141400f8c86)) (q (w 0x176c00a809704fa 0x194a007c5cf001e 0xec4360837900c2 0x3e1be882d001e) (w 0x3a01cc0410255 0xe2007c37f0702 0xa3c3314039819e 0x4a020c745001e)))) (q (q (q (w 0x9fc2e34013801e 0x4e00980408093 0x112030c0190cc9 0xbc3234045893a) (w 0x133c030402f8ce2 0x3c333800f0082 0x1b7c24987a2801f 0x41c1c2804080cf)) (q (w 0xd7400740138026 0x22007c0030026 0xf400e40098792 0x761e280388027) (w 0x2aa01cc05d04d1 0xf4033404180e6 0xad2033c00f004a 0x1ce001868306f2))) (q (q (w 0x5943b440758596 0x2c01d4077801e 0xb403a403b801e 0x1ce267837900e6) (w 0x1d6200834505ed 0x1cc03cc0030d09 0xd740304073870a 0x38c03980e680c3)) (q (w 0x3c08e407b80e6 0x1fe007812080fb 0x292044c00f02a1 0x3c056408b801e) (w 0x24e0078162811f 0x68204bc00f02fd 0x3c0e6409d801e 0x136007804c813f))))) (q (q (q (q (w 0x13a052c00f03c9 0x3c10d404f801e 0x2be0078226815b 0x25201fc00f007d) (w 0x3c0424095801e 0x1660078058810b 0x81a059c00f0491 0x3c13140b5801e)) (q (w 0x1be007806e8173 0x29a035c00f00d5 0x3c09240a7801e 0xa60078028817b) (w 0x36a05fc00f01c9 0x3c0a640c1801e 0xce0078032818b 0x92005c00f0015))) (q (q (w 0x3c0184025801e 0xd600780348063 0x202dc00f00b5 0x3c02f4001801e) (w 0x31e007815a80bf 0x8a048c00f0121 0x3c01b4023801e 0xd741c0829e801f)) (q (w 0xdfc013403780f6 0x9e039803703aa 0xc01bc37f0cf9 0x3260bb84e480f7) (w 0x30405f846b0095 0xd2401940bf80e6 0x9403380130156 0x133c1bf82c3007a)))) (q (q (q (w 0x12a009c37f00f2 0x6c3f9809f03c6 0x32427c401b80ee 0x204400a801b0506) (w 0xc3298683012a 0x35c1bf860500e6 0x1dc05f401b8532 0xc337868308a2)) (q (w 0xdfc03c837f0036 0x1e40138013099e 0xb4110401386fe 0xea00dc07305aa) (w 0x94039800b0172 0x133c00d400b807a 0x1a1200dc0130006 0x199a019c83b0016))) (q (q (w 0x20ec3428005005e 0x4c001801b0066 0xe240054005804e 0x4e002807a8017) (w 0x1984039835d0ca1 0x189a002c0050026 0x7ec002837f0006 0x134c002c00500e6)) (q (w 0x6e16586828027 0x1a12013c0610441 0xdfc009c0030026 0xce26b8060805f) (w 0x4c017802d010d 0x18c0034005800a 0x1e8c026848f0027 0x1cc3288655007a)))))) (q (q (q (q (q (w 0x31c02f80250126 0x4c026402d800a 0x24c33e8683007a 0x14063805f004a) (w 0x142518003008a 0x9e00180268027 0x4e039802d0026 0x14a016c0030e8a)) (q (w 0x2e009802d0016 0x90c398801f0019 0x1a0c0268063014a 0x31c01280930006) (w 0x14251805f0122 0x14022800b09ae 0x4e03980e2801b 0x1f14039800d02ad))) (q (q (w 0x9a00fc00b00e6 0x3600f800d00e6 0x2e00684d70015 0x4c06284a30f01) (w 0x36039810d000a 0x282009c05d0039 0x128c35380ab0692 0x92a00ec451000a)) (q (w 0x7ac23680a70e62 0x1ac24984ab015a 0x128c04986df0d4e 0xadc294401f800a) (w 0x2ac1b480f70656 0x121c154801f072a 0x7cc0fa85b706b2 0xdbc06181ef03e2)))) (q (q (q (w 0x140c32185db08a2 0x204414184fb0aba 0x341c085cf012a 0x2c002800106fa) (w 0x963e9867e803f 0x54c163873f0112 0x7c156867704ee 0x11440498073053a)) (q (w 0xa43378643082a 0x13fc29c84fd0a2e 0x173c04a88110506 0x41be800d0702) (w 0x4a00fc00b000a 0x742db809d0282 0x2c01481ef03ea 0x92009c005019e))) (q (q (w 0x27405e804f058e 0x5cc0a98039036e 0x17a4009819d0cee 0x105427e8517003e) (w 0x1dc2e786430506 0x11441c0837d1022 0x19f43378683012a 0xa404980730006)) (q (w 0x2c00680050002 0x133c03c84d300f2 0x2e1bf80030d0a 0xa04039835d01c5) (w 0x1e04328400d8016 0x34062849d00e6 0x133c0304013800a 0x134c006800b0026))))) (q (q (q (q (w 0x12743c086808027 0x340098005018a 0x1cc0098656800b 0x4c01980048027) (w 0x1fa002c00b001a 0x2d2005c08f00b6 0x2c015808b0196 0x128c049805f001e)) (q (w 0x151c20680a88017 0x140cf400d8d76 0xc1bf86688027 0x20a00ec0050cb2) (w 0x4a00fc0b301e2 0x4e267801d06de 0x173a004c3b10011 0xc024838106fe))) (q (q (w 0x164036819a803b 0xfc01580cb041e 0x128c02f800f0046 0xc5a011c0050126) (w 0x19bc2db815f0e72 0x112c03880a3049e 0xedc03487cd091a 0xec404b80af0062)) (q (w 0x6c1bf837d0c86 0x13e4349877a804b 0x942ed88110f66 0x35c05d83790ca6) (w 0x104040402586fe 0xd64028814108fe 0xdf41bf80470dba 0xcb40e24027878a)))) (q (q (q (w 0x14e415682fd05f2 0x9dc1cb868b0a8e 0x18e427d84fd09fe 0xaec01380df031e) (w 0x176c00a86530132 0x942f4800906f2 0x35c1bf837d0c86 0x20c03e40298036)) (q (w 0xdfc24a8605007e 0x8bc04b8035015e 0xdfc329402b800a 0xcb40fa843e805b) (w 0xe6c17c8477055a 0x151c29c8277072e 0x13f427f818f0c72 0x5414180550576))) (q (q (w 0x19d432185db1022 0xb41bf802f81ae 0xa4015837d06f2 0x7406b80130532) (w 0x32014c0030036 0x13f41cb839b039e 0x1ecc3c8866f09f2 0x204415d80b1016e)) (q (w 0x25c32980a50bb6 0x8c02f800b009a 0x190c31384a30002 0x35c009837f06fa) (w 0x23400f40018036 0x10c15d8055031e 0x214329806f0c86 0xec404b803506fe)))))))) (q (q (q (q (w 0x1600280d706f2 0x17a4329829d005d 0x141bc837f0026 0xdf4000801b0026) (w 0x19bc16b8504800b 0x151c381815505f2 0xa6c149804d0136 0x13ec27e83970736)) (q (w 0x37c31c802f031e 0x24c06780990576 0x176c00a865300aa 0x35c00986430c4e) (w 0x14004837906fe 0x30c00d800106fa 0x6001801d0052 0x1222002c0190cc5))) (q (q (w 0x15c235806500ea 0x13f41ca854700d6 0x204415d80df0c72 0x240138653002a) (w 0x9433785e906f2 0xdf4321841d081a 0x10241bf801b01ae 0x1b401080068013)) (q (w 0x3c337804d0022 0x1074206802300be 0x189c32180930946 0x10241bf800906fa) (w 0x4c00d80050002 0x62678003003a 0xc00080370cc1 0x133c00b801a8003)))) (q (w 0x626980010006 0x415c400380f2 0x1400080dc800b 0x6) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h41 h64 h108 h112 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u41 Z2917 41) 57)
  have u59 := (R u57 (R u41 Z2921 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s2714885 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1224,Z2643,Z4012⟩,⟨Z404,Z1532,(R Z2906 u128 128),(R Z4164 u127 127)⟩,⟨Z719,(R u108 Z1846 108),Z3439,Z719⟩,⟨Z967,(R u112 (R u108 Z2256 108) 112),Z3786,Z967⟩⟩,⟨⟨(R u65 Z64 65),Z1328,Z2667,Z4054⟩,⟨Z491,Z1591,(R u121 Z3040 121),Z491⟩,⟨Z767,(R u101 Z1934 101),Z3563,Z767⟩,⟨Z1017,(R u112 Z2358 112),Z3868,Z1017⟩⟩,⟨⟨(R u65 Z128 65),Z1388,(R u37 (R u21 Z2716 21) 37),Z4110⟩,⟨Z521,(R Z1734 u33 33),(R (R Z3207 u122 122) u128 128),Z521⟩,⟨(R u112 Z812 112),(R u101 Z2000 101),Z3635,(R u112 Z812 112)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u112 Z2412 112),Z3927,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z284,Z1447,Z2803,Z4129⟩,⟨Z618,Z1799,Z3319,Z618⟩,⟨Z920,(R u57 (R u41 Z2074 41) 57),Z3713,Z920⟩,⟨(R u85 Z1157 85),(R (R Z2563 u49 49) u58 58),Z3968,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1268 121),Z2647,Z4022⟩,⟨(R u65 Z449 65),Z1544,(R Z2910 u128 128),(R u65 Z449 65)⟩,⟨Z723,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3462,Z723⟩,⟨Z971,(R u112 (R u108 Z2266 108) 112),Z3810,Z971⟩⟩,⟨⟨(R u65 Z70 65),(R Z1338 u122 122),Z2678,Z4063⟩,⟨Z502,(R u64 (R u32 Z1621 32) 64),(R (R Z3100 u122 122) u128 128),Z502⟩,⟨Z774,Z1957,Z3570,Z774⟩,⟨Z1029,(R u112 Z2367 112),Z3895,Z1029⟩⟩,⟨⟨Z149,Z1392,(R u101 (R u85 Z2746 85) 101),Z4114⟩,⟨Z551,Z1755,(R u64 Z3220 64),Z551⟩,⟨(R u21 (R u1 Z842 1) 21),(R u112 Z2045 112),Z3658,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1103 85),Z2421,Z3932,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1481 85),Z2838,Z4145⟩,⟨Z645,Z1811,Z3327,Z645⟩,⟨Z926,(R (R Z2143 u44 44) u58 58),Z3721,Z926⟩,⟨(R u85 Z1168 85),Z2586,Z3978,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1282,Z2655,Z4030⟩,⟨Z462,Z1553,(R u121 Z2938 121),Z462⟩,⟨Z749,(R u101 Z1894 101),Z3505,Z749⟩,⟨Z983,(R u101 Z2317 101),Z3825,Z983⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2684,Z4084⟩,⟨Z512,(R u101 (R u65 Z1698 65) 101),(R Z3155 u127 127),Z512⟩,⟨Z778,(R u37 Z1970 37),Z3578,Z778⟩,⟨Z1038,(R u112 Z2371 112),Z3906,Z1038⟩⟩,⟨⟨Z159,Z1424,Z2790,Z4120⟩,⟨Z558,Z1760,(R u64 (R u32 Z3271 32) 64),Z558⟩,⟨(R u85 (R u65 Z875 65) 85),(R u112 Z2052 112),Z3665,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1108 85),(R u112 (R u108 Z2468 108) 112),(R Z3939 u127 127),(R u85 Z1108 85)⟩⟩,⟨⟨Z334,(R u85 Z1490 85),(R Z2856 u127 127),(R Z4153 u127 127)⟩,⟨(R Z670 u69 69),Z1818,Z3338,(R Z670 u69 69)⟩,⟨Z932,(R (R Z2195 u44 44) u59 59),Z3756,Z932⟩,⟨(R u32 Z1187 32),(R Z2592 u122 122),Z3994,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2661,Z4039⟩,⟨Z472,(R u32 Z1560 32),(R (R u121 (R Z2945 u105 105) 121) u122 122),Z472⟩,⟨Z757,(R u37 Z1907 37),Z3514,Z757⟩,⟨(R Z1011 u28 28),Z2346,Z3859,(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z118 65),Z1369,Z2690,(R Z4102 u127 127)⟩,⟨Z517,Z1724,Z3193,Z517⟩,⟨(R u32 Z789 32),(R u101 Z1996 101),Z3618,(R u32 Z789 32)⟩,⟨(R u85 Z1062 85),Z2382,(R Z3917 u127 127),(R u85 Z1062 85)⟩⟩,⟨⟨Z174,(R Z1441 u96 96),Z2794,Z4125⟩,⟨(R (R Z588 u28 28) u44 44),Z1773,(R u64 (R u32 Z3282 32) 64),(R (R Z588 u28 28) u44 44)⟩,⟨Z899,(R u112 Z2057 112),Z3689,Z899⟩,⟨(R u21 Z1130 21),(R u121 Z2516 121),Z3951,(R u21 Z1130 21)⟩⟩,⟨⟨Z400,(R u32 Z1501 32),Z2886,(R Z4160 u127 127)⟩,⟨Z702,(R Z1842 u44 44),Z3432,Z702⟩,⟨Z954,(R u112 (R u108 Z2250 108) 112),Z3780,Z954⟩,⟨Z1215,(R (R Z2618 u49 49) u59 59),Z3998,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1227,Z2644,Z4014⟩,⟨Z405,Z1533,(R Z2907 u128 128),Z4165⟩,⟨Z720,(R u108 Z1855 108),Z3452,Z720⟩,⟨Z968,(R u112 (R u108 Z2260 108) 112),Z3789,Z968⟩⟩,⟨⟨(R u65 Z67 65),Z1331,Z2674,Z4055⟩,⟨Z492,Z1596,(R u121 Z3041 121),Z492⟩,⟨Z771,(R u101 Z1936 101),Z3564,Z771⟩,⟨Z1020,(R u112 Z2359 112),Z3875,Z1020⟩⟩,⟨⟨(R u65 Z129 65),Z1389,(R u101 (R u85 Z2736 85) 101),Z4111⟩,⟨Z522,Z1750,(R Z3209 u122 122),Z522⟩,⟨(R u112 Z818 112),Z2009,Z3652,(R u112 Z818 112)⟩,⟨(R u21 Z1078 21),(R u112 Z2413 112),Z3928,(R u21 Z1078 21)⟩⟩,⟨⟨Z287,(R u21 Z1449 21),Z2806,Z4130⟩,⟨Z619,Z1801,Z3321,Z619⟩,⟨Z922,(R u57 (R u41 Z2080 41) 57),Z3715,Z922⟩,⟨(R u85 Z1159 85),(R (R Z2565 u49 49) u58 58),Z3970,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1271 121),Z2649,Z4023⟩,⟨(R Z455 u105 105),Z1545,(R Z2911 u128 128),(R Z455 u105 105)⟩,⟨Z724,(R u101 Z1889 101),Z3467,Z724⟩,⟨Z979,(R u112 (R u108 Z2268 108) 112),Z3820,Z979⟩⟩,⟨⟨(R u65 Z71 65),(R Z1339 u122 122),Z2679,(R Z4064 u127 127)⟩,⟨Z504,(R u64 (R u32 Z1626 32) 64),(R u121 Z3137 121),Z504⟩,⟨Z775,Z1958,Z3572,Z775⟩,⟨Z1030,(R u112 Z2368 112),Z3897,Z1030⟩⟩,⟨⟨Z150,Z1393,Z2753,Z4116⟩,⟨Z554,Z1756,(R u64 Z3221 64),Z554⟩,⟨(R u85 (R u65 Z862 65) 85),(R u112 Z2046 112),Z3660,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1104 85),(R Z2434 u127 127),Z3933,(R u85 Z1104 85)⟩⟩,⟨⟨Z300,(R u85 Z1482 85),Z2839,Z4146⟩,⟨Z647,Z1813,Z3328,Z647⟩,⟨Z927,(R u108 Z2154 108),Z3722,Z927⟩,⟨(R u85 Z1170 85),(R Z2588 u122 122),(R Z3980 u127 127),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1288,Z2656,Z4031⟩,⟨Z463,(R u32 Z1557 32),(R u121 Z2939 121),Z463⟩,⟨Z752,(R u101 Z1895 101),Z3508,Z752⟩,⟨Z985,(R Z2325 u105 105),Z3830,Z985⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2685,Z4096⟩,⟨Z513,(R u101 (R u65 Z1704 65) 101),Z3158,Z513⟩,⟨(R u32 Z780 32),(R u101 Z1985 101),Z3579,(R u32 Z780 32)⟩,⟨Z1040,Z2372,Z3907,Z1040⟩⟩,⟨⟨Z160,Z1429,Z2791,Z4121⟩,⟨Z560,Z1761,(R u64 (R u32 Z3273 32) 64),Z560⟩,⟨Z883,Z2053,Z3666,Z883⟩,⟨(R u85 Z1109 85),(R u112 (R u108 Z2472 108) 112),Z3942,(R u85 Z1109 85)⟩⟩,⟨⟨Z335,(R u85 Z1493 85),(R Z2858 u127 127),Z4155⟩,⟨Z671,Z1822,Z3339,Z671⟩,⟨Z936,(R u108 Z2202 108),Z3763,Z936⟩,⟨(R u32 Z1193 32),Z2594,Z3995,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨Z61,(R (R Z1314 u28 28) u58 58),Z2662,Z4040⟩,⟨Z473,(R u32 Z1562 32),(R u121 Z3027 121),Z473⟩,⟨Z761,(R u37 Z1908 37),Z3515,Z761⟩,⟨(R Z1013 u28 28),Z2347,Z3863,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z125 65),Z1375,Z2691,Z4103⟩,⟨Z518,Z1726,Z3204,Z518⟩,⟨(R u32 Z794 32),(R u101 Z1997 101),Z3619,(R u32 Z794 32)⟩,⟨(R u85 Z1065 85),Z2401,Z3918,(R u85 Z1065 85)⟩⟩,⟨⟨Z191,(R Z1443 u96 96),Z2796,Z4126⟩,⟨(R (R Z589 u28 28) u44 44),Z1774,(R u64 (R Z3285 u48 48) 64),(R (R Z589 u28 28) u44 44)⟩,⟨Z901,Z2060,Z3690,Z901⟩,⟨(R u21 Z1131 21),Z2537,Z3958,(R u21 Z1131 21)⟩⟩,⟨⟨Z401,(R u32 Z1511 32),Z2888,(R Z4161 u127 127)⟩,⟨Z705,(R Z1843 u44 44),Z3433,Z705⟩,⟨Z956,(R u108 Z2252 108),Z3782,Z956⟩,⟨Z1218,Z2639,Z4008,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1230 u96 96),Z2645,(R Z4015 u127 127)⟩,⟨(R u1 Z408 1),Z1536,Z2908,(R Z4166 u127 127)⟩,⟨Z721,(R u108 Z1858 108),Z3456,Z721⟩,⟨Z969,(R u112 (R u108 Z2261 108) 112),Z3791,Z969⟩⟩,⟨⟨(R u65 Z68 65),(R Z1336 u122 122),Z2675,Z4061⟩,⟨Z495,(R (R Z1603 u96 96) u127 127),Z3052,Z495⟩,⟨Z772,(R u101 Z1937 101),Z3568,Z772⟩,⟨Z1024,Z2362,Z3881,Z1024⟩⟩,⟨⟨(R u65 Z130 65),Z1390,(R u101 (R u85 Z2742 85) 101),Z4112⟩,⟨Z531,Z1752,(R (R Z3210 u122 122) u128 128),Z531⟩,⟨(R Z824 u96 96),Z2011,Z3653,(R Z824 u96 96)⟩,⟨(R u21 Z1080 21),(R u112 Z2415 112),Z3929,(R u21 Z1080 21)⟩⟩,⟨⟨Z288,(R u85 Z1475 85),Z2823,Z4131⟩,⟨Z621,Z1808,Z3322,Z621⟩,⟨Z923,(R u57 (R u41 Z2083 41) 57),Z3716,Z923⟩,⟨(R u85 Z1166 85),(R Z2567 u58 58),Z3971,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1274 121),Z2650,Z4024⟩,⟨Z459,Z1546,(R u121 Z2935 121),Z459⟩,⟨Z747,(R u101 Z1890 101),Z3488,Z747⟩,⟨Z980,(R u108 Z2273 108),Z3821,Z980⟩⟩,⟨⟨(R u1 Z92 1),(R Z1340 u122 122),Z2680,Z4080⟩,⟨Z505,(R u32 (R Z1627 u28 28) 32),(R u121 Z3138 121),Z505⟩,⟨Z776,(R u37 Z1959 37),Z3574,Z776⟩,⟨Z1036,(R u112 Z2369 112),Z3899,Z1036⟩⟩,⟨⟨Z156,Z1422,Z2770,Z4117⟩,⟨Z555,Z1757,(R u64 Z3265 64),Z555⟩,⟨(R u85 (R u65 Z868 65) 85),Z2047,Z3661,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1106 85),(R u112 (R u108 Z2462 108) 112),Z3936,(R u85 Z1106 85)⟩⟩,⟨⟨Z331,(R u85 Z1484 85),Z2842,(R Z4147 u127 127)⟩,⟨Z648,Z1814,Z3331,Z648⟩,⟨Z929,(R (R Z2168 u105 105) u122 122),Z3724,Z929⟩,⟨Z1180,(R Z2589 u122 122),Z3984,Z1180⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2657,Z4032⟩,⟨Z470,(R u32 Z1558 32),(R u121 Z2941 121),Z470⟩,⟨Z753,(R u101 Z1898 101),Z3509,Z753⟩,⟨Z989,Z2329,Z3854,Z989⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2686,Z4098⟩,⟨Z515,Z1712,(R u64 Z3172 64),Z515⟩,⟨(R u32 Z783 32),(R u101 Z1987 101),Z3614,(R u32 Z783 32)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2374,Z3908,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z161,Z1435,Z2792,Z4122⟩,⟨Z562,Z1765,(R u64 (R u32 Z3277 32) 64),Z562⟩,⟨Z896,(R u112 Z2054 112),Z3668,Z896⟩,⟨(R u85 Z1111 85),(R u112 (R u108 Z2474 108) 112),Z3948,(R u85 Z1111 85)⟩⟩,⟨⟨Z336,Z1496,Z2859,Z4156⟩,⟨Z692,(R Z1839 u44 44),Z3341,Z692⟩,⟨Z944,(R u108 Z2203 108),Z3775,Z944⟩,⟨(R u32 Z1199 32),(R (R Z2615 u49 49) u59 59),Z3996,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1325,Z2663,Z4047⟩,⟨Z475,(R u32 Z1563 32),(R u121 Z3029 121),Z475⟩,⟨Z763,(R u37 Z1911 37),Z3521,Z763⟩,⟨(R Z1014 u28 28),Z2348,Z3864,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z126 65),Z1384,Z2697,Z4104⟩,⟨Z519,Z1728,(R (R Z3205 u122 122) u128 128),Z519⟩,⟨Z805,(R u101 Z1998 101),Z3620,Z805⟩,⟨(R u85 Z1066 85),Z2402,Z3919,(R u85 Z1066 85)⟩⟩,⟨⟨Z247,(R Z1445 u96 96),Z2797,Z4127⟩,⟨(R (R Z590 u28 28) u44 44),Z1775,Z3317,(R (R Z590 u28 28) u44 44)⟩,⟨Z903,(R u57 (R u41 Z2067 41) 57),Z3708,Z903⟩,⟨(R u21 Z1132 21),Z2541,(R Z3960 u127 127),(R u21 Z1132 21)⟩⟩,⟨⟨Z402,(R u32 Z1512 32),Z2897,Z4162⟩,⟨Z714,(R Z1844 u44 44),Z3436,Z714⟩,⟨Z957,(R u112 (R u108 Z2254 108) 112),Z3783,Z957⟩,⟨Z1220,Z2641,Z4010,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1265 121),Z2646,(R Z4016 u127 127)⟩,⟨(R u65 Z434 65),Z1543,(R Z2909 u128 128),(R Z4167 u127 127)⟩,⟨Z722,(R u108 Z1859 108),Z3460,Z722⟩,⟨Z970,(R u112 (R u108 Z2262 108) 112),Z3792,Z970⟩⟩,⟨⟨(R u65 Z69 65),(R Z1337 u122 122),Z2677,Z4062⟩,⟨Z499,(R u64 (R u32 Z1610 32) 64),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z499⟩,⟨Z773,(R u101 Z1938 101),Z3569,Z773⟩,⟨Z1026,Z2365,Z3889,Z1026⟩⟩,⟨⟨Z141,Z1391,(R u101 (R u85 Z2745 85) 101),(R Z4113 u127 127)⟩,⟨Z550,Z1754,(R u64 Z3219 64),Z550⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2035 u48 48),Z3656,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1083 21),(R u112 Z2417 112),Z3930,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z294 u69 69),(R u85 Z1478 85),Z2830,(R Z4132 u127 127)⟩,⟨Z622,Z1810,Z3325,Z622⟩,⟨Z924,Z2117,Z3718,Z924⟩,⟨(R u85 Z1167 85),Z2583,Z3977,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1277 121),Z2651,Z4027⟩,⟨Z460,(R Z1547 u96 96),(R u121 Z2936 121),Z460⟩,⟨Z748,(R u101 Z1891 101),Z3500,Z748⟩,⟨Z982,(R u41 (R u37 Z2287 37) 41),Z3823,Z982⟩⟩,⟨⟨(R u1 Z100 1),Z1341,Z2682,Z4082⟩,⟨Z507,(R u101 (R u65 Z1692 65) 101),(R u121 Z3150 121),Z507⟩,⟨Z777,(R u37 Z1961 37),Z3577,Z777⟩,⟨Z1037,(R u112 Z2370 112),Z3905,Z1037⟩⟩,⟨⟨Z158,Z1423,Z2777,Z4119⟩,⟨Z557,Z1758,(R u64 (R u32 Z3268 32) 64),Z557⟩,⟨(R u85 (R u65 Z873 65) 85),(R u112 Z2051 112),Z3663,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1107 85),(R u112 (R u108 Z2466 108) 112),Z3937,(R u85 Z1107 85)⟩⟩,⟨⟨Z333,(R u85 Z1488 85),Z2851,Z4151⟩,⟨(R Z665 u69 69),Z1815,Z3337,(R Z665 u69 69)⟩,⟨Z930,Z2170,Z3746,Z930⟩,⟨Z1182,(R Z2591 u122 122),Z3992,Z1182⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2659,(R Z4033 u127 127)⟩,⟨Z471,(R u32 Z1559 32),(R u121 Z2943 121),Z471⟩,⟨Z756,(R u101 (R Z1904 u69 69) 101),Z3512,Z756⟩,⟨Z990,Z2336,Z3858,Z990⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1366 u28 28) u59 59),Z2688,Z4100⟩,⟨Z516,Z1723,Z3192,Z516⟩,⟨(R u32 Z785 32),(R u101 Z1995 101),Z3615,(R u32 Z785 32)⟩,⟨(R u85 Z1060 85),Z2375,Z3915,(R u85 Z1060 85)⟩⟩,⟨⟨Z173,Z1436,Z2793,(R Z4123 u127 127)⟩,⟨Z565,Z1771,(R u64 (R u32 Z3279 32) 64),Z565⟩,⟨Z898,(R u112 Z2055 112),Z3670,Z898⟩,⟨Z1129,(R (R u112 Z2485 112) u128 128),Z3950,Z1129⟩⟩,⟨⟨Z346,Z1500,Z2875,Z4157⟩,⟨Z694,(R Z1840 u44 44),Z3373,Z694⟩,⟨Z945,(R Z2222 u105 105),Z3776,Z945⟩,⟨(R u32 Z1200 32),(R (R Z2616 u49 49) u59 59),Z3997,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1326,Z2666,(R Z4049 u127 127)⟩,⟨Z478,Z1572,(R u121 Z3039 121),Z478⟩,⟨Z764,(R u101 Z1932 101),Z3524,Z764⟩,⟨(R Z1015 u28 28),(R Z2353 u48 48),Z3866,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z127 65),Z1385,(R u37 (R u21 Z2710 21) 37),Z4107⟩,⟨Z520,Z1732,(R (R Z3206 u122 122) u128 128),Z520⟩,⟨(R u112 Z807 112),(R u101 Z1999 101),Z3632,(R u112 Z807 112)⟩,⟨(R u85 Z1069 85),(R u112 Z2409 112),Z3921,(R u85 Z1069 85)⟩⟩,⟨⟨(R Z271 u5 5),(R Z1446 u96 96),Z2802,Z4128⟩,⟨(R (R Z591 u28 28) u44 44),Z1797,Z3318,(R (R Z591 u28 28) u44 44)⟩,⟨Z904,(R u57 (R u41 Z2070 41) 57),Z3712,Z904⟩,⟨(R u85 Z1156 85),(R (R Z2562 u49 49) u58 58),Z3962,(R u85 Z1156 85)⟩⟩,⟨⟨Z403,(R u32 Z1513 32),Z2901,Z4163⟩,⟨Z718,Z1845,Z3437,Z718⟩,⟨Z959,(R u112 (R u108 Z2255 108) 112),Z3784,Z959⟩,⟨Z1221,Z2642,Z4011,Z1221⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
