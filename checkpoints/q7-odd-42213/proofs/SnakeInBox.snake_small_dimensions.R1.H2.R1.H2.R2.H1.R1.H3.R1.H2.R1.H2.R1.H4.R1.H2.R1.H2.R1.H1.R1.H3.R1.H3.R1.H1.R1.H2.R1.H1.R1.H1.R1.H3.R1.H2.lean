import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 1106053) (lf 113812943986823) (lf 3383707) (lf 1106053)) (node (lf 12282159251) (lf 1761367) (lf 12080021539) (lf 12282159251)) (node (lf 792726454291169416) (lf 106389051217826615441096736) (lf 16643981379) (lf 792726454291169416)) (node (lf 31339772813353) (lf 15906709681) (lf 31339772813353) (lf 31339772813353))) (node (node (lf 11208302727) (lf 1695949) (lf 3375445) (lf 11208302727)) (node (lf 50029859676187) (lf 53332287332425) (lf 109962437656616) (lf 50029859676187)) (node (lf 15906218149) (lf 1612345848116068390) (lf 126458065109076) (lf 15906218149)) (node (lf 12685058221) (lf 1728691) (lf 12685058221) (lf 12685058221))) (node (node (lf 42333143965709) (lf 1695823) (lf 3449251) (lf 42333143965709)) (node (lf 18144022470673) (lf 123709890928845) (lf 123157382692916) (lf 18144022470673)) (node (lf 11879702697) (lf 16712016101) (lf 139653010145376) (lf 11879702697)) (node (lf 17114325167) (lf 17114783959) (lf 17114325167) (lf 17114325167))) (node (node (lf 12147925139) (lf 15101206733) (lf 15771861020) (lf 12147925139)) (node (lf 1026919682631049348) (lf 140202833862875) (lf 136351656640566) (lf 1026919682631049348)) (node (lf 99517749035156) (lf 16980484301) (lf 99517749035156) (lf 99517749035156)) (node (lf 1728707) (lf 139105000063164) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1597575) (lf 1646665) (lf 3457321) (lf 1597575)) (node (lf 14429708439) (lf 12617996333166656798742) (lf 14362001443) (lf 14429708439)) (node (lf 10994736881380318609442) (lf 15504023779) (lf 17046683715) (lf 10994736881380318609442)) (node (lf 12819341499) (lf 130857723101360) (lf 12819341499) (lf 12819341499))) (node (node (lf 1122313) (lf 1695939) (lf 3539287) (lf 1122313)) (node (lf 981886983818403986) (lf 14832853147) (lf 125355600674856) (lf 981886983818403986)) (node (lf 3288719399) (lf 9076870067985174806694) (lf 139652204838996) (lf 3288719399)) (node (lf 16980091053) (lf 991285) (lf 16980091053) (lf 16980091053))) (node (node (lf 113811198713999) (lf 14966972615) (lf 85771570872336) (lf 113811198713999)) (node (lf 303139) (lf 139103322218653) (lf 136351522422836) (lf 303139)) (node (lf 11879686289) (lf 136904835899561) (lf 139653278580836) (lf 11879686289)) (node (lf 9371806279240076607646) (lf 16712122600) (lf 9371806279240076607646) (lf 9371806279240076607646))) (node (node (lf 14295474325) (lf 14430150867) (lf 98966650126366) (lf 14295474325)) (node (lf 127005338443943) (lf 140202833862863) (lf 14227767363) (lf 127005338443943)) (node (lf 1396149973103861798) (lf 1957999) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 125907840344261) (lf 1148555360443678942) (lf 125907840344261) (lf 125907840344261)))) (node (node (node (lf 10000343173) (lf 99135754527527676485877768) (lf 3473719) (lf 10000343173)) (node (lf 7896026205551422750854) (lf 1108007568553951382) (lf 1925155) (lf 7896026205551422750854)) (node (lf 1925295) (lf 128108474179749) (lf 125357748158536) (lf 1925295)) (node (lf 12819325083) (lf 2023651) (lf 12819325083) (lf 12819325083))) (node (node (lf 13490004103) (lf 1925339) (lf 3514795) (lf 13490004103)) (node (lf 103914386186389) (lf 9224371956933029675162) (lf 138549740404776) (lf 103914386186389)) (node (lf 12819243183) (lf 66527500754985) (lf 136353804124246) (lf 12819243183)) (node (lf 1564735) (lf 827477) (lf 1564735) (lf 1564735))) (node (node (lf 936845489248256136) (lf 53331750363153) (lf 9664225296) (lf 936845489248256136)) (node (lf 125905692598437) (lf 9298167940976811278492) (lf 13087719478) (lf 125905692598437)) (node (lf 1450129) (lf 15638012073) (lf 139653412798566) (lf 1450129)) (node (lf 12752224432) (lf 2040040) (lf 12752224432) (lf 12752224432))) (node (node (lf 99516339626117) (lf 1744981) (lf 117658348077086) (lf 99516339626117)) (node (lf 89464347826477860678582308) (lf 140202699579599) (lf 15033172035) (lf 89464347826477860678582308)) (node (lf 1396149973036613654) (lf 16040911023) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 125908377247941) (lf 1148553160883421374) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 11074183301) (lf 1044945627757707400) (lf 3375433) (lf 11074183301)) (node (lf 10067542152) (lf 48934106603593) (lf 98967321215016) (lf 10067542152)) (node (lf 12685025453) (lf 1062975421309026468) (lf 139651399532616) (lf 12685025453)) (node (lf 1548349) (lf 2056403) (lf 1548349) (lf 1548349))) (node (node (lf 11342585993) (lf 14832738501) (lf 3506535) (lf 11342585993)) (node (lf 122606218076311) (lf 68725718556701) (lf 13087703092) (lf 122606218076311)) (node (lf 16040583343) (lf 136904835916005) (lf 126458870415456) (lf 16040583343)) (node (lf 17114325179) (lf 16712130791) (lf 17114325179) (lf 17114325179))) (node (node (lf 14161207443) (lf 123709085573265) (lf 86871887822876) (lf 14161207443)) (node (lf 125906229436549) (lf 53332690001951) (lf 125356540198966) (lf 125906229436549)) (node (lf 12550856883) (lf 1958123) (lf 138555109113976) (lf 12550856883)) (node (lf 565315) (lf 17114816699) (lf 565315) (lf 565315))) (node (node (lf 7822230220957683957892) (lf 120960574963860) (lf 136350046027806) (lf 7822230220957683957892)) (node (lf 92919941079177) (lf 9371954918371161129118) (lf 15435874371) (lf 92919941079177)) (node (lf 1107989974220161190) (lf 140203773452463) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 56630687899719) (lf 8389599329) (lf 56630687899719) (lf 56630687899719))))) (node (node (node (node (lf 1204357) (lf 118210990497927) (lf 3522845) (lf 1204357)) (node (lf 14429642899) (lf 1540282755513507910) (lf 12214255651) (lf 14429642899)) (node (lf 1044931881915957412) (lf 15101313244) (lf 16644595832) (lf 1044931881915957412)) (node (lf 66524279136309) (lf 15638077617) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 13355786375) (lf 1679555) (lf 3359063) (lf 13355786375)) (node (lf 837756402579759250) (lf 66526963769429) (lf 116559507521576) (lf 837756402579759250)) (node (lf 12684992653) (lf 1612349146650951718) (lf 15772319828) (lf 12684992653)) (node (lf 12685058205) (lf 1024121) (lf 12685058205) (lf 12685058205))) (node (node (lf 918828892453707908) (lf 14027448519) (lf 3187075) (lf 918828892453707908)) (node (lf 53328528793629) (lf 139103322218709) (lf 125356405981236) (lf 53328528793629)) (node (lf 11879702673) (lf 15638241481) (lf 15772450916) (lf 11879702673)) (node (lf 17114325151) (lf 17114783927) (lf 17114325151) (lf 17114325151))) (node (node (lf 14295408787) (lf 123709085556881) (lf 136349911810076) (lf 14295408787)) (node (lf 1368103) (lf 123710025195679) (lf 138550679928886) (lf 1368103)) (node (lf 846776247694688404) (lf 16980484269) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1859779) (lf 139104999932092) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1597587) (lf 99135754527527676485877828) (lf 3522857) (lf 1597587)) (node (lf 12282159239) (lf 1540282755446259734) (lf 15033172003) (lf 12282159239)) (node (lf 1433773) (lf 1876069) (lf 17047249022) (lf 1433773)) (node (lf 12685107379) (lf 130857454665904) (lf 12685107379) (lf 12685107379))) (node (node (lf 40134926016521) (lf 1794255) (lf 3318163) (lf 40134926016521)) (node (lf 981886983952621714) (lf 14967070875) (lf 126455112319016) (lf 981886983952621714)) (node (lf 7449485359) (lf 1908841) (lf 123159664394326) (lf 7449485359)) (node (lf 16980091037) (lf 1024101) (lf 16980091037) (lf 16980091037))) (node (node (lf 113810124955783) (lf 16040714439) (lf 86871082516496) (lf 113810124955783)) (node (lf 319523) (lf 139103053717709) (lf 138550545711156) (lf 319523)) (node (lf 1450157) (lf 128108474212521) (lf 15772467302) (lf 1450157)) (node (lf 12819341489) (lf 16712122600) (lf 12819341489) (lf 12819341489))) (node (node (lf 12147925125) (lf 14698586323) (lf 100066161770526) (lf 12147925125)) (node (lf 819750800968704134) (lf 123710025097375) (lf 14228676692) (lf 819750800968704134)) (node (lf 1396149973103861782) (lf 13503584176538449985582) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 125908377215173) (lf 1148555360443678910) (lf 125908377215173) (lf 125908377215173)))) (node (node (node (lf 11074084997) (lf 128106595131529) (lf 3506487) (lf 11074084997)) (node (lf 10134659209) (lf 1108003719927611542) (lf 16643981347) (lf 10134659209)) (node (lf 1925307) (lf 1062977070778040516) (lf 15772221512) (lf 1925307)) (node (lf 16845889723) (lf 2023635) (lf 16845889723) (lf 16845889723))) (node (node (lf 9731907717) (lf 1053962173398220994) (lf 3539297) (lf 9731907717)) (node (lf 990878240020267148) (lf 1810525) (lf 139649252048936) (lf 990878240020267148)) (node (lf 16040468655) (lf 57731273269289) (lf 138552827412566) (lf 16040468655)) (node (lf 69823216672799) (lf 827445) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 10134659219) (lf 123709085573321) (lf 123154966773776) (lf 10134659219)) (node (lf 99517145063557) (lf 9298154428528259072156) (lf 109963377180726) (lf 99517145063557)) (node (lf 12282405043) (lf 136904835670185) (lf 16644923512) (lf 12282405043)) (node (lf 1556656) (lf 17114833147) (lf 1556656) (lf 1556656))) (node (node (lf 117108525670533) (lf 12544200349672429617172) (lf 123155906297886) (lf 117108525670533)) (node (lf 89464347826474012186542088) (lf 140202699514015) (lf 15033983072) (lf 89464347826474012186542088)) (node (lf 105015642742935) (lf 17114718415) (lf 105015642742935) (lf 105015642742935)) (node (lf 125908377182341) (lf 8523849849) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 13221666949) (lf 1044949476249747592) (lf 3457353) (lf 13221666949)) (node (lf 1228936) (lf 66526426882133) (lf 100066832859176) (lf 1228936)) (node (lf 11879686285) (lf 1062977070777794724) (lf 117661971955796) (lf 11879686285)) (node (lf 12685107381) (lf 2056371) (lf 12685107381) (lf 12685107381))) (node (node (lf 13490266249) (lf 15906480325) (lf 3539303) (lf 13490266249)) (node (lf 122608365592727) (lf 123709890978005) (lf 109963242962996) (lf 122608365592727)) (node (lf 8781505959783715618958) (lf 16712016103) (lf 15772418144) (lf 8781505959783715618958)) (node (lf 12819292335) (lf 16712130775) (lf 12819292335) (lf 12819292335))) (node (node (lf 14161240211) (lf 14027448465) (lf 100066027552796) (lf 14161240211)) (node (lf 810742502202318980) (lf 69825498701855) (lf 126456051843126) (lf 810742502202318980)) (node (lf 1482805) (lf 2056427) (lf 139654620758136) (lf 1482805)) (node (lf 581699) (lf 2072701) (lf 581699) (lf 581699))) (node (node (lf 1237015) (lf 117112082825364) (lf 138549069316126) (lf 1237015)) (node (lf 97318121808009) (lf 9371954918370892693662) (lf 15436636262) (lf 97318121808009)) (node (lf 1107989974220161174) (lf 16040927409) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 56630687948871) (lf 211114689265784) (lf 56630687948871) (lf 56630687948871))))) (node (node (node (node (lf 1597573) (lf 118211393151111) (lf 3375401) (lf 1597573)) (node (lf 10671546503) (lf 1540282755513507862) (lf 13422362659) (lf 10671546503)) (node (lf 1044931881915957384) (lf 15101313232) (lf 16912449603) (lf 1044931881915957384)) (node (lf 66524279136297) (lf 130857723298000) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 11208417415) (lf 1794253) (lf 3473751) (lf 11208417415)) (node (lf 981871590655615122) (lf 66526963769417) (lf 117659019165736) (lf 981871590655615122)) (node (lf 15906349229) (lf 8781695141208057757862) (lf 136353669906516) (lf 15906349229)) (node (lf 16980091061) (lf 991333) (lf 16980091061) (lf 16980091061))) (node (node (lf 87420906365063) (lf 14966989007) (lf 3383707) (lf 87420906365063)) (node (lf 53328528793617) (lf 123709890928797) (lf 126455917625396) (lf 53328528793617)) (node (lf 1450159) (lf 15638241449) (lf 136354743648356) (lf 1450159)) (node (lf 140200551866551) (lf 16577650871) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 117110136283283) (lf 15101206729) (lf 10603487262) (lf 117110136283283)) (node (lf 56628540153895) (lf 123710025162959) (lf 139650191573046) (lf 56628540153895)) (node (lf 103366241058964) (lf 139104127590605) (lf 103366241058964) (lf 103366241058964)) (node (lf 55531042054213) (lf 139104060407996) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 106662426886276) (lf 99135164195684672269221896) (lf 3309867) (lf 106662426886276)) (node (lf 14429642887) (lf 1108007568553951430) (lf 15301640227) (lf 14429642887)) (node (lf 1532077) (lf 130307766132933) (lf 116561655005256) (lf 1532077)) (node (lf 12685107355) (lf 129757943038128) (lf 12685107355) (lf 12685107355))) (node (node (lf 92918464454791) (lf 1925327) (lf 3375457) (lf 92918464454791)) (node (lf 85837127663781805736280084) (lf 14698569883) (lf 15771959336) (lf 85837127663781805736280084)) (node (lf 7449600047) (lf 57731273498697) (lf 125358687682646) (lf 7449600047)) (node (lf 139100905971885) (lf 1024085) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 936828446616682632) (lf 16040845519) (lf 92368640737296) (lf 936828446616682632)) (node (lf 1351717) (lf 139103053717661) (lf 139650057355316) (lf 1351717)) (node (lf 1450153) (lf 16712016073) (lf 136354877866086) (lf 1450153)) (node (lf 12752224432) (lf 2040054) (lf 12752224432) (lf 12752224432))) (node (node (lf 14295408773) (lf 14295916691) (lf 10603749406) (lf 14295408773)) (node (lf 1035923583082487942) (lf 140202699612375) (lf 14362001475) (lf 1035923583082487942)) (node (lf 1396146674501730326) (lf 17114718439) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 117111478853765) (lf 1148555360443547838) (lf 117111478853765) (lf 117111478853765)))) (node (node (node (lf 13221568645) (lf 1044949476249747652) (lf 3522871) (lf 13221568645)) (node (lf 10067542152) (lf 1108007568553853078) (lf 16912449571) (lf 10067542152)) (node (lf 128655344124076) (lf 1062977070778040484) (lf 136352864600136) (lf 128655344124076)) (node (lf 12550824091) (lf 2023603) (lf 12550824091) (lf 12550824091))) (node (node (lf 11342520453) (lf 14832771277) (lf 3359079) (lf 11342520453)) (node (lf 990895282651824268) (lf 68725987057749) (lf 100067638165556) (lf 990895282651824268)) (node (lf 12819226791) (lf 57731139051561) (lf 139652339056726) (lf 12819226791)) (node (lf 12819325111) (lf 696373) (lf 12819325111) (lf 12819325111))) (node (node (lf 10403094675) (lf 14027448521) (lf 136349106503696) (lf 10403094675)) (node (lf 125906229469349) (lf 1826911) (lf 117659958689846) (lf 125906229469349)) (node (lf 12550840499) (lf 909419) (lf 16913358972) (lf 12550840499)) (node (lf 1540272) (lf 16980599003) (lf 1540272) (lf 1540272))) (node (node (lf 117110136348821) (lf 121510330671253) (lf 125354929586206) (lf 117110136348821)) (node (lf 89464347826477860678582280) (lf 8265145767599913156766) (lf 15301640259) (lf 89464347826477860678582280)) (node (lf 135802505322647) (lf 17114718383) (lf 135802505322647) (lf 135802505322647)) (node (lf 7822338331541218279556) (lf 8523849825) (lf 7822338331541218279556) (lf 7822338331541218279556)))) (node (node (node (lf 13221798021) (lf 1044949476249731208) (lf 3490121) (lf 13221798021)) (node (lf 1212552) (lf 53332287348809) (lf 11274838056) (lf 1212552)) (node (lf 15906250925) (lf 1612349146718330950) (lf 123159530176596) (lf 15906250925)) (node (lf 16980091067) (lf 1859795) (lf 16980091067) (lf 16980091067))) (node (node (lf 7379454313395251101828) (lf 13758931085) (lf 3162479) (lf 7379454313395251101828)) (node (lf 999886538786652302) (lf 139103322218715) (lf 116560312827956) (lf 999886538786652302)) (node (lf 1450033) (lf 15638257865) (lf 136354475212896) (lf 1450033)) (node (lf 17114325175) (lf 16712130743) (lf 17114325175) (lf 17114325175))) (node (node (lf 7748434236364146507923) (lf 123709085556937) (lf 116558702215196) (lf 7748434236364146507923)) (node (lf 1026915284316102788) (lf 69825364418591) (lf 12214689846) (lf 1026915284316102788)) (node (lf 103366241173668) (lf 16980484325) (lf 139654889193596) (lf 103366241173668)) (node (lf 1614019) (lf 139104127525053) (lf 1614019) (lf 1614019))) (node (node (lf 47832447049751) (lf 990909030104334484) (lf 139648580960286) (lf 47832447049751)) (node (lf 128104447385737) (lf 9371950412022486253726) (lf 1925187) (lf 128104447385737)) (node (lf 1107986125593821334) (lf 16040730801) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 118211393167559) (lf 3482023) (lf 118211393167559) (lf 118211393167559))))) (node (node (node (node (lf 1204359) (lf 8486430125394151096454) (lf 3424553) (lf 1204359)) (node (lf 12282224791) (lf 1540279456911376406) (lf 14227767331) (lf 12282224791)) (node (lf 1044931881915941000) (lf 15101296848) (lf 16913031292) (lf 1044931881915941000)) (node (lf 66524279119913) (lf 130857723297968) (lf 66524279119913) (lf 66524279119913))) (node (node (lf 13355901063) (lf 1925325) (lf 3490135) (lf 13355901063)) (node (lf 981886983952629915) (lf 14967087323) (lf 123156577386536) (lf 981886983952629915)) (node (lf 1433647) (lf 9076870068535266164902) (lf 138552693194836) (lf 1433647)) (node (lf 12684992669) (lf 991317) (lf 12684992669) (lf 12684992669))) (node (node (lf 96217938927759) (lf 16040730831) (lf 3178881) (lf 96217938927759)) (node (lf 53328528777233) (lf 139103322218701) (lf 15772057652) (lf 53328528777233)) (node (lf 11879686313) (lf 136904835899593) (lf 138553766936676) (lf 11879686313)) (node (lf 140200551768223) (lf 2039929) (lf 140200551768223) (lf 140200551768223))) (node (node (lf 12147990677) (lf 15101206673) (lf 92369580261406) (lf 12147990677)) (node (lf 96218610196615) (lf 140202833862871) (lf 13422362691) (lf 96218610196615)) (node (lf 1499191) (lf 139104127590573) (lf 1499191) (lf 1499191)) (node (lf 117111747322053) (lf 2089087) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 9463472261) (lf 99135754527523827993837576) (lf 3359031) (lf 9463472261)) (node (lf 14429905047) (lf 999917328870719638) (lf 15435874339) (lf 14429905047)) (node (lf 1532079) (lf 130307766132901) (lf 123158724870216) (lf 1532079)) (node (lf 16845873339) (lf 2056439) (lf 16845873339) (lf 16845873339))) (node (node (lf 11342520455) (lf 1794243) (lf 3440993) (lf 11342520455)) (node (lf 85837127663781805736230924) (lf 16846119067) (lf 136350717116456) (lf 85837127663781805736230924)) (node (lf 11879702695) (lf 57731273498665) (lf 15772336214) (lf 11879702695)) (node (lf 139100905971869) (lf 1024053) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 936845489248256140) (lf 1712209) (lf 100065222246416) (lf 936845489248256140)) (node (lf 55528894308389) (lf 8265136760400524181660) (lf 12214362166) (lf 55528894308389)) (node (lf 11879653521) (lf 16712016041) (lf 138553901154406) (lf 11879653521)) (node (lf 1556668) (lf 16712122600) (lf 1556668) (lf 1556668))) (node (node (lf 14295670933) (lf 14430134419) (lf 116558836432926) (lf 14295670933)) (node (lf 1384489) (lf 140202699612319) (lf 14362894422) (lf 1384489)) (node (lf 11437260579666835849238) (lf 16040911055) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 125907571875973) (lf 1148555359906676926) (lf 125907571875973) (lf 125907571875973)))) (node (node (node (lf 13221601413) (lf 936859236700815496) (lf 3547567) (lf 13221601413)) (node (lf 1228948) (lf 53332287348821) (lf 17046683683) (lf 1228948)) (node (lf 11879686309) (lf 1044961022799544484) (lf 138551887888456) (lf 11879686309)) (node (lf 16845856923) (lf 2056419) (lf 16845856923) (lf 16845856923))) (node (node (lf 13490004101) (lf 15906513101) (lf 3457383) (lf 13490004101)) (node (lf 1302559) (lf 68725987057693) (lf 12080144436) (lf 1302559)) (node (lf 12819226767) (lf 15638257893) (lf 125359358771296) (lf 12819226767)) (node (lf 12819325087) (lf 17114800375) (lf 12819325087) (lf 12819325087))) (node (node (lf 10403111059) (lf 15101206735) (lf 139647641436176) (lf 10403111059)) (node (lf 125906229502117) (lf 69825498701911) (lf 123157516910646) (lf 125906229502117)) (node (lf 12148170899) (lf 1941739) (lf 17047576702) (lf 12148170899)) (node (lf 1597507) (lf 16980598971) (lf 1597507) (lf 1597507))) (node (node (lf 117110136283269) (lf 120960574963908) (lf 126454441230366) (lf 117110136283269)) (node (lf 89464347826477860678565896) (lf 9371954918371161194654) (lf 15302418532) (lf 89464347826477860678565896)) (node (lf 855784546461073558) (lf 16040714415) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8412634141899923931268) (lf 8523817057) (lf 8412634141899923931268) (lf 8412634141899923931268)))) (node (node (node (lf 10134560903) (lf 12175328519692063703106) (lf 3293515) (lf 10134560903)) (node (lf 32437673631771) (lf 66526963769431) (lf 13087604776) (lf 32437673631771)) (node (lf 12684992677) (lf 1612349146718330918) (lf 125358553464916) (lf 12684992677)) (node (lf 139100906021045) (lf 1859763) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 24740957921293) (lf 15906480269) (lf 3482023) (lf 24740957921293)) (node (lf 999903581552427150) (lf 139103053766869) (lf 117659824472116) (lf 999903581552427150)) (node (lf 11879702697) (lf 15638257833) (lf 138553498501216) (lf 11879702697)) (node (lf 12819226783) (lf 17114783975) (lf 12819226783) (lf 12819226783))) (node (node (lf 1220629) (lf 14027432137) (lf 123155772080156) (lf 1220629)) (node (lf 1026919682362613892) (lf 123710025195735) (lf 15772074038) (lf 1026919682362613892)) (node (lf 103366241173652) (lf 15906676941) (lf 103366241173652) (lf 103366241173652)) (node (lf 1630403) (lf 139105000063196) (lf 1630403) (lf 1630403))) (node (node (lf 10671546515) (lf 120960574849172) (lf 11274616867) (lf 10671546515)) (node (lf 128104984289417) (lf 1843297) (lf 1925315) (lf 128104984289417)) (node (lf 1107989974220062870) (lf 15906709713) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 127007486189767) (lf 3547567) (lf 127007486189767) (lf 127007486189767))))))
set_option maxRecDepth 65536 in
private def p2570404 : Prog := (q (q (q (q (q (q (q (q (q (w 0x157e0fc829d0505 0x5de0bb839502fd 0x5ea0bfc441085d 0x70408a442f82a6) (w 0x68c0af44418372 0xf04178828c8ac3 0x159622284228ac7 0xff61fe84370641)) (q (w 0x3941448567884a 0x7da2b4c1f90666 0x9dc13c835d0036 0x15ae13583d507be) (w 0x2aa051c0550145 0x2ce05980b5031a 0x2d61ef839904f1 0xf7a2b6c07d02d5))) (q (q (w 0x1ac006456f87a6 0x1f4143457180c2 0xa3c1c982948ae7 0xa5617281fd051f) (w 0x1dc2bac1ed04f5 0x132c1ae84c280ef 0x149c1ae851e8aef 0x15ee1c783de8af3)) (q (w 0x6fc08a457d879a 0xf4c1f1457f836e 0x160e03782788b03 0x9cc21184450841) (w 0xd3428c42738506 0x10861e683d1076e 0x10b22c2c1a50b01 0x71c08a4587888a)))) (q (q (q (w 0x10dc21f84248b13 0x16361a983d08b17 0xc4a2c7c42d0601 0x161c21145918696) (w 0x79e0f382768847 0xf422c3c3d307c1 0x51c08a4593869a 0x148c22085288b2b)) (q (w 0x16660a681d48b2f 0xc1a2cdc40f02d1 0x1bc292459d84ca 0xd741f2459f8992) (w 0x149c03784ca8b43 0x133403785288b47 0x1034215841e8b4b 0xf32084c109043e))) (q (q (w 0xef41e6421f8776 0x107e0a681cc881b 0xf8a215c1a507c5 0xb3413c45a7835e) (w 0x16ae08b81148b53 0x41a2d6c5030019 0x47408a45af829a 0xf320dbc1bf036e)) (q (w 0x8e411945b1876e 0xc141838249054e 0x16ce033809c8493 0x16d604580810019) (w 0x7522dbc50b09ca 0xf4c1f445b98356 0x67c0d6811487d3 0xa0e16b82828b77))))) (q (q (q (q (w 0x104c213c431084d 0x4522dfc2890b7b 0x10c420e43d987b2 0x74c0d3857e883b) (w 0x10042cd41a783aa 0x10c60a9815c8803 0x102a0bfc17f080d 0xffc20a440787fe)) (q (w 0x102e0ab800c87ff 0x452074c0e90229 0x47c0af44158336 0x106e21f841a8b37) (w 0x10222e0c3670629 0xd6c1ec4409887e 0x170e1e983ea87b3 0x3ca2e2c0150019))) (q (q (w 0x1012079c0cf066a 0x103e2078445888a 0xa1a2e3c03b0139 0x1052143c1710b7a) (w 0xfd429444158342 0x172e1fa84cc8b93 0xe1a2e6c26904f5 0x3722e7c38b046e)) (q (w 0x5740ea8071022e 0x752038c1a302be 0x6406e85d1822e 0xec426145d382be) (w 0x73c0a184148bab 0xe4c13b45d783a6 0x5722ecc2c3079a 0xe3c1ca83e1061e)))) (q (q (q (w 0x1102187c3d1079a 0x6941f081cf06ce 0x52422045db87a6 0x5722eec1cf03aa) (w 0x4741f0839b022e 0x174c06b857e823b 0x4222efc15d039e 0xf2a04fc09f0142)) (q (w 0x12fa050c3b90676 0x45c0b24109843e 0x155420a45e183aa 0x3740ae45e3834a) (w 0x572086c10d02aa 0x7406e45d38ba6 0x179e010809a8bcb 0x1ac04e801302c1))) (q (q (w 0x17ae20881708bd3 0x15fc2f6c14503a5 0x177e2ef81a1082a 0x17ae0d9807d0bd5) (w 0x17be163825d060d 0x145c1a083ab0a21 0xc3c2e945f1869a 0x3bc2f885f3834a)) (q (w 0xd3425d45f1872a 0x14ca2f8c1f90be2 0x14b40d285f58756 0xeec07783410ba6) (w 0xeec2f884bf072a 0x174a2f8c3d10302 0xd3426945f7834a 0xf442f884d503f2)))))) (q (q (q (q (q (w 0x12d2269c3bd0776 0xeac1d984e30bee 0xef41ca80ef0616 0x13541a084d889ab) (w 0x157226ac3bd07a2 0x17ca26cc4cd0be6 0x52c2bf45f1872a 0x4522f9c1cf03aa)) (q (w 0x6a40ce857f0bda 0x10fc2f584690be6 0x131c0848321086e 0x10da2fbc32b0be2) (w 0xff42f54437887e 0x15542ef847b07fb 0x13642fb85330996 0xeec1db83950656))) (q (q (w 0x39419583fc887f 0xff41d6851a87fb 0x3740b0806f0776 0xd0407785d30342) (w 0x15221fec3950bd2 0xedc1a083fd0756 0x11be1d6846e87fb 0x79418182d504e5)) (q (w 0x150c16982b90532 0x14bc289852308c2 0x11bc2ef82270462 0x3740b0805f00de) (w 0xd042e980710342 0xeec07783fd069a 0x1c61ca85e907b6 0x1c41a083ab0985)))) (q (q (q (w 0x13540728181087e 0x1c61e880ef09a6 0x79612b82e50609 0xf32139c4450869) (w 0x22c076407180e2 0xae60bc817b025e 0xb04188821303ed 0x160c04e816104f6)) (q (w 0x60426285e900de 0xe4c1ca83bd09b6 0xff61e884fb079a 0xff61fe83ad0a41) (w 0x17c4262818109b5 0xff42a783cd077a 0x25a038c0ef00e2 0xf3a1fec09b0022))) (q (q (w 0x1c221ac3b90672 0x4bc0e940718142 0x68420a857f087f 0x7540a4857e888b) (w 0x11c09d4461839e 0x1054222857f0286 0x452023c4610342 0x7540da81bb0296)) (q (w 0x6f40bc413b839e 0x4c0b244458786 0xfcc2ab446f8022 0x137c21783c309a7) (w 0x10542f18553030a 0x1052217c1d3025e 0x15c427f84d5887e 0x10be0e7842f004a))))) (q (q (q (q (w 0x13fc26cc5e90b69 0x136e0a9843f082a 0x25a27dc3a70a4d 0x171413d44db89b6) (w 0x1352289c3a102ae 0x136e0c284db09be 0x10bc26d855309a9 0x84075442f839e)) (q (w 0x2560af809502a6 0x15c226ac14b03a9 0x3bc04a84db8bce 0x4d42a984150a06) (w 0x5cc01280ea8a37 0x52c2204025826a 0x137c1f984e502e7 0x5ce0b981d48a43))) (q (q (w 0x434297c35d07c1 0x5cc2f981c90326 0x40ea852109c6 0x4d426f80eb082a) (w 0xf842aa417381de 0x45c08a835b06ae 0x17162f1843103aa 0x45c08a84ff09b5)) (q (w 0x25604a843103aa 0x171404a84d30829 0x6140b981bd036a 0x10bc09a80250a36) (w 0x1744218402581de 0x171204ac115082a 0x5ce0da81bb07e6 0x6ec0da85530129)))) (q (q (q (w 0x2562ab8094885f 0x10c62a9818509bd 0x11040d0852103a9 0x64c29785d289a7) (w 0x4c408e811502aa 0x4c42d544db83aa 0x5940aa81d50a37 0x64c297452182be)) (q (w 0x16ae0d085e08327 0x74c2e2c1450829 0x5cc04a45d1839e 0x6ec0da8153088a) (w 0x5ce037827a812b 0xfcc0e781a50a0d 0x2540bb85b70b6a 0x6140a984450bd2))) (q (q (w 0x69426d81ce812b 0x1562222c4e3036b 0x3bc2228185036a 0x102a0dac0710862) (w 0x7c205c15f08de 0x11160d180670b66 0x167a26dc4410bd9 0x56c04e85b3875a)) (q (w 0xe7c0b045b780e2 0x174e1d58544873f 0xfaa2efc26902e5 0xb4a2f0c1d30266) (w 0xdfc1828307054e 0xc6418b851306be 0x4c00a85e9073e 0xd0c132838a86bf))))))) (q (q (q (q (q (q (w 0xe2411f8042873f 0xe7c01e8267009e 0x5140e981370272 0x2bc01f809e847f) (w 0x8fa01fc0c1015a 0x102c2d5841506be 0x24c00f85d3088a 0x140c1ed843101de)) (q (w 0xa3a04fc5b700e2 0x4e41c440ad85be 0x25a11fc14503a6 0x1c40ad809f0b66) (w 0x139426985d0813f 0x10c404f818507e6 0x25a04fc1b500e2 0x5da0dac15309b2))) (q (q (w 0x16d404d8021085e 0x6d4281806b0ae2 0x6d604f80710a06 0x27c03880250129) (w 0x6ec20a4025836a 0x155204ac1d503a6 0x7e4143409f87e6 0xa1e1d68524836b)) (q (w 0x5e41ba836d01d9 0x7140c783c307d6 0x5e62cd816081db 0xc820c7c12f02ed) (w 0xf641f541c583f2 0x9ec0f580dc86bf 0x15fc0e9439f82c2 0x4540dd85ec8817)))) (q (q (q (w 0x131c217c1a9033a 0x5ea218c025030e 0x4540ac80ed0116 0x74c08c81bd028a) (w 0x3bc1f984cd037a 0x9421884cb098e 0xfcc26640ed830e 0x10c426580ed0786)) (q (w 0x452076c025030e 0x132a08cc1a9033a 0x131c09d417b87e6 0x3b60768025030e) (w 0x94218c3b50991 0x4cc2e1444581da 0xebc26444d38232 0x9fc16180250ab2))) (q (q (w 0x1494036809d002a 0x3b428185b5088a 0x6ec0c781d2888b 0x6ee1d78558831f) (w 0x9426485530232 0x4ec0768445031e 0x9ea076c0ed0aa6 0x111604e818f802a)) (q (w 0x3b226cc39300da 0x61425a40ed881a 0x60427041858992 0x1c40c2c185030e) (w 0xf62012c02501da 0x1c61f883ed06ea 0xd8c1ae85e502c1 0x160c13f80b50742))))) (q (q (q (q (w 0x1c2076c06f0586 0x1f427140718b12 0x171409d418788f6 0x68426a4095812a) (w 0xe6c1ab83e087b3 0x6940e7815f0a42 0xfbc1c783f089ab 0x54c0ab809087df)) (q (w 0x81e0ef820687e3 0x7da0fac1dd03e9 0x19c2b041f783ba 0xd561aa836a80cf) (w 0x4721b5c32d0389 0x774124411d835a 0x140e117856a8493 0x10f2201c4170805))) (q (q (w 0x13fc00644178886 0x8a6114800c887b 0x320f0c1e10019 0x75c00641dd83ba) (w 0x77e0ef800c83af 0x320f1c1e30019 0x8bc00642238446 0x110e24f800c845f)) (q (w 0x3224fc4f70019 0x141c00644eb89d6 0x13fe285800c89ef 0x32277c4ef0019) (w 0x13cc00644d189a2 0x3625c800c89e7 0x8ca005c00b0465 0x241194005800a)))) (q (q (q (w 0x89611285028013 0x872119c1cb09a5 0x37225cc34303d6 0x134e0b081790026) (w 0x14004800b0b59 0xffc0b545038aa6 0xb8417480088a0f 0x18c03684428a17)) (q (w 0x9941a8821a8a27 0xe9c1d2851e8a43 0x160c13681dc8ac3 0xea4261456b84fe) (w 0x2042214571874a 0x7040e940818116 0x22e0e781190466 0x554119c01902b9))) (q (q (w 0x4c408a810d821a 0x13540ea81cf023a 0x166e1fa855a8b13 0x16222d9c3d307d9) (w 0x4340af4589834a 0x50c08a410d82aa 0x39418f41498292 0x32c06480f08b6b)) (q (w 0x16de1e085b28193 0x10a2e2c2ed0a05 0x394190423d847a 0x80610082168643) (w 0x155c002800909fd 0x174e1b185868ba3 0xc7a0a9c15302bd 0x54a094c12b0252)))))) (q (q (q (q (q (w 0x1614284412b834a 0x740ee41538a0a 0x16161b180dc863f 0x140058009093d) (w 0x9ec11c82d0893f 0x6b60d685d28bcb 0x77a2e9c10d0229 0x5e41cf45e78016)) (q (w 0xe7e03b815700ca 0xd7a2e9c5bb0ba5 0xd7e0a581450882 0x17b612a825f0a05) (w 0x9e413d823903ed 0xe00180650be3 0xf822fbc3d707c1 0x17e608a85bb06c6))) (q (q (w 0x10122fdc009063d 0x2c2e844018802 0x4e420a44058aae 0x11e23080470bae) (w 0x52e0a581450229 0x5820d6c1ad0881 0x52c0e644618736 0x7f410185e68ba3)) (q (w 0x196032827a8bcf 0x15ba119c23302bd 0x58a2fec3610596 0x4342e8416384ea) (w 0x8cc2c2815c8ba3 0x5761c7839507c2 0x12a2119c23b03ed 0x93c11f45858682)))) (q (q (q (w 0x14400780428bff 0x94c182400f809e 0x4740c981148087 0x12b40d281d50262) (w 0xdc035809c8327 0x16ae2d584408c03 0xf7a301c2c304fd 0x1c01e460586ba)) (q (w 0xff404b809b00f2 0x6f41e1808a8c0f 0xa4c01185128117 0x23c13480970136) (w 0x10bc09d408f878a 0x73a217c4ad078b 0x12b40d285890326 0x64c1da84988327))) (q (q (w 0x18261bf83068327 0x12bc1e8837f0af9 0xc1c07684990306 0x126c0c984a30586) (w 0xdb41af4193885e 0x60c257437f877e 0xdec24d842f87a2 0x12640c5835f0572)) (q (w 0x52c0dc81cf082a 0x62e256837f028a 0xf0c25781830935 0x105424c818b076e) (w 0x5140a581b9039e 0x16c4257418b895a 0x105424d84990306 0x74c0ea81bd0382))))) (q (q (q (q (w 0x12c20c5c4ad0316 0x12cc0c981b987e6 0xeac254418b8316 0x12bc1afc3d10682) (w 0x62e0c984b10316 0x12920c9c18d0151 0xd040fb437b843e 0x16161d985848afb)) (q (w 0x182e0ea838107c1 0x16160c18585095d 0xf0c25783f70965 0x26c010817d077a) (w 0x5f6289806d0102 0x12ba306c3930799 0x12ca307c3f7079a 0x840bb860f037a))) (q (q (w 0x2040be809b072a 0x129c2c280218936 0x10bc289806d0316 0x129c289806d0042) (w 0xfe425840218316 0x10b42b2828482ef 0x94406282b30602 0x1284226827f05b2)) (q (w 0xcc00a8467053e 0x20404384a5006e 0x129c0c1849b011e 0x25c03d809d0316) (w 0x13641e640158042 0x84c11c857c8103 0x110c136827b04f2 0x5425783d10102)))) (q (q (q (w 0x8404e8097003e 0x86019809c802b 0x6ac0e781b707c1 0xed42514033834e) (w 0xfd42594015802a 0x21e01881e08103 0x572047c0850135 0xfd425881a50682)) (q (w 0xf441e685b10966 0x161c1ae85d082fb 0x12cc25881a5035a 0x5f425783f707f2) (w 0x11040e7417d895a 0x5f424c418387b2 0x560c584a7002a 0x5f600e831101b9))) (q (q (w 0x62e04b801f0139 0xc520d3c17901b9 0xd041e541b78612 0xa4e1348292885b) (w 0x732217c24f0711 0x15ec216444d8702 0x5e40be446786ba 0x5f616183e482f3)) (q (w 0x5a224dc2650609 0x6c13c44a18196 0x55c18f451384ee 0x75a18fc16502be) (w 0xc8424e457d80aa 0xcac19d834f09f2 0x15f22c2c43703b6 0xaa415682790a26)))))))) (q (q (q (q (q (q (q (w 0x10ac1da84b68c1f 0x183c27483ad0a0a 0xfba157c2a9055e 0x1b42be442b86ea) (w 0x15e02b80968afb 0x76c2b9460f80aa 0x184606a81648ae7 0x75c05280170165)) (q (w 0x2c00281d68167 0x8d430ac2570c27 0xb0c274461789fa 0x18661d183a70a0a) (w 0x2a40c68191039d 0x10e17280428c37 0x18760c681a30151 0x57c18f83a102e5))) (q (q (w 0x15c2be861d0c3f 0xfcc284461d8afa 0x188e09080da8c43 0x1852190c1db0641) (w 0xfdc0a9461584c2 0x187425b415387f2 0xabc1d383a909d2 0x18960f5827a8c3b)) (q (w 0x189e1b982f307dd 0xd9c1e981a907c1 0x15403981d686cf 0x141e283842880e7) (w 0x2ac019838f0799 0x6ac27e81cf0322 0xce30e8501055e 0x9ea055c2590609)))) (q (q (q (w 0xcc30d46298726 0x9ea019c60f055e 0x9e230dc2790472 0xd404e45e58bca) (w 0x15f430685e48c57 0x19c1d784b68c5b 0x111401985050742 0xcc31681d700e6)) (q (w 0x15c157861d0a02 0x1404157862d00e6 0xc8202bc0330c3a 0x6441f640738666) (w 0xeec1e44197832e 0x1c627e80708777 0x187627483ad0a09 0x185202bc03300ae))) (q (q (w 0xeb4274461589fa 0x9fc02d80b28c5b 0x13a42be82c504f2 0x183c052405b875a) (w 0xff40eb405b80b6 0x16c05c809700aa 0xc0c30b830480ab 0xf4202ac50500aa)) (q (w 0x164c273405b8656 0x4f40d881d28167 0xcc15780548173 0x9c148403380ae) (w 0x8141474055851a 0x75e1a083d080af 0x8160eb83b109e9 0x2d40be80750325))))) (q (q (q (q (w 0x1c11286090586 0x81427483d10586 0xf7a03ac4f10412 0x17641c781f70476) (w 0x5f610482c3079a 0x180c1ae836103ed 0x2a20c9c2c3016a 0x5f42d0818d0162)) (q (w 0x1c16182250326 0x2c627882090002 0xaac12282610011 0x13a20bec303060e) (w 0x1d425b80b1076a 0x64404280be80eb 0x29405482eb0096 0x13a416082c50012))) (q (q (w 0x1c27e82a9075a 0x1d4282817d09e2 0xcc05984f109fa 0xcc018808e80eb) (w 0x10dc02d8320811f 0x76c16c828b084a 0x163424e405b80fa 0x13b4047846d00b6)) (q (w 0x28427c84cf043e 0x46c038405b80ea 0x1140268051032e 0x11b42848451076e) (w 0x93c128802905aa 0x83c2af85730506 0x10e420e84270416 0x7640ed833300e6)))) (q (q (q (w 0x16c42844045853a 0x13614e81db0506 0xda4228814f0715 0x82c18e824f04a2) (w 0x412028c1d903b6 0xe2c1b4832301c6 0x944228814f005a 0x10dc2c281db049e)) (q (w 0x732016c04d084a 0x34408a818d0322 0x13f4082810701ce 0xa40a6832d09ea) (w 0x1614028802d041a 0x134212841b086e 0x139c14e8045093a 0xcc0ec81db00b6))) (q (q (w 0x13e4267821f09da 0x412016c0750142 0x1a42d44045805e 0x1461d484b6809b) (w 0x9e202dc3a70a01 0x57a034c2ad0552 0x1c0548195031a 0xea425b806f00d2)) (q (w 0xb341cc85a680d3 0x141425b8069009a 0x1a627483a30752 0x1a2038c06f09a9) (w 0xb4280803300b6 0xce1b983ee805b 0x166202dc3a709d1 0x2430a4069834a)))))) (q (q (q (q (q (w 0xf54130825700eb 0x13f41ae83df060e 0x1d41708620811f 0xc1c181826104ae) (w 0x9a42c140a589fa 0x1bc0f5827e8163 0x23c05285048167 0x55c137805c811f)) (q (w 0x13d202ec08300c2 0x23e04780a5874a 0x74a071c0090c25 0x41e0a08103026a) (w 0x1d208dc35d0bed 0x8d403ac25709fa 0x23e30c808e8283 0x13b4236807d0515))) (q (q (w 0xb540ed81e505d6 0x38e27e80e2829f 0x504071814f0609 0x15e04680568283) (w 0x38a0a7c26d0c49 0xc1a0bec2df05ca 0x91c1f7418d84c2 0xd3c1e84193848a)) (q (w 0xb04163861c832b 0x1cc27c4197860e 0x7661a6833b09ce 0x81604783cd0a01) (w 0xc1418382e30281 0x13b428485eb08da 0x10dc213821f0b62 0x127403980e50872)))) (q (q (q (w 0xf442c9834f09ce 0x140426780a109f2 0x18b2039c197011e 0xe3c1c982b10576) (w 0x1cc03a8205005a 0xb415880748283 0xb415e8074805b 0x1414102838f0726)) (q (w 0xf22016c0730282 0x39427c83b903b2 0x10941ff843702de 0x1f40d9828b0852) (w 0xb84171850908da 0x5f412284ed01c6 0x76c012802d05aa 0x1cc0478501099e))) (q (q (w 0xb40ca849c805b 0x1cc130808f0a02 0x142416b855e805b 0x109c10f85b109da) (w 0x127427c81d90872 0x133c1e8834f0676 0x164c273802d09e2 0xf4c0d7852e80e7)) (q (w 0xf4c29780a480eb 0xe1a047c0730a02 0x64c1c440a586ee 0x4640a281c10283) (w 0x23c1b984fd07ba 0x141415f82cb01c6 0x13c41fb83f90a12 0x16c0398501005a))))) (q (q (q (q (w 0x14202dc0730a02 0x140401684f102a6 0xc4a016c05b00e6 0xe74028c3170c46) (w 0x1ce132821c80b7 0x52c0a681590571 0xf0c0de81d306fe 0xf1428283f30a12)) (q (w 0x53a047c02d09fa 0xf4c30240e380c6 0xb6206802c829f 0xb6016808f0a01) (w 0x582047c2c304ed 0x1bc095415380de 0x35403081608257 0x1400584ea82b3))) (q (q (w 0x16520bec5230012 0x7406d4197827e 0x2a60c880a8835f 0x646129825d0011) (w 0xf7c09281890229 0x44080412587c6 0x2a405e40198032 0x2f616081e68153)) (q (w 0x7e41b5858b0511 0x70624880948313 0x121a0e2c0cb0389 0xd04076848d0762) (w 0x121a0ecc3d1069e 0x76424980ed074e 0x2e406440ed80d2 0x2e61ff84070942)))) (q (q (q (w 0x15fa064c0d70b81 0x12440ea81cf023a 0x4cc2e941d9834a 0xf4c1db83eb0bb6) (w 0x6cc0e68497023a 0x11940d284910362 0x6540e0848303b2 0xd1c0ae83cc83b7)) (q (w 0x714050848e83cf 0x104421b81e7090a 0x119403e81db02e2 0x120c06581a503b2) (w 0xf4419581950382 0x5c610f84888197 0xefc2e140cb8196 0x17420ecc36d0383))) (q (q (w 0x6940e6852f029a 0xf4c24881ad0922 0x32c24983f7092e 0x7d2065c0ed0916) (w 0xeac24640ed8476 0xf4406584950682 0x79e03785c683b7 0x1052102c26d073d)) (q (w 0x60e0c183d909b6 0x125424883f3092e 0x32e0ed84930196 0x12040c0834f08fd) (w 0x18a41e641db8196 0xd241d9848c8413 0x82e1e880cb0902 0x83606583b30901))))))) (q (q (q (q (q (q (w 0x12140e280b90875 0x123419c8347091e 0x76c105847f041a 0xf44195840d0906) (w 0x7161ba81188173 0x2e40edc3a90925 0xc1a05cc0cb0902 0x5c2105c303048a)) (q (w 0x32c24081db0172 0x32e00e81f48173 0x6320b8c2670609 0xafc11241db858e) (w 0x836037856a83eb 0x83e17b822b05f5 0x8761928391064d 0x16d20acc15702b1))) (q (q (w 0x9b40014225865e 0x93e00585fa8007 0x4a4096840101e1 0x4a611280e5065e) (w 0x54a096c23b07c9 0xe4c1ca817302f2 0x32a0bcc06f079a 0x119c18983150472)) (q (w 0xc440fb426786ba 0x782137c61b003a 0xe8400984d3005e 0xa462a1849e8507) (w 0xaae046808309fd 0x6003800100f1 0x25a010c06b0041 0x54a156c08300c2)))) (q (q (q (w 0x18aa0d3c06f034e 0xfcc20242af80de 0x774168827c8573 0x14d2111c223045e) (w 0x11f2117c2db05b2 0x8be117847105ae 0x15540c183f70ab9 0x1bc141822284fb)) (q (w 0xb1621182888507 0x1502073c0e70201 0x56400142d587e6 0x9ec2e381f685b7) (w 0x18440af83a10c36 0x3f404e42f780de 0xa0a17dc06f01fb 0x6941578105008a))) (q (q (w 0x272022c0d50346 0xec001428381f6 0xa0c06a8105008a 0x3e404e400380de) (w 0xbdc03782fb0006 0x39c08a4003855e 0x88c118802f032e 0x5841d081570bca)) (q (w 0x6940cd81a30006 0xabc03782f70342 0x112c06384588007 0x30c0628448808b) (w 0x8c1474045808a 0x1f40b7401f803e 0x2e401f40238366 0xedc1dc8550807f))))) (q (q (q (q (w 0x1400484f28173 0xe12062c53b0016 0x4b2073c36104be 0x7142e140f98472) (w 0x4140098102825b 0x716074821c82df 0x88e0f6806d04fd 0x8e605083a90aa5)) (q (w 0xf82141c0eb0651 0x187a157c35706b6 0x72c17bc06f0316 0x26a11cc239098e) (w 0xe9c2a94027804e 0x8e611c85230142 0x148a17dc34101b9 0xabc2aa82f7075a))) (q (q (w 0xea426343118396 0x14c04e431d8622 0x103c07a40538136 0x604072816901eb) (w 0x4f401480ff095a 0x3d40b543218656 0x72207ac18101ca 0x14c21e80850b62)) (q (w 0x4440b383210136 0x8e42a581b10226 0x154c1e88311098e 0x103426f4053863a) (w 0x14e18e855300a6 0xf342a982af013d 0x72c0de81750aae 0x148a04fc05307fa)))) (q (q (q (w 0xc8404e806d076a 0x150c00d831a8227 0xa406680cf013a 0x154c19880f501e2) (w 0x1044204811307a2 0x12b40c080e502d6 0x1ec04f84df029a 0xd5c09e805307fa)) (q (w 0x131c11c854b0362 0x3940b440538622 0x15542f183e0813f 0xd6c1d484c70746) (w 0x3362a983570222 0xfaa078c54303ae 0xe942a940f5876e 0xd6c1ac805301ea))) (q (q (w 0xecc26340f581e2 0xf7c1fa85548223 0x89c1ad80c5059e 0x44e1ab8231045a) (w 0x6941698383060d 0x5e40338113039e 0xe541e88231044e 0x3d42ab8053079a)) (q (w 0x1dc0d34053819a 0x3c4029811081eb 0x6bc1894053829a 0x9400a40f1862a) (w 0x20c0318098804b 0x59e2b2855e8227 0xd5c1ac8053070d 0xabc0d2811080a7)))))) (q (q (q (q (q (w 0x5ae1a080528223 0x4460b581110a85 0x44608883ab0aa9 0x14c08883410a85) (w 0xc427b4053819a 0x33604b809b00c2 0x4461ae83430719 0x8520b5c0530b11)) (q (w 0xc4a0bac2650686 0x14c22041a7872e 0x4560298114835f 0x15fa0dec0530491) (w 0x14c20a41c980a6 0x89e02985f2842b 0x146a04ac0530129 0x14c09d422d80a6))) (q (q (w 0x8c6029840a8277 0x16ea08cc0530231 0x14c2eb423980a6 0x1602980048493) (w 0x522157c0530bb9 0x14c004414980a6 0x2e029800a8013 0x17e2188c0530a15)) (q (w 0x14c2d5431b80a6 0x11e0298046863b 0x60a0a5c0530295 0x14c0d6418380a6) (w 0xc8602983c4835b 0x179a045c0530115 0x14c092432380a6 0x65e0298196824b)))) (q (q (q (w 0x93a0c8c0530321 0x14c0e2424f80a6 0x3a602980e8838b 0x1572029c0530259) (w 0x1fc27b412d8306 0xc9e002800c864b 0x1342194c1a502b9 0x13da195c0050016)) (q (w 0x6840d7432f8016 0xce60e981d50663 0x51c10a81af039d 0x1ca19cc339027e) (w 0xc9a039c03b06a2 0x6ba19dc00b0012 0xd3e0e781d5028e 0x6b60d281ad083d))) (q (q (w 0xd5e002800b0885 0x6740d7819703a5 0x10aa1a7c34f0352 0x2a405f41c7838e) (w 0xcba025c0850096 0x1482054c0050012 0x93417a40bf8076 0x8e2197c5b30b86)) (q (w 0x39c1f0838d0266 0xd5a073c36104be 0x2419541338012 0x7540a381c88657) (w 0x65c1184147839e 0x51e0a381a9033a 0x404082834501c1 0xd141ae81a68203))))) (q (q (q (q (w 0x52c0e841a78c0a 0x34606885c086af 0xd6603e82d90509 0x140a1adc3770711) (w 0xbc27b436985de 0x6c076436d806a 0xe540b08317062a 0x47c0ea401b8722)) (q (w 0x35400d83ca81db 0x9940de401b8692 0xda2039c073017e 0xb1c19d40bf85e6) (w 0x21419241bd857a 0xda6039853c864b 0x140a1bfc5070509 0x6ba1c1c2bd058e))) (q (q (w 0x6bc2f0438586ce 0x6a41e98119073f 0xfac12685b2876f 0xd1c1e843bf87a6) (w 0xc2c2bb80f08787 0x5742ea43c58682 0xfae1e6838f0a5e 0x6a40d283c50ba9)) (q (w 0xf6c1e6839107d6 0xdfa1e2c3b5032a 0x5aa1bfc2dd0366 0xc3e0d28069061e) (w 0x6ba10ec36f0439 0x7660ec858706c6 0xdfa1f5c36f0715 0xc84270437f80fa)))) (q (q (q (w 0x47408d81148803 0x4760e781d50262 0xdfc23c4407834a 0x1026203816a86ff) (w 0x36418b440b80d2 0x166425740d983de 0x93c12a838c83df 0xc4c1ea814b03d2)) (q (w 0x14bc08d8397062a 0xde40e041e986ba 0x93e0d284308383 0xfe0578041007d) (w 0x89c270818506fd 0x1512020c15b0276 0x156c1d981cf070a 0x1061e281ef0082))) (q (q (w 0x13241d8811d0a89 0xf1412783c50082 0x6bc0e04041874e 0x7a2057c1190352) (w 0x994088411d8686 0x4ee0e483568223 0x7062a4811d0a31 0x8720f4c11b0295)) (q (w 0x9541f541ef83fe 0x3c408f8314843b 0xd741c783910a5e 0x3e4065424f8682) (w 0x14bc1cb8313062a 0x6da065c34106ba 0xe5c07840f9866e 0x16f414241b787be))))))))) (q (q (q (q (q (q (q (q (w 0x5e00b823c850b 0x12a0f7c33d03dd 0xd041334007800e 0x144c2c981f68097) (w 0x9dc11d83d1061a 0xe3c16183df0726 0x60404f423b879a 0x1e1158006813f)) (q (w 0x12e21683910095 0x8f612a83770715 0x12ea133c0a10989 0x10414c8593076a) (w 0xc4e12783cc861b 0x86a186c30f0619 0x4bc075421b8062 0x3ae19e81ef043a))) (q (q (w 0x13240d2811d02d5 0x10414c8515076a 0xa5c28a8369061a 0x4be18680410532) (w 0x7be14b82990a1d 0xfba086c19f0219 0xe1c1678131054e 0x18141ae834301ce)) (q (w 0x14bc11c837500ea 0xa14011407587a6 0x6d2011c2dd00fa 0xffc0b440e781ca) (w 0x2c19341318852 0x5a617482e10622 0x106097829b0081 0xc2407c811f01e1)))) (q (q (q (w 0x47e01781dc81f3 0x67e15f82cb0265 0x6d615e82c702f9 0x40c0b7812101c1) (w 0xafc165850281c3 0x2400581dc8207 0xcea090c1f303e2 0x23a0b7c2bf0596)) (q (w 0x1400581e103ba 0x82c0fa82610012 0x23e161859d060e 0xf941eb83630275) (w 0xecc2a2413b87c6 0x7fc10d80ea843b 0x3ae15f81030bda 0x462094c12906a9))) (q (q (w 0x7fe0e981d5026a 0x41210dc23d0205 0x53401d835103fe 0x6a40db4105895e) (w 0x46410d835d023a 0xd0c08e819d0296 0x414077821d036f 0xa7c14e851502b6)) (q (w 0x16b4018820083ff 0xefc1c9862500da 0x64e07181eb0326 0x16b41b2826b0011) (w 0x40c111856f04ee 0xe140f580e30326 0x8062c981fe8327 0x65412783b30a21))))) (q (q (q (q (w 0x7fc100815b079a 0x42c06e41ff853a 0xe6c1d0831b00ee 0x4740b2815f021a) (w 0x3d2086c003034a 0x43207ac393072a 0x10426485150b3e 0x7fc14e829f05fe)) (q (w 0x5e60bc83d0821b 0x8062c984bb032a 0x43614e81ff021a 0x2fc08183650add) (w 0x4a411240bf85e6 0xa242a281fb019e 0x145421b84270326 0x5b42b484110826))) (q (q (w 0xd3c25780e50302 0xb642a683e700fa 0xcc081412988f2 0xecc2a2814f017e) (w 0x22c27081290386 0xf6c1fd8447082e 0x762019c3e7021a 0xe22019c033015e)) (q (w 0xafc148408b848a 0x17f41e985810a5e 0xf742178300815f 0x50417a40bf8566) (w 0x4a61f782bf07ba 0xb12019c3a90065 0xddc28a80bf03f2 0x153416b8103020a)))) (q (q (q (w 0x1f4142856c820b 0xac405182788283 0x74a051c3d504d6 0x64e0ce816d8296) (w 0x12bc0c080e50045 0x404031811e8047 0x47e13b851304f2 0x47c1cc86050439)) (q (w 0x4640c98135020a 0x3bc03e815b0352 0x5342dc84630186 0xcc2ad854d0046) (w 0x8c2cc8479021a 0x15342ad810d08f2 0x7240b640238066 0x4160d4819d01df))) (q (q (w 0x145208fc1e90439 0x109c2a281b70abe 0x6c404f84130766 0x51c257811f03a2) (w 0xb5c0ad8023020a 0x10042a680330ab6 0x90c05185028047 0xe2c0e285cf07ba)) (q (w 0x50204fc33f070e 0xb5c051c1b30302 0x27c2578401023f 0xbfc140820f08f2) (w 0x52c0d581a90ab6 0x27e08c8371033a 0x8741ae833701f1 0x27e0ad809f028e)))))) (q (q (q (q (q (w 0x28c20040f98b32 0xb5c23c80f9095e 0xb3409d40a38ab6 0x90c003828281f3) (w 0xe241c78397048a 0x7240df836307c2 0x1e1b7832103a2 0xac07b817f0601)) (q (w 0x3ac28a833504a2 0x31c1f080cf0702 0x7a422a83d70a8a 0x1c09e81510296) (w 0x4ec0c282b30206 0x118c0a384af0642 0x8c04f80a301f2 0x56c086855b05ae))) (q (q (w 0xd7407040078066 0x8e19f80e9070e 0x15b2003c3a9000d 0xae0d9807d0b7e) (w 0xdd4094814f0ae1 0x6740a58115035e 0x15da019c1a50352 0xcc2c383db074a)) (q (w 0x57204fc28105fe 0x6bc197809f035a 0x160415f83d30a5e 0xbfc019858706c6) (w 0x702019c0070502 0x27e03e83a50ad2 0x69404f80030965 0x28e17f8002813f)))) (q (q (q (w 0xe1c06483710229 0xc2419b81e90236 0x15441d2854906ba 0x13340d282ff013e) (w 0x27c09584e4813f 0xcc266822f08fa 0xfdc003810d0502 0x45417781c68067)) (q (w 0x6940d4819d0676 0x2ba04fc1c30c4e 0x17f4313809f074a 0x58c18c409f8386) (w 0xe6c0e681c901ae 0x168429781e9072e 0x6941d2854906ba 0xfdc003809f099a))) (q (q (w 0x1c426440338066 0x16c4003c0070066 0x560c080148067 0xf7c289823304ed) (w 0xae0fc802a80e3 0x2e423b811f0955 0x11d40158510813f 0x11341f0402b8a92)) (q (w 0x27c1d9802a815f 0x56140822f002a 0xae1c78193015d 0x10cc02f8403007d) (w 0x96c05f827b089e 0x8fc093813903ee 0xf740e5811909b2 0x1374159802d0332))))) (q (q (q (q (w 0xb2c0fa832b0482 0x30c2c9838f00e2 0xe4c026840d08b6 0x54235860b079a) (w 0x284140822f0056 0xf341c783d1081a 0x41430540158b26 0xf441c7824f002a)) (q (w 0x17fc1084015879a 0x89c014811907ba 0x1f420c84690136 0x1c40c4816700f6) (w 0xcb40fc84b501ca 0x1034133838f0726 0x4341e682010b26 0x133416b84c3000e))) (q (q (w 0xc4c00a84990066 0x560198007021a 0xae1b5827301e5 0x18140d383d50241) (w 0x1c0ca8014805b 0x540bc8006802b 0x1302003c0150146 0xd6a00ac53d0752)) (q (w 0xce0ce81190296 0x56003808f0029 0x1bc0af403f82d6 0xfc0d2852f0736) (w 0xe9429b4015802a 0x4642cc403f8a7a 0xfe003803e809b 0x17e15f82cb0189)))) (q (q (q (w 0x29408a402d805a 0xe5c1eb80d1032e 0x462038c34506ba 0x1c4297814d014a) (w 0xd741a2802d00e3 0x23c00a8007007e 0x5e41d984c0802b 0x1c00a8537032a)) (q (w 0x1c40bc8312805b 0xd041ae846700be 0x8ec0168007002a 0xea425e4007802a) (w 0xca41d984bc802b 0xb600380410a3e 0x149201fc105044d 0x17e00380410ac2))) (q (q (w 0xb602f802d0799 0x5202fc05f032a 0x14a41e9852f034a 0x104003805f07ee) (w 0x1494025805e80e3 0x104003851d00e2 0xea420384bc8097 0x1494003804100be)) (q (w 0xca038c041000e 0x119c06581b504ae 0x17c025807106ba 0x14a019c0070082) (w 0x1d408e80f10722 0x15e41b383850686 0x14741ed83f70a52 0x93c1e4404b8616))))))) (q (q (q (q (q (q (w 0x14941a3811d034a 0x12c0198041000e 0x1c0208033005a 0xfdc294834f0097) (w 0x104003851d0a4a 0x1e02580330b1a 0x47408881450231 0xb60038033005a)) (q (w 0xb400380730065 0x13c091800e800f 0xb600281e0801f 0xa32019c06d00b5) (w 0xcc13b404b85ce 0x66c0a5403384fe 0x14e1ec82270462 0x16e09783ad0ab1))) (q (q (w 0xc0a02fc135087d 0x10425f4071857a 0x92c1c44075897a 0x1e401e809c813f) (w 0x2961e083e88147 0x20c05181e50009 0xb241638607011a 0xea40de40a3857a)) (q (w 0x9840be40af8706 0xc0c16f820b060e 0xea413085028173 0xb7c1058307043e) (w 0x98419d40bf8606 0x82c16f80bf0187 0x28e05183070606 0x82c183833b04c6)))) (q (q (q (w 0x9c405f830305be 0x2be12c80ae817f 0xc1417283a90705 0x2bc05140c5843e) (w 0x2be05f8271043e 0xc1406282e50379 0x28a057c0bf015e 0xb0c0da82e50156)) (q (w 0x23c05c40a3815e 0x28e20480af0146 0x24c10380ad0015 0x404011800100f2) (w 0x43c0858069011e 0x74c09c85b900be 0x60ed80a3027e 0x20c2d683a90019))) (q (q (w 0x87c00080970316 0x18aa000c0a300d2 0x4fc02f80010032 0xb7c03840018146) (w 0x28c000804c801b 0xf04025400183ca 0xa441d9833a8033 0x774039817502d6)) (q (w 0x1400580090646 0x3400085ef0086 0x361d380148003 0xcea00ac3f50ab1) (w 0x12fa011c2f105da 0xd040284043800e 0x13630d81f68097 0xb7c028c2bb0605))))) (q (q (q (q (w 0x73c11681d480bf 0x1c6036827a80d3 0xbe017803509dd 0x5cc30d81e703ed) (w 0x5ca01ac3cf0726 0xd41a9860d009a 0x16940bc80d501a6 0x9ea01ac4cd0a52)) (q (w 0xd42ad404d84de 0x36c08b80ec806b 0xf0c1c9804d00da 0x37c0ad83cd07a2) (w 0x74104407382b6 0x1ce2ad807300da 0xd403981950ab5 0xea42d240358a52))) (q (q (w 0xaac04b4073806a 0x1cc134827b003a 0x934147401d8a52 0xecc2a440738496) (w 0x24e160818c80f3 0x1572032c26d00c9 0x7429a80070746 0x164c2ad401d806a)) (q (w 0xd615082a30a32 0x108414e821f0a69 0x1c60f680708147 0x2ae1a8803b0b5d) (w 0xa9c12a825f0809 0x1e2057c277042e 0x80c14780af03d6 0x44c04c84ff0b4a)))) (q (q (q (w 0x1e629482690556 0x13fc10280e30ae1 0x2ac03880790062 0xa7c28c853504d2) (w 0x74051855b054a 0x14a201ac0350a52 0x8ec2ae40798b62 0x1e603c85b10a82)) (q (w 0x12c407281310515 0x7e403e82dd004a 0xac0eb85468133 0xf341dc854f01ca) (w 0xc401284b10a2e 0x18c2d184f706da 0x26c04b83fd0052 0x151a012c2710476))) (q (q (w 0x26428b83b30786 0x11ec0ca80298366 0xee4012854f010a 0x1e410f83cd0a66) (w 0x13dc13885a305fe 0xae11d806d00c6 0x58423d80290995 0x17c4026807f0692)) (q (w 0x2740c5821303ba 0xac012827b0a9e 0x13641c983950772 0xf441e6853309c6) (w 0x8ec03c821f081a 0xcea012c2ff04e2 0xa61538245046a 0x132c10f802500e9)))))) (q (q (q (q (q (w 0xae0eb84c30756 0x13608480070995 0x172a03ac2570185 0x13401584c10b62) (w 0xe9c03cc4c90057 0x2161fc84ca80ff 0x2660a2811903d1 0xfe426680a50995)) (q (w 0x402140a387ee 0x2ac05184c08157 0x2be0218029048e 0xdf41e083b703a9) (w 0xa41fb80a3099a 0x2bc0de84c10086 0xaec03a4029810a 0xe9c25e80290982))) (q (q (w 0xdc043402980f2 0x1341fb84c8806f 0x2ac260404d87b6 0xbc4052404d809a) (w 0xedc1f2407586e6 0x4942db408786c2 0xf4c02180a506ea 0x28c04380228147)) (q (w 0x13426680430782 0x5bc03f84bc8047 0x10c04240238046 0x133403a80228087) (w 0x1e41fc83f70996 0xc1401483028047 0x10e14080428053 0xfa2026c06d031d)))) (q (q (q (w 0xf4c1f681250272 0x18c036822880f3 0xaec160813280ff 0xaec1608502810b) (w 0x28e1d3805a810f 0x29624d82a70b39 0x2be041808d09e5 0x5e428883b10a19)) (q (w 0x2e625d819503ae 0xeea028c2e300a1 0x65425840bf869a 0x39c050854e8187) (w 0x95c05440c58532 0xec42a340c784c2 0x132a065c1d70193 0x32c29340cf876a))) (q (q (w 0x149a028c0c700a2 0xbac05482c1019e 0x144183830505c6 0x6cc062405180a6) (w 0x103423d84e3030e 0x1574061821f0a66 0x9429380510b62 0x145a012c5930a2e)) (q (w 0xe9c2ac40518b26 0x142062c0250187 0x31e06184b1066a 0x30c06384350a8d) (w 0x153c1998050818f 0x14625880c3018e 0x31e2a780a10185 0xf2c1c880d90199))))) (q (q (q (q (w 0x32406780c3068e 0x159c2af407b80f6 0x14fc03d851703f2 0x31c0728051018a) (w 0x15a428b40518962 0xa5c06380510962 0x30c1e180c50a7e 0xb5c09640518192)) (q (w 0x31429f80cf00a2 0xef421680c880a3 0x654061805109c6 0xdb404e40518186) (w 0x79c028852705b6 0x14fa03dc0510a4e 0x5e42ac40c384fa 0x964024804e818b))) (q (q (w 0x5c06182bb0242 0xf410680650286 0xfc426985e909ee 0x1ec04b8281016e) (w 0xbdc0d085e30316 0x5e04e80510a4e 0x12602683a10bd1 0x27400b847b064a)) (q (w 0x5e04b80510a4e 0x814300818b09ed 0x13400b80c4809b 0x5e03d80510a4e) (w 0x136046808309ed 0x13e13582bb0b05 0x14cc1f88067002d 0x274024804d064a)))) (q (q (q (w 0x5e03780970316 0x13ea026c21f0ab1 0x144299804d002e 0xa200bc0170a4e) (w 0x1302014c09302d2 0x10e01584c90086 0x10c25f80230981 0x12f2014c0290047)) (q (w 0xac2648029074e 0x8e05580228053 0xa4011817b0999 0xea4011c02b0992) (w 0x102c047800c8053 0xae0c18022801b 0x14ca021c2e10605 0x8a026c00d0746))) (q (q (w 0x102c0144065842a 0x13429583f90a66 0x13620580228053 0x171203dc1a50045) (w 0xfd4028408f85e2 0xecc05c40ab8082 0x164c1e883410a22 0x2e61d38528816f)) (q (w 0x117204ac0950045 0x8a2061c2b5056e 0xeac28f40118022 0xeb402840c5875a) (w 0xcc412440418082 0x57c0114051855e 0x94c0c8802c818f 0x2401640c984ba)))))))) (q (q (q (q (q (q (q (w 0x32e0cf83e2805b 0x202066c1a30045 0xdea040c4a70b62 0x20604084b1000e) (w 0x20411d835f0961 0x75c1d884a88103 0x8a040c0810946 0x92c1f440cf82f2)) (q (w 0x3461e082f10ac6 0x9a406883b70195 0xf4c00384a50782 0x12cc04084af02ee) (w 0x22604480968197 0x32c068c3a70945 0x212065c081095e 0x34e182830705d2))) (q (q (w 0x4ca028c0510045 0x34c12b80850086 0x12cc06584a70126 0x10e04084af01a2) (w 0xfcc021408587ee 0xce0f580328197 0x6e2068c081095d 0x20425780430002)) (q (w 0x32c2588007094a 0x129a021c081095e 0x10e0688043010a 0x8a040c1570045) (w 0x584011406780ce 0x32e0cd8022810b 0x8a068c1a10045 0x594011406f80de)))) (q (q (q (w 0x186030802281a7 0x8a035c06b0045 0x11bc01140d582aa 0x3660b9802281af) (w 0x8a06dc5df0045 0x135401140df8492 0x3961f8802281c3 0x8a074c2050045)) (q (w 0xc74011407780ee 0x11e023802281d7 0x8a059c0b30045 0x17401140ed863e) (w 0x3c60a9802280bb 0x8a058c0b10045 0xc01140f382b2 0x3de15680228007))) (q (q (w 0x8a010c0210045 0x79c01140f985b6 0x41619c80228203 0x8a00dc01b0045) (w 0x3d40114109861e 0x14e029802281eb 0x8a025c15b0095 0x5c011404f809e)) (q (w 0x42e2308022802f 0xca011c0490045 0x16c298403382b6 0x16e15480a68093) (w 0x29e15382350a05 0x2205ec2690179 0x2341018295015a 0x88c031827703ba))))) (q (q (q (q (w 0x9a413c80bd04d2 0x2c041829480c7 0x2b603182c10576 0x9d410b801f0021) (w 0x442ba82288023 0xb9402b81fd04d2 0x4613280ad00c6 0x2a40ef80190571)) (q (w 0x440438009000a 0xaec16080ad017e 0x4613480630586 0x82a00cc3950109) (w 0x18e110822b05a6 0x1bc079802f0139 0xa40678530805f 0x641e6402f805e))) (q (q (w 0x14b408485f4810b 0x75c298852d0766 0x35403440878a62 0xa6014808680d3) (w 0x12e2054c0070a61 0xb42056c0e3006e 0xd0c01940bd846a 0x8d412a802c8067)) (q (w 0xcc05680e304d6 0x8dc121802c8067 0x7ac1a585910432 0x38c01b826b073a) (w 0x1c043402d815a 0xb60168032806f 0xbc00380670179 0x2b4064802d0166)))) (q (q (q (w 0x38c1d0826b04d2 0x86401d804a800f 0x38c0ef85ad03c6 0x1c03881eb01b2) (w 0x9c10c402d8686 0x7ac1a1802d0062 0x7ac00380d90752 0x340008036800f)) (q (w 0x2bc1018292801b 0x3a403b801103ba 0x36c080800701ea 0x11142f8401184d2) (w 0xa4008826900de 0x32c02d805c8023 0x2c407681dd019a 0x9e037808901b6))) (q (q (w 0x42016c06f0315 0x36c016802703e6 0xfcc29e40118052 0x14f2016c21f004f) (w 0x1ac04e402f843e 0xb41cf85408063 0x1ec0688065002e 0x4c06b810b0032)) (q (w 0xb6014806b0062 0xc617380eb07d9 0x14a4019c3f30a49 0x6401883ad0077) (w 0x27400b80130216 0x1ac016821f01c2 0x5a00cc0110052 0xfcc27f402d87e6)))))) (q (q (q (q (q (w 0x3dc00b85ad0056 0x31a018c21f0002 0xac2a0404b80f6 0x204025801707e6) (w 0x6401884f300c2 0x64018802f0052 0xe9c29e40198052 0xa4008851d043e)) (q (w 0x5c10f8286805f 0xfcc05c40318002 0x26c00f82e70097 0xc40008017011a) (w 0xa40088019005e 0x5a008c3f90003 0x460088019809a 0x156c00cc3f50031))) (q (q (w 0x440008029043e 0x20c04685ac8003 0x601580008023 0x149200fc59b0a79) (w 0xa6140804b0092 0xbe29b80ab0a91 0xc60698069018d 0x1502025c0e70aa1)) (q (w 0x18c17e4027804e 0xa0404880e90056 0x126c066807b0002 0xc404b8053014a) (w 0xbea026c5c70316 0xf4404e80850026 0x165a009c03101a2 0x3a00ec01d01e2)))) (q (q (q (w 0x9ec30d812104b2 0x8402780f101ba 0x344019801c801f 0x12200ec07b002e) (w 0x3c00e8021874e 0x1440a480df026e 0x244072805900ca 0x34406680010502)) (q (w 0x62c00980310196 0x2ec0e9400f812e 0x25c007817102a2 0x760158528801f) (w 0xc403d80170066 0x62c01e40338026 0xca011c09d0046 0x414080130042))) (q (q (w 0x3e026800f0046 0x212009c0a30001 0xea010c3d101fa 0x3ec118809101f2) (w 0x192011c0d10502 0x3e40144033820e 0x5c00082810122 0x3fc0e981c900f6)) (q (w 0x27404b80230066 0x5c06880010316 0x3c010801300f6 0x3c0828031009a) (w 0x1594128858e801f 0x117c06084528027 0x9a010c04508e6 0x8e28e8003019e))))) (q (q (q (q (w 0x9e1fa83f90ab5 0x9a014c0390139 0x8c01485c9019e 0x3c018807b002e) (w 0x12c05b40238056 0x1f41fc855b0142 0x13942a0803508fa 0x14e40f780e6804f)) (q (w 0x14f40508593016e 0x135c239807d07e6 0xa4021802707ea 0x5c0a881d30362) (w 0xac007803100f6 0x8e02380010046 0xc406580d101dd 0x5c1fc82d4804f))) (q (q (w 0xc4007802b00f6 0xc403d8017003e 0x33a00fc02b001e 0x4c1ac40038006) (w 0xfd4272845708fa 0xa04117829d0186 0xbc00d80428027 0x6cc03e83b101ce)) (q (w 0x147423985390532 0xc009854109ae 0x7c05080b70b26 0xac01180270042) (w 0x1ec00b80cd0002 0xe04a800f0062 0x2e2006c00d0059 0xc037800d0056)))) (q (q (q (w 0x940eb80c4801b 0x3e001806f0212 0x400780a30b3d 0x1472006c00d0006) (w 0xc037800d0032 0x104001806f003a 0xecc2a340018002 0xe00083d10682)) (q (w 0xc1e3821f006d 0x22001c001075e 0x2006c2cb057e 0xea42d6400f8752) (w 0x29a009c0010006 0x7cc2e64017848a 0x15c006857a8033 0x22a006c26900aa))) (q (q (w 0x26400682f9049a 0x90c04f400d86ba 0x2400580128037 0x79402f8093000a) (w 0x1e42fe808e800b 0x2603a81030782 0x1512005c06d0031 0xb2c1d9827703e2)) (q (w 0xa3c00b83888027 0x4400d80b500e6 0x2c04c835d00fe 0xfc1d98545001a) (w 0xf9c0fa80130a06 0x14f400a852504d2 0x240dd400b876a 0x1492004c00b0ab6))))))) (q (w 0x26004800b876a 0x1600480050015 0x2c00280070439 0x2a42ac40058006) (w 0x3c00183af000a 0x2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2570404 : (runProg 5 (evenMask 217) (s2570404,get4 s2570404 0) p2570404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h64 h76 h80 h81 h92 h96 h108 h120
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1798,Z3341,(R u65 Z19 65)⟩,⟨(R u76 Z541 76),Z2170,Z3983,(R u76 Z541 76)⟩,⟨(R Z1036 u92 92),Z2457,Z4097,(R Z1036 u92 92)⟩,⟨Z1396,(R u120 Z2898 120),Z1396,Z1396⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1889 101),Z3707,(R u65 Z117 65)⟩,⟨Z622,Z2234,Z4022,Z622⟩,⟨(R u85 Z1109 85),(R (R Z2618 u49 49) u59 59),Z4117,(R u85 Z1109 85)⟩,⟨(R u96 Z1537 96),(R u121 Z2944 121),(R u96 Z1537 96),(R u96 Z1537 96)⟩⟩,⟨⟨Z262,Z1958,Z3861,Z262⟩,⟨Z779,Z2366,Z4041,Z779⟩,⟨(R u120 Z1215 120),(R u120 Z2684 120),Z4140,(R u120 Z1215 120)⟩,⟨(R u96 Z1588 96),(R u121 Z3037 121),(R u96 Z1588 96),(R u96 Z1588 96)⟩⟩,⟨⟨(R u76 Z488 76),(R u120 Z2051 120),Z3956,(R u76 Z488 76)⟩,⟨(R Z934 u81 81),Z2411,Z4062,(R Z934 u81 81)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u120 Z2793 120),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z3206 u122 122) u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1818,Z3512,(R u65 Z27 65)⟩,⟨(R u76 Z545 76),(R Z2195 u59 59),Z3997,(R u76 Z545 76)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2516 121),Z4101,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1475 85),(R (R u120 Z2909 120) u128 128),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z141,(R u101 Z1894 101),Z3724,Z141⟩,⟨(R Z669 u69 69),(R u101 Z2311 101),Z4026,(R Z669 u69 69)⟩,⟨(R u21 Z1130 21),Z2646,Z4123,(R u21 Z1130 21)⟩,⟨(R u96 Z1541 96),(R u58 (R u57 Z2950 57) 58),(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨Z336,(R u101 Z1995 101),Z3896,Z336⟩,⟨(R u21 (R u1 Z836 1) 21),Z2371,Z4047,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u96 Z1222 96),Z2688,Z4147,(R u96 Z1222 96)⟩,⟨Z1605,(R (R (R Z3099 u108 108) u122 122) u128 128),Z1605,Z1605⟩⟩,⟨⟨(R u76 Z498 76),(R u121 Z2093 121),Z3964,(R u76 Z498 76)⟩,⟨Z969,Z2416,Z4081,Z969⟩,⟨(R (R Z1363 u25 25) u59 59),Z2806,(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,⟨Z1750,(R Z3258 u128 128),Z1750,Z1750⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1843,Z3577,(R u65 Z63 65)⟩,⟨Z564,(R Z2219 u108 108),Z4006,Z564⟩,⟨(R u85 Z1068 85),Z2583,Z4106,(R u85 Z1068 85)⟩,⟨(R u85 Z1487 85),(R u121 Z2936 121),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u76 Z176 76),(R u101 Z1901 101),Z3763,(R u76 Z176 76)⟩,⟨Z703,Z2325,Z4032,Z703⟩,⟨(R u85 Z1157 85),Z2656,Z4130,(R u85 Z1157 85)⟩,⟨Z1553,(R u58 (R u57 Z2954 57) 58),Z1553,Z1553⟩⟩,⟨⟨(R Z404 u80 80),Z2029,Z3904,(R Z404 u80 80)⟩,⟨Z922,Z2379,Z4052,Z922⟩,⟨(R u120 (R u96 Z1228 96) 120),(R u120 Z2692 120),Z4153,(R u120 (R u96 Z1228 96) 120)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩⟩,⟨⟨Z502,Z2117,Z3971,Z502⟩,⟨Z1011,Z2425,Z4085,Z1011⟩,⟨(R (R Z1367 u25 25) u59 59),(R u120 Z2839 120),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨Z1755,(R Z3262 u128 128),Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1868 u108 108),Z3652,(R u65 Z69 65)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z2225,Z4017,(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u85 Z1104 85),(R Z2592 u122 122),Z4113,(R u85 Z1104 85)⟩,⟨Z1500,(R u121 Z2940 121),Z1500,Z1500⟩⟩,⟨⟨(R u76 Z184 76),(R u101 Z1936 101),Z3791,(R u76 Z184 76)⟩,⟨Z763,Z2348,Z4037,Z763⟩,⟨(R u85 Z1170 85),Z2675,Z4134,(R u85 Z1170 85)⟩,⟨(R u96 Z1583 96),(R u121 Z3027 121),(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩,⟨⟨(R u65 Z447 65),Z2046,Z3940,(R u65 Z447 65)⟩,⟨Z929,Z2389,Z4057,Z929⟩,⟨(R u121 Z1274 121),(R u101 (R u85 Z2742 85) 101),Z4165,(R u121 Z1274 121)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z3144 121),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z510,(R (R Z2166 u108 108) u122 122),Z3978,Z510⟩,⟨Z1018,Z2432,Z4089,Z1018⟩,⟨(R Z1389 u92 92),Z2850,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z1773,(R u64 Z3276 64),Z1773,Z1773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1800,Z3458,(R u65 Z21 65)⟩,⟨(R u76 Z542 76),(R (R Z2191 u41 41) u59 59),Z3985,(R u76 Z542 76)⟩,⟨(R Z1037 u92 92),(R (R (R Z2484 u80 80) u108 108) u128 128),Z4098,(R Z1037 u92 92)⟩,⟨Z1398,(R u120 Z2904 120),Z1398,Z1398⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1890 101),Z3716,(R u65 Z118 65)⟩,⟨(R Z665 u69 69),Z2235,Z4023,(R Z665 u69 69)⟩,⟨(R u85 Z1110 85),(R (R Z2620 u49 49) u59 59),Z4119,(R u85 Z1110 85)⟩,⟨(R u96 Z1538 96),(R u58 (R u57 Z2947 57) 58),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1985 101),Z3866,(R Z298 u69 69)⟩,⟨Z781,Z2367,Z4042,Z781⟩,⟨(R u96 Z1216 96),(R u120 Z2685 120),Z4143,(R u96 Z1216 96)⟩,⟨(R u96 Z1589 96),(R u121 Z3038 121),(R u96 Z1589 96),(R u96 Z1589 96)⟩⟩,⟨⟨(R u76 Z489 76),Z2052,Z3958,(R u76 Z489 76)⟩,⟨Z936,Z2412,Z4063,Z936⟩,⟨(R Z1339 u122 122),(R u120 Z2794 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z3207 u122 122) u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1839,Z3515,(R u65 Z32 65)⟩,⟨(R u76 Z546 76),(R (R Z2196 u41 41) u59 59),Z3999,(R u76 Z546 76)⟩,⟨(R u85 Z1060 85),Z2541,Z4102,(R u85 Z1060 85)⟩,⟨(R u85 Z1478 85),(R (R u120 Z2910 120) u128 128),(R u85 Z1478 85),(R u85 Z1478 85)⟩⟩,⟨⟨Z160,(R u101 Z1895 101),Z3756,Z160⟩,⟨(R Z670 u69 69),(R u101 Z2317 101),Z4027,(R Z670 u69 69)⟩,⟨(R u21 Z1133 21),Z2647,Z4124,(R u21 Z1133 21)⟩,⟨(R u96 Z1542 96),(R u58 (R u57 Z2951 57) 58),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨Z344,(R u101 Z1996 101),Z3897,Z344⟩,⟨(R u21 (R u1 Z842 1) 21),Z2372,Z4048,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z2689,Z4149,(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u96 Z1634 96),(R (R (R Z3100 u92 92) u122 122) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩⟩,⟨⟨(R u76 Z499 76),(R u121 Z2096 121),Z3965,(R u76 Z499 76)⟩,⟨(R Z983 u81 81),Z2417,Z4082,(R Z983 u81 81)⟩,⟨(R (R Z1364 u25 25) u59 59),(R Z2830 u56 56),(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,⟨Z1752,(R Z3259 u128 128),Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1860,Z3578,(R u65 Z64 65)⟩,⟨(R u76 Z593 76),(R Z2220 u108 108),Z4011,(R u76 Z593 76)⟩,⟨(R u85 Z1073 85),(R Z2588 u122 122),Z4109,(R u85 Z1073 85)⟩,⟨(R u85 Z1488 85),(R u121 Z2937 121),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u101 (R Z1904 u69 69) 101),Z3764,(R u76 Z178 76)⟩,⟨(R Z719 u80 80),Z2329,Z4033,(R Z719 u80 80)⟩,⟨(R u85 Z1159 85),Z2657,Z4131,(R u85 Z1159 85)⟩,⟨Z1572,(R u58 (R u57 Z2955 57) 58),Z1572,Z1572⟩⟩,⟨⟨(R u65 Z434 65),Z2042,Z3909,(R u65 Z434 65)⟩,⟨Z923,Z2380,Z4053,Z923⟩,⟨(R u121 Z1265 121),Z2693,Z4157,(R u121 Z1265 121)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R u121 Z3132 121),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128)⟩⟩,⟨⟨Z503,(R Z2139 u41 41),Z3972,Z503⟩,⟨Z1013,Z2428,Z4086,Z1013⟩,⟨Z1384,(R u120 Z2840 120),Z1384,Z1384⟩,⟨Z1758,(R u64 Z3265 64),Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1869 u108 108),Z3656,(R u65 Z70 65)⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z2226,Z4018,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,⟨(R u85 Z1105 85),(R Z2593 u122 122),Z4114,(R u85 Z1105 85)⟩,⟨(R u96 Z1527 96),(R u121 Z2941 121),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R u76 Z187 76),(R u101 Z1937 101),Z3792,(R u76 Z187 76)⟩,⟨Z769,Z2356,Z4038,Z769⟩,⟨Z1180,(R u120 Z2678 120),Z4136,Z1180⟩,⟨(R u96 Z1584 96),(R u121 Z3028 121),(R u96 Z1584 96),(R u96 Z1584 96)⟩⟩,⟨⟨(R u65 Z450 65),(R u120 Z2047 120),Z3945,(R u65 Z450 65)⟩,⟨(R Z930 u81 81),Z2392,Z4058,(R Z930 u81 81)⟩,⟨Z1288,(R u101 (R u85 Z2746 85) 101),Z4166,Z1288⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3158,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z512,(R (R Z2167 u108 108) u122 122),Z3979,Z512⟩,⟨Z1027,Z2433,Z4090,Z1027⟩,⟨(R Z1390 u92 92),(R u120 Z2892 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z1782,(R u64 (R (R Z3286 u32 32) u56 56) 64),Z1782,Z1782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1809,Z3508,(R u65 Z23 65)⟩,⟨(R u76 Z543 76),(R (R Z2193 u41 41) u59 59),Z3993,(R u76 Z543 76)⟩,⟨(R Z1040 u92 92),(R (R (R Z2486 u80 80) u108 108) u128 128),Z4099,(R Z1040 u92 92)⟩,⟨Z1403,(R (R u120 Z2906 120) u128 128),Z1403,Z1403⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1891 101),Z3721,(R u65 Z128 65)⟩,⟨(R Z666 u69 69),Z2240,Z4024,(R Z666 u69 69)⟩,⟨(R u85 Z1111 85),Z2643,Z4121,(R u85 Z1111 85)⟩,⟨(R u96 Z1539 96),(R u58 (R u57 Z2948 57) 58),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨Z331,(R u101 Z1986 101),Z3881,Z331⟩,⟨Z786,Z2368,Z4043,Z786⟩,⟨(R u120 (R u96 Z1217 96) 120),(R u120 Z2686 120),Z4145,(R u120 (R u96 Z1217 96) 120)⟩,⟨Z1592,(R u121 Z3041 121),Z1592,Z1592⟩⟩,⟨⟨Z495,(R u120 Z2054 120),Z3961,Z495⟩,⟨Z945,Z2413,Z4064,Z945⟩,⟨(R (R Z1340 u92 92) u122 122),Z2796,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z1726,(R (R Z3210 u122 122) u128 128),Z1726,Z1726⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1840,Z3524,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u76 Z547 76),(R Z2217 u108 108),Z4001,(R u76 Z547 76)⟩,⟨(R u85 Z1062 85),Z2579,Z4103,(R u85 Z1062 85)⟩,⟨(R u85 Z1481 85),(R (R u120 Z2911 120) u128 128),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z173,(R u101 Z1896 101),Z3758,Z173⟩,⟨Z694,(R u101 Z2320 101),Z4029,Z694⟩,⟨(R u21 Z1144 21),Z2650,Z4125,(R u21 Z1144 21)⟩,⟨Z1544,(R u58 (R u57 Z2952 57) 58),Z1544,Z1544⟩⟩,⟨⟨(R Z401 u80 80),(R u101 Z1998 101),Z3900,(R Z401 u80 80)⟩,⟨Z883,Z2374,Z4049,Z883⟩,⟨(R u120 (R u96 Z1226 96) 120),(R u120 Z2690 120),Z4151,(R u120 (R u96 Z1226 96) 120)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩⟩,⟨⟨(R u76 Z500 76),(R u121 Z2100 121),Z3967,(R u76 Z500 76)⟩,⟨(R Z985 u81 81),Z2420,Z4083,(R Z985 u81 81)⟩,⟨(R (R Z1365 u25 25) u59 59),(R u120 Z2837 120),(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩,⟨Z1753,(R Z3260 u128 128),Z1753,Z1753⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1865 u108 108),Z3579,(R u65 Z65 65)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R Z2221 u108 108),Z4013,(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2589 u122 122),Z4111,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u85 Z1490 85),(R u121 Z2938 121),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u101 Z1933 101),Z3784,(R u76 Z181 76)⟩,⟨(R Z723 u80 80),Z2341,Z4034,(R Z723 u80 80)⟩,⟨(R u85 Z1166 85),Z2663,Z4132,(R u85 Z1166 85)⟩,⟨(R u96 Z1580 96),(R u58 (R u57 Z2956 57) 58),(R u96 Z1580 96),(R u96 Z1580 96)⟩⟩,⟨⟨(R u65 Z437 65),(R u120 Z2043 120),Z3915,(R u65 Z437 65)⟩,⟨Z924,Z2382,Z4055,Z924⟩,⟨(R u121 Z1268 121),(R u37 (R u21 Z2716 21) 37),Z4159,(R u121 Z1268 121)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R u121 Z3137 121),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128)⟩⟩,⟨⟨Z504,Z2161,Z3973,Z504⟩,⟨Z1014,Z2430,Z4087,Z1014⟩,⟨Z1386,(R u120 Z2841 120),Z1386,Z1386⟩,⟨Z1760,(R u64 Z3267 64),Z1760,Z1760⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1870 u108 108),Z3658,(R u65 Z71 65)⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z2228,Z4020,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,⟨(R u85 Z1106 85),(R (R Z2615 u49 49) u59 59),Z4115,(R u85 Z1106 85)⟩,⟨(R u96 Z1530 96),(R u121 Z2942 121),(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨Z190,(R u101 Z1938 101),Z3818,Z190⟩,⟨(R Z772 u80 80),Z2358,Z4039,(R Z772 u80 80)⟩,⟨Z1182,(R u120 Z2679 120),Z4138,Z1182⟩,⟨(R u96 Z1586 96),(R u121 Z3029 121),(R u96 Z1586 96),(R u96 Z1586 96)⟩⟩,⟨⟨Z455,Z2048,Z3950,Z455⟩,⟨(R Z932 u81 81),Z2401,Z4059,(R Z932 u81 81)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u120 Z2790 120),Z4167,(R (R Z1336 u92 92) u122 122)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3204,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z531,(R Z2168 u122 122),Z3980,Z531⟩,⟨Z1031,Z2434,Z4092,Z1031⟩,⟨(R Z1391 u92 92),(R u120 Z2895 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z1796,Z3335,Z1796,Z1796⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1814,Z3510,(R u65 Z25 65)⟩,⟨(R u76 Z544 76),(R (R Z2194 u41 41) u59 59),Z3995,(R u76 Z544 76)⟩,⟨(R Z1041 u92 92),(R (R (R Z2487 u80 80) u108 108) u128 128),Z4100,(R Z1041 u92 92)⟩,⟨Z1409,(R (R u120 Z2907 120) u128 128),Z1409,Z1409⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1892 101),Z3722,(R u65 Z129 65)⟩,⟨(R Z668 u69 69),(R u101 Z2304 101),Z4025,(R Z668 u69 69)⟩,⟨Z1129,Z2645,Z4122,Z1129⟩,⟨(R u96 Z1540 96),(R u58 (R u57 Z2949 57) 58),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z334,(R u101 Z1987 101),Z3887,Z334⟩,⟨Z792,Z2369,Z4045,Z792⟩,⟨(R u96 Z1219 96),Z2687,Z4146,(R u96 Z1219 96)⟩,⟨Z1599,Z3052,Z1599,Z1599⟩⟩,⟨⟨(R u76 Z497 76),(R u120 Z2057 120),Z3963,(R u76 Z497 76)⟩,⟨Z968,Z2414,Z4079,Z968⟩,⟨Z1341,Z2797,Z1341,Z1341⟩,⟨Z1749,Z3211,Z1749,Z1749⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1842,Z3572,(R u65 Z62 65)⟩,⟨(R u76 Z548 76),(R Z2218 u108 108),Z4003,(R u76 Z548 76)⟩,⟨(R u85 Z1066 85),Z2580,Z4105,(R u85 Z1066 85)⟩,⟨(R u85 Z1482 85),(R u121 Z2935 121),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u101 Z1898 101),Z3760,(R u76 Z175 76)⟩,⟨Z697,(R u101 Z2322 101),Z4031,Z697⟩,⟨(R u85 Z1156 85),Z2651,Z4128,(R u85 Z1156 85)⟩,⟨Z1545,(R u58 (R u57 Z2953 57) 58),Z1545,Z1545⟩⟩,⟨⟨(R Z403 u80 80),Z2011,Z3902,(R Z403 u80 80)⟩,⟨Z898,Z2377,Z4051,Z898⟩,⟨(R u120 Z1227 120),(R u120 Z2691 120),Z4152,(R u120 Z1227 120)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R (R (R Z3102 u92 92) u108 108) u122 122),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128)⟩⟩,⟨⟨(R u76 Z501 76),(R u121 Z2106 121),Z3970,(R u76 Z501 76)⟩,⟨Z989,Z2424,Z4084,Z989⟩,⟨(R Z1366 u59 59),(R u120 Z2838 120),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z1754,(R Z3261 u128 128),Z1754,Z1754⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1866 u108 108),Z3620,(R u65 Z68 65)⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z2224,Z4015,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,⟨(R u85 Z1103 85),(R Z2591 u122 122),Z4112,(R u85 Z1103 85)⟩,⟨(R u85 Z1493 85),(R u121 Z2939 121),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u76 Z182 76),(R u101 Z1934 101),Z3789,(R u76 Z182 76)⟩,⟨Z724,Z2345,Z4036,Z724⟩,⟨(R u85 Z1169 85),(R u120 Z2674 120),Z4133,(R u85 Z1169 85)⟩,⟨(R u96 Z1582 96),(R u121 Z3026 121),(R u96 Z1582 96),(R u96 Z1582 96)⟩⟩,⟨⟨(R u65 Z443 65),(R u120 Z2045 120),Z3917,(R u65 Z443 65)⟩,⟨Z927,Z2388,Z4056,Z927⟩,⟨(R u121 Z1271 121),(R u101 (R u85 Z2736 85) 101),Z4161,(R u121 Z1271 121)⟩,⟨Z1659,(R u121 Z3138 121),Z1659,Z1659⟩⟩,⟨⟨Z505,(R (R Z2164 u108 108) u122 122),Z3974,Z505⟩,⟨Z1015,Z2431,Z4088,Z1015⟩,⟨(R Z1388 u92 92),(R u120 Z2842 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z1761,(R u64 Z3270 64),Z1761,Z1761⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u37 (R Z1888 u5 5) 37),Z3668,(R u65 Z116 65)⟩,⟨Z621,Z2229,Z4021,Z621⟩,⟨(R u85 Z1107 85),(R (R Z2616 u49 49) u59 59),Z4116,(R u85 Z1107 85)⟩,⟨Z1533,(R u121 Z2943 121),Z1533,Z1533⟩⟩,⟨⟨Z261,(R u101 Z1941 101),Z3830,Z261⟩,⟨(R Z775 u80 80),Z2361,Z4040,(R Z775 u80 80)⟩,⟨(R u96 Z1213 96),(R u120 Z2680 120),Z4139,(R u96 Z1213 96)⟩,⟨(R u96 Z1587 96),(R u121 Z3036 121),(R u96 Z1587 96),(R u96 Z1587 96)⟩⟩,⟨⟨Z459,(R u120 Z2049 120),Z3952,Z459⟩,⟨(R Z933 u81 81),Z2409,Z4060,(R Z933 u81 81)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u120 Z2791 120),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z3205 u122 122) u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z2169 u108 108) u122 122),Z3981,(R u76 Z539 76)⟩,⟨Z1034,Z2435,Z4094,Z1034⟩,⟨(R Z1392 u92 92),(R u120 Z2897 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z1797,Z3339,Z1797,Z1797⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2570404 ok2570404)
