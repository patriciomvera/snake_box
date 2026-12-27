import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2598598 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3473719) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342749209) (lf 17046683755) (lf 35736342749209) (lf 35736342749209)) (lf 864796144299262110) (lf 69825498701911)) (node (node (lf 92918464454789) (lf 3408249) (lf 92918464454789) (lf 92918464454789)) (lf 88859811120685952352403462) (lf 8486430125394151096454) (lf 2040049)) (node (node (lf 83418980840616371454885892) (lf 136349911810076) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737416572945) (lf 62128917192781) (lf 1040505)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (lf 16845873339) (lf 136904298930391) (lf 141303956119745))) (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (lf 88521357631641) (lf 106115557171361) (lf 122610245099679)) (node (node (lf 112709673787525) (lf 85771570872336) (lf 112709673787525) (lf 112709673787525)) (lf 385069) (lf 1695949) (lf 68727060930637)) (node (node (lf 117110136283269) (lf 1335350) (lf 117110136283269) (lf 117110136283269)) (lf 132503030800529) (lf 123709085556881) (lf 16980599003)) (node (node (lf 51131384569877) (lf 16912449603) (lf 51131384569877) (lf 51131384569877)) (lf 68723839311901) (lf 6376104027) (lf 3416479))) (node (node (node (lf 4764803079) (lf 3424597) (lf 4764803079) (lf 4764803079)) (lf 106113677861009) (lf 1614019) (lf 1585320401323032608)) (node (node (lf 113810124955783) (lf 85772107743256) (lf 113810124955783) (lf 113810124955783)) (lf 11879686285) (lf 14832771277) (lf 69826572574823)) (node (node (lf 84023517546408279781031942) (lf 126455112319016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996995749) (lf 1744981) (lf 1139548160517701820)) (node (node (lf 8117414157133615939732) (lf 14227955796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472877) (lf 53332555702301) (lf 3473689))) (node (node (node (lf 22541666164743) (lf 3539297) (lf 22541666164743) (lf 22541666164743)) (lf 99517413531813) (lf 13758931077) (lf 1941701)) (node (node (lf 12013756563) (lf 138548666662936) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 14027448519) (lf 1974385)) (node (node (lf 1261025489527668744) (lf 14362001462) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614280873) (lf 1540282755446259734) (lf 141304359002337)) (node (node (lf 105014032031895) (lf 15772418144) (lf 105014032031895) (lf 105014032031895)) (lf 35738356211743) (lf 139103322218653) (lf 3424553)))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 1597573) (lf 1597573)) (node (lf 53330676293663) (lf 139654083887216) (lf 53330676293663) (lf 53330676293663)) (lf 11806208975238779502624) (lf 69825498701855)) (node (node (lf 110512261111941) (lf 3506553) (lf 110512261111941) (lf 110512261111941)) (lf 783718705347707014) (lf 1477224663142154308) (lf 2039977)) (node (node (lf 99516339626131) (lf 105563719991326) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783081) (lf 62128917192721) (lf 1040487)) (node (node (lf 102815008792731) (lf 13423370312) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150620029082) (lf 123709622493385) (lf 9482770506746634698944))) (node (node (node (lf 9463472261) (lf 3424585) (lf 9463472261) (lf 9463472261)) (lf 88521357598865) (lf 141300197728417) (lf 140202699579551)) (node (node (lf 112710479093893) (lf 105562780467216) (lf 112710479093893) (lf 112710479093893)) (lf 1532077) (lf 1794255) (lf 16980517101)) (node (node (lf 1237015) (lf 14362632278) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 132506252353681) (lf 2072701)) (node (node (lf 88521223397525) (lf 116561655005256) (lf 88521223397525) (lf 88521223397525)) (lf 68723570745373) (lf 14967070875) (lf 3293453))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (lf 8265006124671624773776) (lf 46734412161093) (lf 123709890961617)) (node (node (lf 82209907429036952849072136) (lf 10200989720) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992653) (lf 15906480325) (lf 110621361574202983892762670)) (node (node (lf 118208171548823) (lf 13087703092) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163571364) (lf 186923151433748) (lf 1720444884026638398)) (node (node (lf 1302559) (lf 138552693194836) (lf 1302559) (lf 1302559)) (lf 139100905971869) (lf 105181121517887267174711324) (lf 3490077))) (node (node (node (lf 40133852209157) (lf 3342701) (lf 40133852209157) (lf 40133852209157)) (lf 99517413499013) (lf 56630151028807) (lf 129757540286628)) (node (node (lf 15944596496403) (lf 98966515908636) (lf 15944596496403) (lf 15944596496403)) (lf 12819226767) (lf 14966972615) (lf 1657386792661942320)) (node (node (lf 119307280507017) (lf 1925174) (lf 119307280507017) (lf 119307280507017)) (lf 136902151184537) (lf 119311441649815) (lf 141304358969537)) (node (node (lf 7010483411371519295630) (lf 139653010145376) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 69823350956063) (lf 139103053652125) (lf 3162411)))) (node (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (lf 35736342732817) (lf 1441187619047604256) (lf 123710025195679)) (node (node (lf 6198790635083801870468) (lf 3391869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1333091880732508196) (lf 1477224663142137864) (lf 16174882985)) (node (node (lf 99516339658901) (lf 123155906297886) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849681) (lf 114912858284177) (lf 843831)) (node (node (lf 837756402579759250) (lf 14362894422) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311931) (lf 119311307448473) (lf 3187075))) (node (node (node (lf 10000375941) (lf 3162443) (lf 10000375941) (lf 10000375941)) (lf 123705863954577) (lf 7121298999747529801888) (lf 53332690051153)) (node (node (lf 918828892453707908) (lf 116557896908816) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288703013) (lf 1679437) (lf 139104396091565)) (node (node (lf 17044108140551) (lf 1925283) (lf 17044108140551) (lf 17044108140551)) (lf 1482805) (lf 8855446076609906933904) (lf 208915598639164)) (node (node (lf 121506572230805) (lf 13422649416) (lf 121506572230805) (lf 121506572230805)) (lf 139101174472891) (lf 53332555817045) (lf 3490065))) (node (node (node (lf 10134610055) (lf 3211615) (lf 10134610055) (lf 10134610055)) (lf 1368227) (lf 117111747322053) (lf 8302034753247350751392)) (node (node (lf 7674638256168252850316) (lf 116558433779736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1433647) (lf 15906480269) (lf 140203773452495)) (node (node (lf 711652314142883974) (lf 12080472116) (lf 711652314142883974) (lf 711652314142883974)) (lf 846777897163456660) (lf 119311307415701) (lf 140203773386943)) (node (node (lf 34636696870935) (lf 14362173526) (lf 34636696870935) (lf 34636696870935)) (lf 9298023808194401697948) (lf 139103053766869) (lf 3293473))) (node (node (node (lf 40134926082057) (lf 3375473) (lf 40134926082057) (lf 40134926082057)) (lf 6641602578041397330052) (lf 118211393167559) (lf 1071983720075411622)) (node (node (lf 15944596496389) (lf 13087506460) (lf 15944596496389) (lf 15944596496389)) (lf 1450033) (lf 16040714383) (lf 9445818464107209818288)) (node (node (lf 101715094446217) (lf 17046683702) (lf 101715094446217) (lf 101715094446217)) (lf 1116994424494424216) (lf 972895731106496662) (lf 141304224751857)) (node (node (lf 8191210140627843072142) (lf 136354877866086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 96114251522628260181950494) (lf 9298167940976811278492) (lf 3326251)))) (node (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (lf 53328528744465) (lf 106115691389105) (lf 140202833862863)) (node (node (lf 42333143965709) (lf 3539325) (lf 42333143965709) (lf 42333143965709)) (lf 1333091880732491784) (lf 14564270217) (lf 1941739)) (node (node (lf 117110136316053) (lf 138549069316126) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607917) (lf 123709085556937) (lf 17249018041)) (node (node (lf 981886983952621714) (lf 15436636262) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221977629) (lf 136904298930329) (lf 3260675))) (node (node (node (lf 13221666949) (lf 3293515) (lf 13221666949) (lf 13221666949)) (lf 123705863938201) (lf 9445602264933327044768) (lf 12986944728738600452128)) (node (node (lf 96217938927759) (lf 131951059927056) (lf 96217938927759) (lf 96217938927759)) (lf 7315234853) (lf 7315497029) (lf 15906480301)) (node (node (lf 47830433718279) (lf 17046986878) (lf 47830433718279) (lf 47830433718279)) (lf 169328347742228) (lf 14295916691) (lf 141304224522429)) (node (node (lf 121508719763613) (lf 139651399532616) (lf 121508719763613) (lf 121508719763613)) (lf 106115557138605) (lf 53332555767885) (lf 3277079))) (node (node (node (lf 13355901063) (lf 3440993) (lf 13355901063) (lf 13355901063)) (lf 29139809902597) (lf 117111478853765) (lf 9445746396616225063072)) (node (node (lf 1812127763) (lf 10201423896) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 7449747535) (lf 9372026984762366017742)) (node (node (lf 10330320810210796666888) (lf 548918) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115288703145) (lf 972894631594852500) (lf 1153061708313116862)) (node (node (lf 88521357615255) (lf 138552827412566) (lf 88521357615255) (lf 88521357615255)) (lf 35738356244535) (lf 139103322218709) (lf 3227943))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (lf 30239321546759) (lf 118210990497927) (lf 1892521)) (node (node (lf 46730922074117) (lf 123155772080156) (lf 46730922074117) (lf 46730922074117)) (lf 62126769446959) (lf 62127843434569) (lf 1859795)) (node (node (lf 7969822190145161576596) (lf 117660629778496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4094124059) (lf 119311441764553) (lf 141304224686273)) (node (node (lf 18144022470673) (lf 16643981419) (lf 18144022470673) (lf 18144022470673)) (lf 140200686117039) (lf 53332690034775) (lf 3506485))))) (node (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 53328528793625) (lf 17047576702) (lf 53328528793625) (lf 53328528793625)) (lf 1144019871287689390) (lf 53332690001951)) (node (node (lf 110510650499205) (lf 3424633) (lf 110510650499205) (lf 110510650499205)) (lf 96218610196615) (lf 1646665) (lf 1974473)) (node (node (lf 86321931657363) (lf 138548935098396) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446953) (lf 62128917192777) (lf 991335)) (node (node (lf 32437673631771) (lf 136352327729216) (lf 32437673631771) (lf 32437673631771)) (lf 12819325083) (lf 123709622509721) (lf 141303419248833))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (lf 88521357631633) (lf 141300197728441) (lf 140202699612319)) (node (node (lf 95118293082253) (lf 86871082516496) (lf 95118293082253) (lf 95118293082253)) (lf 483373) (lf 1679555) (lf 68727060930605)) (node (node (lf 6641530511650192507012) (lf 1597603) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132504104607889) (lf 132505178579089) (lf 16980598971)) (node (node (lf 85837127537679366701088780) (lf 16913031292) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 33538661785629) (lf 1558297154291458074) (lf 3449251))) (node (node (node (lf 2617368583) (lf 3473749) (lf 2617368583) (lf 2617368583)) (lf 123705863905425) (lf 1630403) (lf 123710025212121)) (node (node (lf 927837190414786694) (lf 86871619387416) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906250925) (lf 15906513101) (lf 62129856897103)) (node (node (lf 87421443301523) (lf 136350717116456) (lf 87421443301523) (lf 87421443301523)) (lf 99517816152213) (lf 51132995510293) (lf 1153060608667254972)) (node (node (lf 8117414157133615939724) (lf 15772319828) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472861) (lf 68725987057693) (lf 3490073))) (node (node (node (lf 40133852209159) (lf 3178861) (lf 40133852209159) (lf 40133852209159)) (lf 11611218085) (lf 14295801989) (lf 1941669)) (node (node (lf 14161240211) (lf 139648178307096) (lf 14161240211) (lf 14161240211)) (lf 12819226791) (lf 14966989007) (lf 1657386792662171728)) (node (node (lf 88520954929301) (lf 15033172022) (lf 88520954929301) (lf 88520954929301)) (lf 136901614280857) (lf 122610110882003) (lf 141304359002305)) (node (node (lf 105014032031887) (lf 131956428636256) (lf 105014032031887) (lf 105014032031887)) (lf 69823350956087) (lf 139103053717709) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3326269) (lf 1204359) (lf 1204359)) (node (lf 18143888220177) (lf 138555109113976) (lf 18143888220177) (lf 18143888220177)) (lf 1441187619047702576) (lf 105785658223678075989245982)) (node (node (lf 92919001391241) (lf 3539321) (lf 92919001391241) (lf 92919001391241)) (lf 1035923583082487970) (lf 12101424440460528091144) (lf 1646761)) (node (node (lf 117108525670547) (lf 109961766567966) (lf 117108525670547) (lf 117108525670547)) (lf 97318524493969) (lf 101553310987325458780586000) (lf 1040471)) (node (node (lf 120407194837147) (lf 14227767363) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 136904298930389) (lf 9482770504547611443392))) (node (node (node (lf 10000343173) (lf 3457353) (lf 10000343173) (lf 10000343173)) (lf 106113677910169) (lf 106115288670369) (lf 140202699514015)) (node (node (lf 112711552966797) (lf 9664225296) (lf 112711552966797) (lf 112711552966797)) (lf 1433763) (lf 1794243) (lf 16175177933)) (node (node (lf 17044108140563) (lf 15033720928) (lf 17044108140563) (lf 17044108140563)) (lf 12550840499) (lf 8855446076609906966728) (lf 68726792364093)) (node (node (lf 103914654638235) (lf 117661166649416) (lf 103914654638235) (lf 103914654638235)) (lf 95509714816837451367415836) (lf 14698569883) (lf 3326221))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (lf 303139) (lf 46734143692805) (lf 141302345474265)) (node (node (lf 82209907429036952849055752) (lf 105563317338136) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906349229) (lf 13758931085) (lf 132507192058063)) (node (node (lf 118207768879239) (lf 109963242962996) (lf 118207768879239) (lf 118207768879239)) (lf 846777897163571348) (lf 186922681532436) (lf 141304358887647)) (node (node (lf 18144022454295) (lf 139652204838996) (lf 18144022454295) (lf 18144022454295)) (lf 139100905906333) (lf 123709890978005) (lf 3522845))) (node (node (node (lf 22541666230281) (lf 3211631) (lf 22541666230281) (lf 22541666230281)) (lf 12148121765) (lf 43435608825863) (lf 1892455)) (node (node (lf 29138736029715) (lf 10469425180) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 16040714439) (lf 1657386792527724592)) (node (node (lf 88520954912905) (lf 16107044918) (lf 88520954912905) (lf 88520954912905)) (lf 136901614182553) (lf 122609976533143) (lf 141304358904033)) (node (node (lf 8191075032088930599054) (lf 15435915366) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 34638576148511) (lf 9298167940976811344076) (lf 3244331)))) (node (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (lf 53328528777233) (lf 1441187618913386528) (lf 123710025162959)) (node (node (lf 7379454313395251101828) (lf 3416479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10920688686960707141640) (lf 13490512069) (lf 1117024664419893416)) (node (node (lf 117108525703317) (lf 126454441230366) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766697) (lf 132506252353743) (lf 712759)) (node (node (lf 981871590655615122) (lf 15033172035) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860085) (lf 136903762026649) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (lf 123708011454623) (lf 9445602264933595545776) (lf 53332690051105)) (node (node (lf 1171471) (lf 117657408552976) (lf 1171471) (lf 1171471)) (lf 4094042157) (lf 6241787981) (lf 132507057627309)) (node (node (lf 30238650343447) (lf 16643981347) (lf 30238650343447) (lf 30238650343447)) (lf 33538661720085) (lf 8855446076609772716176) (lf 1711436585126035516)) (node (node (lf 121508719730843) (lf 131954818023496) (lf 121508719730843) (lf 121508719730843)) (lf 103916399665309) (lf 68725987057755) (lf 3522833))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (lf 1466531) (lf 13758963909) (lf 9445746397716005191840)) (node (node (lf 7674638256168252850312) (lf 117657945423896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719399) (lf 8707854109071898083468) (lf 140203773452463)) (node (node (lf 1253401) (lf 136351522422836) (lf 1253401) (lf 1253401)) (lf 34638307581975) (lf 121510330671253) (lf 1153061709118554334)) (node (node (lf 52231030431767) (lf 15772336214) (lf 52231030431767) (lf 52231030431767)) (lf 9298023808194401632412) (lf 121510733455517) (lf 3178789))) (node (node (node (lf 84122371432583) (lf 3408241) (lf 84122371432583) (lf 84122371432583)) (lf 1368103) (lf 127007486189767) (lf 1974503)) (node (node (lf 29139004497941) (lf 109961632350236) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622121) (lf 8781650092566125265038) (lf 2056419)) (node (node (lf 119309428007049) (lf 12885450816) (lf 119309428007049) (lf 119309428007049)) (lf 1116998273120665752) (lf 999917878962077846) (lf 141304224751841)) (node (node (lf 8191210140077751713934) (lf 138553901154406) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115691405471) (lf 9298154428528259072156) (lf 3391797)))) (node (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (lf 53330676293657) (lf 106115691389089) (lf 123710025097375)) (node (node (lf 9887797121270329483268) (lf 3359103) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 101716705222823) (lf 7969930299079227113608) (lf 1958123)) (node (node (lf 99516339626117) (lf 139648580960286) (lf 99516339626117) (lf 99516339626117)) (lf 132503030833297) (lf 132505178579145) (lf 16711884985)) (node (node (lf 1286173) (lf 16107044931) (lf 1286173) (lf 1286173)) (lf 68723839311925) (lf 136903761928345) (lf 3293443))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (lf 106113677893777) (lf 9445602263833815416992) (lf 1585320401457348640)) (node (node (lf 113810124972175) (lf 136349106503696) (lf 113810124972175) (lf 113810124972175)) (lf 7315365933) (lf 5167947789) (lf 139104127393965)) (node (node (lf 47832447000599) (lf 98967321215016) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136010772) (lf 14698602707) (lf 1153060609606910172)) (node (node (lf 121506572181645) (lf 117661971955796) (lf 121506572181645) (lf 121506572181645)) (lf 106115557138589) (lf 68725987057749) (lf 3375385))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (lf 29140078338053) (lf 13490495621) (lf 1892579)) (node (node (lf 10134659219) (lf 15771828248) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 6375989319) (lf 9372026984762366017710)) (node (node (lf 1261025489527685140) (lf 1597494) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115288703129) (lf 990909030104334484) (lf 1148555359906676926)) (node (node (lf 105014166282395) (lf 139652339056726) (lf 105014166282395) (lf 105014166282395)) (lf 35738356244511) (lf 123709890928797) (lf 3309863))) (node (node (node (lf 110511187370119) (lf 3506545) (lf 110511187370119) (lf 110511187370119)) (lf 56628540153895) (lf 127008023109831) (lf 16175128777)) (node (node (lf 46732801155093) (lf 126454307012636) (lf 46732801155093) (lf 46732801155093)) (lf 35737416605737) (lf 62128917192783) (lf 1859763)) (node (node (lf 7969822186296669536392) (lf 123158187999296) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228341787) (lf 136903762043093) (lf 141304224555201)) (node (node (lf 35736342749213) (lf 16644923512) (lf 35736342749213) (lf 35736342749213)) (lf 140200686117023) (lf 69825498701915) (lf 3522869))))) (node (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 35736342749201) (lf 136355548954736) (lf 35736342749201) (lf 35736342749201)) (lf 1581121) (lf 69825498701903)) (node (node (lf 92919001325701) (lf 3449251) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774343) (lf 40136939708425) (lf 1974441)) (node (node (lf 99516071190675) (lf 139648446742556) (lf 99516071190675) (lf 99516071190675)) (lf 62125695639569) (lf 53331750363153) (lf 991319)) (node (node (lf 50029859676187) (lf 138551351017536) (lf 50029859676187) (lf 50029859676187)) (lf 12550824091) (lf 119311441666201) (lf 9482770506747171700960))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (lf 106113677910173) (lf 106115557105825) (lf 140202699579599)) (node (node (lf 112710479126669) (lf 10939924496) (lf 112710479126669) (lf 112710479126669)) (lf 10994736881380318609442) (lf 1794253) (lf 13429734148749316948012)) (node (node (lf 7822122132367603810436) (lf 13423108168) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7084346957107568115856) (lf 132506252353737) (lf 17114816731)) (node (node (lf 85837127663781805736280084) (lf 17046683715) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810925) (lf 14967087323) (lf 3514795))) (node (node (node (lf 2617434119) (lf 3490133) (lf 2617434119) (lf 2617434119)) (lf 123708011454617) (lf 1728707) (lf 123710025212113)) (node (node (lf 927837191354310790) (lf 10939990040) (lf 927837191354310790) (lf 927837191354310790)) (lf 12684992677) (lf 14027432077) (lf 62129856897071)) (node (node (lf 118207768879251) (lf 138549740404776) (lf 118207768879251) (lf 118207768879251)) (lf 103916265447573) (lf 186923151433796) (lf 2089087)) (node (node (lf 8117414155484147122316) (lf 131955623329876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103915996946589) (lf 68725718556749) (lf 3522841))) (node (node (node (lf 40134925950983) (lf 3244397) (lf 40134925950983) (lf 40134925950983)) (lf 99517145063557) (lf 7822338331541218279556) (lf 1613989)) (node (node (lf 7748434236364146507923) (lf 86871887822876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745419407) (lf 16040730831) (lf 1657386792662171696)) (node (node (lf 88520954929289) (lf 15435874358) (lf 88520954929289) (lf 88520954929289)) (lf 106115288604825) (lf 119311441748119) (lf 141304358969585)) (node (node (lf 122608365592731) (lf 136354475212896) (lf 122608365592731) (lf 122608365592731)) (lf 35738356146207) (lf 121510330736797) (lf 3506473)))) (node (node (node (node (lf 1335431) (lf 3277119) (lf 1335431) (lf 1335431)) (node (lf 35736342732825) (lf 139654620758136) (lf 35736342732825) (lf 35736342732825)) (lf 1441187619047702560) (lf 123710025195735)) (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (lf 1035920284480454790) (lf 1477220814650114056) (lf 16712081609)) (node (node (lf 117110136283283) (lf 116558836432926) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783057) (lf 123709085573321) (lf 1040439)) (node (node (lf 120407060603027) (lf 14228676692) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 123709622493337) (lf 9482761497348356702400))) (node (node (node (lf 11074084997) (lf 3490121) (lf 11074084997) (lf 11074084997)) (lf 123705863954585) (lf 141300197695665) (lf 9371954918371161129118)) (node (node (lf 918828891648401540) (lf 13087408144) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532079) (lf 1925339) (lf 16175177901)) (node (node (lf 30238247673875) (lf 15435874339) (lf 30238247673875) (lf 30238247673875)) (lf 12148170899) (lf 8855378520966094717072) (lf 208915598770268)) (node (node (lf 86322065875085) (lf 123158724870216) (lf 86322065875085) (lf 86322065875085)) (lf 106115557187765) (lf 9224371956933029675162) (lf 3326223))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (lf 319523) (lf 11953832472922519257092) (lf 123709890961569)) (node (node (lf 6493974569610265067656) (lf 13087473688) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 15906611405) (lf 140203907735759)) (node (node (lf 118208171532435) (lf 116560312827956) (lf 118208171532435) (lf 118208171532435)) (lf 828761849185206420) (lf 1531274456545656852) (lf 141304358887615)) (node (node (lf 52229017165847) (lf 123159664394326) (lf 52229017165847) (lf 52229017165847)) (lf 7084401006900703232156) (lf 139103322218715) (lf 3359007))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 40133852274697) (lf 40133852274697)) (lf 11611185285) (lf 98531217785703672605851654) (lf 61029808136231)) (node (node (lf 46730922074131) (lf 105563585773596) (lf 46730922074131) (lf 46730922074131)) (lf 16040452239) (lf 13893165199) (lf 132507192107185)) (node (node (lf 101715631349909) (lf 16643981366) (lf 101715631349909) (lf 101715631349909)) (lf 864792845361676440) (lf 999917878962176198) (lf 141304358904001)) (node (node (lf 8191210140627843104918) (lf 15772467302) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638307647519) (lf 8265136760400524181660) (lf 3260715)))) (node (node (node (node (lf 873787397950718084) (lf 3440961) (lf 873787397950718084) (lf 873787397950718084)) (lf 53330676293661) (lf 106115691421881) (lf 140202833862871)) (node (node (lf 7379454317793297612932) (lf 3441021) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1333088032240467976) (lf 13490512009) (lf 893035)) (node (node (lf 99516071190661) (lf 131951999451166) (lf 99516071190661) (lf 99516071190661)) (lf 97318390276241) (lf 123709085573265) (lf 2039929)) (node (node (lf 981886983952629915) (lf 15033983072) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860061) (lf 136904298930377) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (lf 88521223381137) (lf 9445602264933595545760) (lf 53332689952801)) (node (node (lf 9961593105863934074886) (lf 123154966773776) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315267629) (lf 7315529805) (lf 16980484301)) (node (node (lf 47830836387863) (lf 16644333688) (lf 47830836387863) (lf 47830836387863)) (lf 169328817643556) (lf 14430150867) (lf 1711436585126035516)) (node (node (lf 103914654638229) (lf 136352864600136) (lf 103914654638229) (lf 103914654638229)) (lf 139100906021045) (lf 53332555816989) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (lf 1351717) (lf 112713432342661) (lf 9445746397716005126304)) (node (node (lf 7674638256168252833928) (lf 123155503644696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 1695823) (lf 131407143362735)) (node (node (lf 13745439023113) (lf 139650057355316) (lf 13745439023113) (lf 13745439023113)) (lf 4228309031) (lf 990910679573217476) (lf 1153061709118554302)) (node (node (lf 86440483642843358226989070) (lf 131955757547606) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 9298023808193998979228) (lf 139103053766813) (lf 3227941))) (node (node (node (lf 92918464454791) (lf 3441009) (lf 92918464454791) (lf 92918464454791)) (lf 30239724216359) (lf 113812943986823) (lf 2040039)) (node (node (lf 46731190542357) (lf 116558702215196) (lf 46731190542357) (lf 46731190542357)) (lf 26941189333009) (lf 1712209) (lf 2056403)) (node (node (lf 6789122479188201341064) (lf 109964048269376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 999917328870719638) (lf 141304224751809)) (node (node (lf 1318945) (lf 139653412798566) (lf 1318945) (lf 1318945)) (lf 140200686117051) (lf 9298167940976408625308) (lf 3424565)))) (node (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (lf 53330676293649) (lf 141300197744817) (lf 140202833862815)) (node (node (lf 86321394720901) (lf 3383707) (lf 86321394720901) (lf 86321394720901)) (lf 97318121808009) (lf 647245) (lf 2056427)) (node (node (lf 117108525670533) (lf 12080930868) (lf 117108525670533) (lf 117108525670533)) (lf 106114751733905) (lf 114912724066449) (lf 140754200232120)) (node (node (lf 18143888236565) (lf 16643981379) (lf 18143888236565) (lf 18143888236565)) (lf 35738221912093) (lf 8265118743802991411352) (lf 3326211))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123705863938193) (lf 565315) (lf 12986944728738600452128)) (node (node (lf 113811198713999) (lf 138548129792016) (lf 113811198713999) (lf 113811198713999)) (lf 11879686309) (lf 7315628109) (lf 9298240007368015970476)) (node (node (lf 30238650327059) (lf 11274731560) (lf 30238650327059) (lf 30238650327059)) (lf 1387141674136010772) (lf 14430134419) (lf 1153060609606910140)) (node (node (lf 6936696433977169445004) (lf 123159530176596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472885) (lf 53332555767837) (lf 3408153))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10773096719422698307588) (lf 14295867589) (lf 1859781)) (node (node (lf 10403094675) (lf 131951596797976) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 7449731143) (lf 8855513644349823500462)) (node (node (lf 1261021641035644936) (lf 13422362678) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136902151184565) (lf 990910679573102740) (lf 141304359002361)) (node (node (lf 122606352326811) (lf 126458870415456) (lf 122606352326811) (lf 122606352326811)) (lf 69823350956091) (lf 139103322218701) (lf 3375401))) (node (node (node (lf 110512261111943) (lf 3539313) (lf 110512261111943) (lf 110512261111943)) (lf 56627600613383) (lf 118211393151111) (lf 16175128745)) (node (node (lf 46732801187861) (lf 15771861020) (lf 46732801187861) (lf 46732801187861)) (lf 62125695672361) (lf 53331750395977) (lf 1728691)) (node (node (lf 7969822190145161576584) (lf 126456722931776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819341499) (lf 119311441764505) (lf 141303956250849)) (node (node (lf 53328528793629) (lf 16912449643) (lf 53328528793629) (lf 53328528793629)) (lf 140200551866527) (lf 53332690034719) (lf 3359031))))) (node (node (node (node (node (lf 1335429) (lf 3244349) (lf 1335429) (lf 1335429)) (node (lf 53328528793617) (lf 138554572243056) (lf 53328528793617) (lf 53328528793617)) (lf 35738356260913) (lf 53332689936415)) (node (node (lf 110511187370117) (lf 3473785) (lf 110511187370117) (lf 110511187370117)) (lf 127005338427527) (lf 44535120453641) (lf 2040009)) (node (node (lf 117108257235091) (lf 10603642910) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446929) (lf 62127843385361) (lf 991287)) (node (node (lf 87421711769747) (lf 139650862661696) (lf 87421711769747) (lf 87421711769747)) (lf 16845856923) (lf 136903762043033) (lf 9482770506747171700928))) (node (node (node (lf 4630814725) (lf 3408201) (lf 4630814725) (lf 4630814725)) (lf 123705863954589) (lf 141300197728433) (lf 122609976598687)) (node (node (lf 95118293049477) (lf 9664118800) (lf 95118293049477) (lf 95118293049477)) (lf 1433773) (lf 1695939) (lf 13429788191944845393964)) (node (node (lf 7822230220957683957892) (lf 14228414548) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8855301943827497320616) (lf 123709085524113) (lf 17114816699)) (node (node (lf 85837127663781805736230924) (lf 17047249022) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570810909) (lf 14832853147) (lf 3547567))) (node (node (node (lf 4764917767) (lf 3539285) (lf 4764917767) (lf 4764917767)) (lf 123708011454609) (lf 1613893) (lf 123710025113761)) (node (node (lf 1187857) (lf 98966247473176) (lf 1187857) (lf 1187857)) (lf 11611185293) (lf 14832738501) (lf 69826572574767)) (node (node (lf 87421443301511) (lf 12080037940) (lf 87421443301511) (lf 87421443301511)) (lf 103915996881045) (lf 1531274456545656852) (lf 69826438225983)) (node (node (lf 8117414157133615890572) (lf 136353669906516) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905971885) (lf 68725718556701) (lf 3440925))) (node (node (node (lf 22541666164741) (lf 3309933) (lf 22541666164741) (lf 22541666164741)) (lf 12148088997) (lf 1630279) (lf 15906414757)) (node (node (lf 1220629) (lf 10940022812) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 14027448463) (lf 13577312605488510795824)) (node (node (lf 101715631349911) (lf 876598) (lf 101715631349911) (lf 101715631349911)) (lf 136902151184553) (lf 122610110881943) (lf 141304358969569)) (node (node (lf 105014031999119) (lf 138553498501216) (lf 105014031999119) (lf 105014031999119)) (lf 69823350956079) (lf 139103053717661) (lf 3522857)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 53328528777241) (lf 139654889193596) (lf 53328528777241) (lf 53328528777241)) (lf 11806208975238779502624) (lf 140202833862875)) (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 1477224663142154248) (lf 16712081577)) (node (node (lf 86321931657349) (lf 117658348077086) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607919) (lf 132505178595529) (lf 843863)) (node (node (lf 120409073885339) (lf 14362001475) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026781) (lf 136903762026697) (lf 3162371))) (node (node (node (lf 13221568645) (lf 3539273) (lf 13221568645) (lf 13221568645)) (lf 106113677910161) (lf 141300197630113) (lf 1843297)) (node (node (lf 918828892453732493) (lf 109960827043856) (lf 918828892453732493) (lf 918828892453732493)) (lf 1053944579064430754) (lf 1053962173398220994) (lf 139104396091597)) (node (node (lf 47830433718291) (lf 15436374118) (lf 47830433718291) (lf 47830433718291)) (lf 837768498751226002) (lf 8855446076609906966672) (lf 208915598770236)) (node (node (lf 103914386186389) (lf 126457259802696) (lf 103914386186389) (lf 103914386186389)) (lf 106115557187741) (lf 1810525) (lf 3457297))) (node (node (node (lf 13355786375) (lf 3277149) (lf 13355786375) (lf 13355786375)) (lf 1351843) (lf 11953868503918561476612) (lf 9445746397716005191888)) (node (node (lf 7674566190327676371080) (lf 109961363914776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8707709976289488437388) (lf 14832738445) (lf 140203907735727)) (node (node (lf 118208171532423) (lf 126455917625396) (lf 118208171532423) (lf 118208171532423)) (lf 846776247694688404) (lf 1531274456545656852) (lf 141304358756543)) (node (node (lf 52231030448159) (lf 126458199326806) (lf 52231030448159) (lf 52231030448159)) (lf 9298023808194401697964) (lf 123709890977949) (lf 3522847))) (node (node (node (lf 40134926016521) (lf 3342703) (lf 40134926016521) (lf 40134926016521)) (lf 12148056197) (lf 98531217821735768159698950) (lf 16040911047)) (node (node (lf 46732801122323) (lf 10469531676) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715618958) (lf 16040845519) (lf 16175194289)) (node (node (lf 119307817394325) (lf 16912449590) (lf 119307817394325) (lf 119307817394325)) (lf 1116998273120764072) (lf 999917878962176150) (lf 141304358772929)) (node (node (lf 8191210140627843104910) (lf 131956831289446) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 69823216672799) (lf 9298167940976811344028) (lf 3309867)))) (node (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (lf 35736342700049) (lf 106115691421857) (lf 123710025162911)) (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (lf 1333091880732508168) (lf 14027399305) (lf 909419)) (node (node (lf 117108257235077) (lf 136350046027806) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766673) (lf 132505178595473) (lf 3080313)) (node (node (lf 981886983818403986) (lf 15435874371) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977645) (lf 123709622395033) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3260747) (lf 11074183301) (lf 11074183301)) (lf 106113677893785) (lf 9445602264933595480224) (lf 1585320401457348688)) (node (node (lf 87420906365063) (lf 126453501706256) (lf 87420906365063) (lf 87420906365063)) (lf 4094009381) (lf 6241755205) (lf 16980484269)) (node (node (lf 30238247673863) (lf 16912769148) (lf 30238247673863) (lf 30238247673863)) (lf 169328817643540) (lf 14698586323) (lf 139105067180253)) (node (node (lf 121506840682645) (lf 138551887888456) (lf 121506840682645) (lf 121506840682645)) (lf 139100906021021) (lf 68725718605909) (lf 3211543))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (lf 29140078370853) (lf 14295834821) (lf 9445746397715736690848)) (node (node (lf 1543675923) (lf 126454038577176) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 6376005711) (lf 140203773255855)) (node (node (lf 18143619751945) (lf 12885426230) (lf 18143619751945) (lf 18143619751945)) (lf 1396149973036613654) (lf 990910679573217428) (lf 1153061709118423230)) (node (node (lf 86441664234464075638292494) (lf 136353804124246) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1564735) (lf 123709890928845) (lf 3309861))) (node (node (node (lf 110510650499207) (lf 3457393) (lf 110510650499207) (lf 110510650499207)) (lf 56628003282983) (lf 127008023060679) (lf 1892553)) (node (node (lf 29138736029701) (lf 117658213859356) (lf 29138736029701) (lf 29138736029701)) (lf 62125695688745) (lf 53331750412361) (lf 2056371)) (node (node (lf 7969714099905612644488) (lf 116561118134336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228358203) (lf 123709622509781) (lf 141304224686305)) (node (node (lf 18144022470681) (lf 16107044971) (lf 18144022470681) (lf 18144022470681)) (lf 106115691307167) (lf 1826911) (lf 3473717)))) (node (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (lf 87045020344130017658339344) (lf 141300197744801) (lf 140202699612375)) (node (node (lf 95117487743109) (lf 83572547584016) (lf 95117487743109) (lf 95117487743109)) (lf 6789194545579406164104) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 117110136348821) (lf 442403) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607913) (lf 132506252353741) (lf 17114833147)) (node (node (lf 33537050976269) (lf 16644595832) (lf 33537050976269) (lf 33537050976269)) (lf 68723839311917) (lf 9150593986187708924056) (lf 3350935))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (lf 123708011454621) (lf 581699) (lf 1585320401457250336)) (node (node (lf 96217938911367) (lf 139647641436176) (lf 96217938911367) (lf 96217938911367)) (lf 12685025453) (lf 14027432133) (lf 1957999)) (node (node (lf 30238650327047) (lf 116559507521576) (lf 30238650327047) (lf 30238650327047)) (lf 103916265447603) (lf 14698569875) (lf 1153060609606779068)) (node (node (lf 8117288054694580748428) (lf 126458065109076) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557073053) (lf 68725987057741) (lf 3424537))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (lf 10773132750418740527108) (lf 117111747289221) (lf 15906660549)) (node (node (lf 10403111059) (lf 136349643374616) (lf 10403111059) (lf 10403111059)) (lf 11879702671) (lf 7449862223) (lf 9372022478413690945710)) (node (node (lf 1261025489527685128) (lf 14227767350) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101716973658265) (lf 1761367) (lf 141304359002353)) (node (node (lf 105014166282391) (lf 15033262176) (lf 105014166282391) (lf 105014166282391)) (lf 35738356211759) (lf 123709890863261) (lf 3408169))) (node (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (lf 88859811084653856798556166) (lf 127008023044231) (lf 15503794345)) (node (node (lf 46732801122309) (lf 131951865233436) (lf 46732801122309) (lf 46732801122309)) (lf 62126769446957) (lf 62127843418185) (lf 137454121795762)) (node (node (lf 7969822190145161560200) (lf 12885778496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685107355) (lf 123709622509769) (lf 141303956250817)) (node (node (lf 18144022437905) (lf 16913358972) (lf 18144022437905) (lf 18144022437905)) (lf 140200551768223) (lf 53332690001999) (lf 3408183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28460fd83e10819 0x1efc509c88510b1 0xd4250bc63b142b 0x286608d8269078a) (w 0xfd61fa83f9055d 0x158250dc76f0cb1 0x3ec19b45618c06 0x287e312856c943b)) (q (w 0x1ff2424c89d1091 0x288e3dd8a21913a 0x215c512c8931121 0x28a617680c2944f) (w 0x1cea515c6f50ea5 0x28be3908a2d8d52 0x6fc0e3837f0331 0x22ec18089429463))) (q (q (w 0x155a519c07300f2 0x1cea51ac73b0dea 0x5242b74a378e3e 0x28ee44e889a9473) (w 0x28f630984710ae5 0x28fe09084590ab1 0x1582520c0f3066d 0x1d7451b4561826a)) (q (w 0x261411989189487 0xfdc1574a4593ce 0x8ac0be4a4787e6 0x166c2cc89ac9493) (w 0x27942cb89b49497 0x165446a45979496 0x165e2cb88df119e 0x292e38f87630e7d)))) (q (q (q (w 0x279448b82331305 0x1fd444287c6949b 0x293e44988128f8f 0x29463b4875d1309) (w 0x29445078775130d 0x20ce447883294a3 0x292a529c71f0e7d 0x227442a4a55877a)) (q (w 0x194a44dc63f1136 0xd8c4a14a578ede 0x22143fa4a5986be 0x296e23c805c8feb) (w 0x297631483fb0ead 0x282c50687631305 0x224c41f4a5194a2 0x237a530c85714bf))) (q (q (w 0x217c42e4a638d0e 0x18fc533c81914cb 0x1fca207c40f14d3 0x299431e4a6b949e) (w 0x29be42b863c94db 0x29c63d087f30671 0x2102539c4770ae1 0x185c2b74a75910a)) (q (w 0x225e44b873094ef 0x254a53cc4510aa9 0x24ee52c893b06d6 0x15ca52cc71f0e79) (w 0x29f63148a7b88f2 0x294a142c28500b9 0x28844084a7f8ec2 0x23a408c88f49023))))) (q (q (q (q (w 0x2a0e18982ae9503 0x7aa542c4510ab9 0x1a7c3a04a878442 0x4644af4a898b5e) (w 0x1aa43a14a8b928e 0x1e963d287c8951b 0x127c3f788531071 0x1b3c15747c9854a)) (q (w 0xcb41a54a8f8d36 0x11e400a4a91821a 0x2a561de873e9527 0x1fc6152879f0fe1) (w 0x7c254bc5350aad 0xfd42194a9987f6 0x1cfa54dc3bd04c2 0x1c8c1574a9d8792))) (q (q (w 0x2a861eb8410953f 0x5da51cc6291471 0x44c4a64aa38442 0x155a540ca810222) (w 0xaf41574aa58bce 0x2aa644987f2954f 0x267e49a899f0029 0x17a4555c6af0e85)) (q (w 0x2abe42f87f8955b 0x166c4eb4ab1908a 0x161c4d5459b8b0a 0x19022cdc59b136a) (w 0x42c2ae4ab394c2 0x153a55ac4510bca 0x217c422454f9566 0x2ade2dd88e0908b)))) (q (q (q (w 0x220a549c4431525 0x15ca441c815110a 0x1c842d64ab98c2e 0x2af62ee864e9577) (w 0x2a723f7c7ef0549 0x6342d64abf8bc2 0x187454c418d8a7e 0x4440bf453f8466)) (q (w 0xf0c21d4a99846e 0x1fd444a4ac1846e 0x1cc4561c3370feb 0x3cc2e183a7158b) (w 0x1fd63fa8730958f 0x170c3984ac9867a 0x2b362f28a849597 0xcda567c4570ab1))) (q (q (w 0x1c344ed4ad194d6 0x2b56109863c95a7 0xd5a56bc08d02f9 0xd8c4a34ad99022) (w 0x11742aa4adb9192 0x293e527889095bb 0x43c0bf4adf881a 0x1f84442881495c3)) (q (w 0x2b96568841295c7 0x155c39880e71585 0x2b762f18adc9587 0x21aa573c2091185) (w 0x2322435c49f1066 0xfa42084ae98e1a 0x20a2576c20915d7 0x2bc642c8aef910a)))))) (q (q (q (q (q (w 0x2bd631f8af3891e 0x227a57bc71f0ea5 0x21fc3ca4af980de 0xaba57dc0010fd6) (w 0x22143f04afd878e 0x156a580c87515ff 0xed457e4b038b5e 0x2c1634f872e95fb)) (q (w 0x1cc2583c6f70eb5 0x1cc2448c7a11122 0x2c2e3208b09944e 0x2c3641f8893104d) (w 0x16b2587ca610a89 0xd22588c18b0baa 0xf2c1574b1384d6 0xe0c20143b7876e))) (q (q (w 0x1e72201c1f103d6 0xcb4072479d8f3e 0x1e8441f85448f3f 0x2c5e1288288962b) (w 0x2c663c8881f0899 0x152258dc7210dfd 0x190258ec5bd01fa 0x299c2064b1f944e)) (q (w 0x22543964b218c76 0x1e8e2a488410f46 0x1032420cadf0e61 0x152256fc33714d6) (w 0x140c3204b2381f6 0x2c26584863a964b 0xa22593c71312bd 0xaba14dc2db0536)))) (q (q (q (w 0x1c344b54b298e4e 0x2cb6351872e9657 0x1f94416c85f1059 0x140c14b848f165f) (w 0x1c344af4b318606 0x1f163d387c49667 0x2ccc4e54b3582c2 0x10e41df8a46966f)) (q (w 0x57a59cc2250876 0x3d44744b3b8252 0x251c386895491d3 0x225653a8894967b) (w 0x29d61cd87f51439 0x1e563cb87950001 0x122a3cbc39b1589 0x10da245c547161a))) (q (q (w 0x58259fc2e305b6 0x6240f64a17942e 0x2d0e035815e9683 0x2d164b8871313b5) (w 0x56a5a3c70d12b9 0x12e43964b498252 0x1e4443186a48973 0x1f825a5c49f1062)) (q (w 0x1e9c3f347e19426 0x20163d388048fcf 0x1c4509c503091d 0x2d3e0c481c2969b) (w 0x1fea5a8c0fb0671 0x2bec15247a78f4e 0x2bee57886408ff7 0x20fe3d0883f0a91))))) (q (q (q (q (w 0x2d563208b5390ae 0xa925abc5030911 0x20d424f47eb8fd6 0x2d661d682ae906b) (w 0xece1e283b3055d 0x21da5adca4f0e69 0x2d7642d887790f2 0x12225afc6410dd6)) (q (w 0x1d945034b6195e2 0x1dc450447658eba 0x16b23b2c765141e 0x2d8e39286230316) (w 0x2d963f988930f79 0xd2a5b3c0f511e5 0x21e44154b69858a 0x23a25b5c7c11057))) (q (q (w 0x38419748e981f6 0x2db65b58160865f 0x2dbe2818509115d 0x1d025b8c09d038d) (w 0x20542084b738d6e 0x1c45b68a1296eb 0x2dde50a864096db 0x83c4764b7982c2)) (q (w 0x297c3de4b7b8436 0x1e443c7800096fb 0x2dfe0c381ec8f23 0x27645c0c71312dd) (w 0x1f8e43c87e29707 0x2c643c74b858f82 0x83c31d478f8002 0x1a7634e8b289633)))) (q (q (q (w 0x56a594c8911025 0x15225c3c54916fa 0x4dc0af4b8996fa 0x1efe44287be9717) (w 0x2e3e0ad8b8d902a 0xa6a5c8c71f0ea9 0x16f4475429b84a2 0x2e5629a856e9727)) (q (w 0x26ea5cbcb8d02bd 0x3dc0b04b998e26 0x2e762fb856e9737 0x3425cfc1870381) (w 0x1fcc19b4ba18146 0x2abc19b47a18f42 0x2abe0ad87f38f86 0x57a5d1c71313b1))) (q (q (w 0xc6c0684b6b96d6 0x2e9e44887bc974b 0x15525d4c4630ab9 0x4a40f84bab88ae) (w 0xff43ad4bad82be 0x2cd659a8860975f 0x19025d8c7f9066d 0x2ed62088bb394ce)) (q (w 0x33a5dbc70d0ec9 0x13142954bb980fe 0x1f725ddc0d3019a 0x2c723eec7fd113a) (w 0x3f456247fd9566 0x3740f54ab3874e 0x2efe0738548977b 0x2f061c383850dfd))))))) (q (q (q (q (q (q (w 0x182c24f883310a1 0x20ce04e8bb88c17 0x2eba1e7c37f079d 0xb9406148518e4e) (w 0x217c40c8412975f 0x104a42ec64110ba 0x2c9c4dd4bb98602 0x2d661dc8b58964f)) (q (w 0xf525e1c26f0699 0x10421e8c3d10552 0x185c32843d595b2 0x2f16270865095b3) (w 0x104a5e3cb01052d 0x14d42ac4bc9971e 0xe8410684129797 0x2f3e3898962979b))) (q (q (w 0x1cc2559c5c71565 0x171c44ac549112a 0xa5c5c2816097a3 0x1c414b4bd380e2) (w 0x10d41868b5897ab 0x3d44754bd78872 0x2f6e2e3854897b3 0x198c1a44bdd81ea)) (q (w 0xc5c1fa46638e7a 0x1c725efc4350876 0xaf41a44be18b02 0x2f8e161873d0dee) (w 0x1f225f2c0b901a5 0x1c720c1c183030a 0x28c0e341858b16 0x2fa636982ae97cf)))) (q (q (q (w 0x15b25f5cb0d0921 0x18342b64bed8c26 0xaf41a84bef8a76 0x1ac4574bf18876) (w 0x27fc5ac48af80e2 0xefc15749ff877a 0x18743ab4bf3875e 0x2fde223866897eb)) (q (w 0x10ea5fcc0f517a1 0x1a1c4ae4bfb847e 0x2ffe2f9864e97fb 0x5f2442c88510e9) (w 0xb41a64c01809a 0x10e2601c11502fe 0x146432c4c05861e 0x1a1c4dc4c078bba))) (q (q (w 0x10ec18c8a469813 0x144c32b4c0b886a 0x303e30b8656981b 0x304628986130cad) (w 0x194a609c5df0cb1 0x2b8260ac60d0b9e 0x19942ac4ae1810e 0x305e23386708ccb)) (q (w 0xac0bc4c198d7e 0x4441a84c1b82fa 0x1bac4428828983b 0x1bc28384911053) (w 0xb6e16d8438910b 0x307e1dc8b59148e 0x10d421d8317148d 0xc3405c82ee9843))))) (q (q (q (q (w 0xee45ac8c1f148e 0x6241c44c1f9842 0x2e562bb8b949847 0x3096015802d06a1) (w 0xa22613c69f0cd1 0x1cf2144c2e300ae 0xb745534c298d52 0x4445ed8900954f)) (q (w 0xcac5534c2b81ce 0x2a9e21d834b06a2 0xd22616c1190ab1 0x111c2484c2f8df6) (w 0x30ce28384909863 0x30b261ac6fb0699 0xb843aa4c378a6a 0x30ee26186589873))) (q (q (w 0x60a3cec79d0001 0x7e40d281a7012e 0x60e13d89f0812f 0x124261ec6150ae5) (w 0x1c144ec4c3f80de 0x310e05c81f09883 0xf4a622c0b701a5 0x1afc3aa4c47855a)) (q (w 0x2da65b4834c9893 0x22e2625c6150add 0x206a626c3030602 0x14a406a481b903a) (w 0x314615e8326989f 0x314e44f830511b9 0x1d5262ac0bb09e5 0x1e0438e4c578d3a)))) (q (q (q (w 0x22f41828a0698b3 0x22c418289c498b7 0x13402980cc98bb 0x3186283889e98bf) (w 0x1a72631c5d90aad 0xec41574c6585c2 0x3f45ed4c678782 0x31ae017855898d3)) (q (w 0x31b645483051301 0x23aa3e7c81d0f9d 0x1a72637c96f0742 0x31c63ac87570d9e) (w 0x10ea639c3d70ead 0x19a263ac3b90632 0x31e639d8c778de6 0x1a7415783fd0ead))) (q (q (w 0x1bdc34c873c98f7 0xef421a834b154e 0x28a62788a28954f 0xa22029c053175d) (w 0x944146428984a2 0xa2e128828a851b 0x1b6236fc69b0dbd 0x1a6c36e46d98d36)) (q (w 0x1b6e34d86da8dbb 0x1192240c4430901 0x15fc51e44658882 0x1a6634c86bc947b) (w 0xcba138c24f04e1 0x15f461b432f870a 0x1a9e34a86a6870b 0xa02352c6950d49)))))) (q (q (q (q (q (w 0x93413f4281849a 0x9fe21e844e849b 0x11ba226c43d0899 0x10fc236444f887e) (w 0x11b634b86c8887f 0x97a12ec24b04b9 0x53c53e424b8496 0x11be1ad8a9884bf)) (q (w 0x316235ec2351065 0xf1c5f146c986ba 0x29f61178c209067 0x307a442c3051109) (w 0x93c54d4a99845e 0x1e6e3cd80009537 0x23c9c7930001 0x1fa415240018f32))) (q (q (w 0xa963f682a48f33 0x127a3f4c831093d 0x20e424f47ed906e 0x127e41d849e9063) (w 0x168a41bc84b0b45 0x22743e645a3909a 0x20de44e88368f9b 0x1eba2d1c8930b45)) (q (w 0x217c3d847af90f2 0x1f0e42f87c28f63 0x1eca3e5c81d0f95 0x22343cc47b3903a) (w 0x1fa644687e88f33 0x1f523c9c88f0f25 0x21fc3ec47d590fe 0x207643f88208fb3)))) (q (q (q (w 0x2410c87f1045 0x21b4152400190da 0x1fb643687ec854b 0x1f423d4c8530f51) (w 0x214c3cd47d190a6 0x208e42988308f37 0x202a3d6c80f0f59 0x203c3d5480b901e)) (q (w 0x129e25380148f57 0x52222c4450029 0x110c00a44418882 0x128e25180148887) (w 0x52255c4ab0029 0x263400a480f9312 0x20e64d180149063 0x5241dc9a70029))) (q (q (w 0x256c00a484b9322 0x214e4cc8014909b 0x5242fc8cd0029 0x252400a486d932a) (w 0x21fe456801490f3 0x12ba00ac8f10029 0x248c25740138026 0x2600484ae911b)) (q (w 0x2232007c00f095d 0x94c19744af9262 0x203e492880e865f 0x20e2418c9271061) (w 0x24e441d4839926e 0x212e494884a9077 0x214a426c9211099 0x231442f4853925e))))) (q (q (q (q (w 0x21b6495886c90bf 0x21fa43cc91d10f1 0x239c00a487f914a 0x22361ac8a9a802b) (w 0x223e1cc839b1205 0x240078013133d 0xe64572489393f6 0xcb41a6489d81fa)) (q (w 0x220c20648a584ce 0x1d5c1758400915b 0x25c2466c71f15ee 0x193a473c3e907c2) (w 0xf844ae48f18a26 0x2c0437549239216 0x1d6415f8c64924b 0xfec21c84350eae))) (q (q (w 0x4cc48b49318c52 0x256e57182909293 0x3324c4c21b1649 0x12424c6c2dd05d2) (w 0x2df42a349918a06 0x26562de80f502c2 0x15d24cccafb0921 0xb0c54f49a38bee)) (q (w 0x1c724d3c7430e7e 0x9f43fd4a9b8af6 0x1c7c3ab47fb84ee 0xc5c18682ae953f) (w 0x2bee096879495cb 0x2c0627d8501093d 0x5825d7c6f50ae1 0x2a243754be381e2)))) (q (q (q (w 0x17f431d4a898c82 0x30861958c22983f 0xd4e0af8353052d 0x1b92611c3030825) (w 0x2c4261bc6950d2e 0x2c4639086210a76 0x39262cc7c510f9 0x61c196853d029a)) (q (w 0x2b9445d4c658212 0x2b9263ec93513f6 0x31fe45389691242 0xd4e3f387c506a5) (w 0x1ee60a080010f71 0x219e41188670d4d 0x18ea640c5b10a89 0x18a454f4c838bf6))) (q (q (w 0x25c41fd8906990b 0x32262d88c1e990f 0x322e076812b02b5 0x224a646cb530c75) (w 0x2a7c2778c8f8c3e 0x4cc5c34c919722 0x21dc5328a889927 0x325620888171032)) (q (w 0x202264bc7230e7d 0x2a7a404c3ab054a 0x32663b1862907f6 0x320a000c0010f69) (w 0x11d424d47b58b6a 0x326e08f85569907 0x133439f4c9d8bce 0x1c7c52c8c91193f)))))))) (q (q (q (q (q (q (q (w 0x32862388a1e9923 0x224a53cc5e314f1 0x1e6a651c6270c42 0x3c41d4ca581d2) (w 0x352653ca030012 0x2a7a654c09d0106 0x1dc6224cab8ec6 0x32b61fd8436988b)) (q (w 0x2dc657c0a30199 0x32ce28086409963 0x32d6030813102bd 0x57a57dc13715f5) (w 0x39c5814cb780e2 0x8ec11288a29607 0x32ee2dd86409973 0x15ca65ec5790aad))) (q (q (w 0xe543984cbf8c4e 0x32a4622899e872b 0x5340a7899e988b 0x330621e85449953) (w 0x582661c76314b1 0x8946564cc581ce 0x33265238436998f 0x15b2656c76d1959)) (q (w 0x1d7c57b4ccb88ee 0x333e34a872c999b 0x1cc2668c2b30e69 0x8bc6564cd38722) (w 0x60008100995b 0x4064848629130d 0x335603380f902c1 0x335e1de83bb1205)))) (q (q (q (w 0x1d5a66cc7c51115 0x18a448c4cdb8c52 0x8bc6644cdd941e 0x24e450188bf1236) (w 0x3b407485c89273 0x20d43f68795109e 0x32f629a8cbc81d3 0x33261a786f70e7d)) (q (w 0x336438b4cdf877a 0x338629a855a99b3 0x123a671c629120d 0x338c4b84ce580e2) (w 0x606b800099c7 0x582673c03b0881 0xf6c2064ce980e2 0x1845c54ceb8722))) (q (q (w 0x33b601182949717 0x3342677c0ed0a91 0x111c6704cd1856a 0x14d42bc8a7299e3) (w 0x1f043f1829699e7 0x5845c2829899eb 0x33e6416888899ef 0x27fe1de893713fd)) (q (w 0x156a678c0e719e1 0x339a67dc535023e 0x220c38b4ce7849e 0x17dc2b948838826) (w 0x104267ec12908ce 0x131c2f84cff87ca 0x1ac452c4d018ab2 0x342682c3c71a07))))) (q (q (q (q (w 0x13ca683c0bb0a2e 0x2ec28b86cb08f6 0x4c22145178c4e 0x342e25a872c9a13) (w 0x8946388319086d 0x57a686c76d07f6 0xbec3f74d0f942a 0x3c4254d1185e6)) (q (w 0x212e4e980130012 0x18fc689caf10921 0x31161118c449a2b 0xa5a1f8c80d07e1) (w 0x126a406c41115c6 0x12c449851b08a2 0x32842b685710c3e 0x15d268bc4790a6a))) (q (q (w 0x2bcc3204d198a6a 0x1f146628ce095e7 0x18fc68a8861088e 0x1efc40a840c998b) (w 0x346e5c681609a2b 0x34762f485d51125 0x31c20c1c6710305 0x124268fc76d07ea)) (q (w 0x315a690c7c11056 0x1db418c830f07ea 0x348e13d829498af 0x332e2bc85351995) (w 0x224a692c00b0189 0x1cf2287c50f0a36 0x1640a84d278e46 0x33543ca4d298ada)))) (q (q (q (w 0x2c2265accb51916 0x170c5844d2b8c12 0x21061d088409a5b 0x34be30285fb1045) (w 0x57c511ca2306ad 0x280c0098ca69a63 0x329e0998d309407 0x34ce29a857b0aad)) (q (w 0x34d64dc86291215 0x562653c3e1194d 0x1d7452c4d378f86 0x34ee5c2815e9a73) (w 0xd4c2084d3d852e 0xc0c31f88611036 0x3506270852a9a7f 0x2a645eb82eb16b1))) (q (q (w 0xaba54cc22f14fa 0xd226a1c319061e 0xfd26a2c253049e 0x1bdc1a64d059a0a) (w 0x4a423385749a8f 0x352e50a863e9a93 0x16ec4b74d4d82c2 0x354623f85709a9f)) (q (w 0xd42689cd130c6d 0x11e46844d538776 0x4342214d0988e2 0x355e5ae863c9aab) (w 0x14d451f4d598dd6 0x1a8c5ad8412947f 0x11dc2b94b5b873e 0x2dd63df8b749ab7)))))) (q (q (q (q (q (w 0xa5a530ca610a8d 0x9ec1ea47e18fc2 0x357e08685589abb 0x110a6b0c27b1019) (w 0x14d423c84931abe 0xbac36e4493947e 0x359654f8af71ac7 0x15ba64fcc9f1a71)) (q (w 0x147424d4d299a52 0x111222ac08308aa 0x2940e34d678a7a 0x35ae36787549ad3) (w 0x35b635785e3146d 0x15b26b7c825089d 0x124e29a85790926 0x15b26b8ccc11315))) (q (q (w 0xa40684d7388ce 0x181c31f4d7581a6 0x35e630f856c9aef 0x35ee09983e106ad) (w 0x12026bec39b0e5d 0x19be3378d7f89d6 0x18da6c0c5870e39 0x12942f74d838a06)) (q (w 0x299444445ef8bea 0x864282863e8beb 0x34c01480b09b0b 0x143432b4d8781a2) (w 0x7ac17480c29b13 0x1dcc38e4d8b83da 0x363e3b3871c9b1b 0xc426781bb0161)))) (q (q (q (w 0xc606780d30582 0x6ee043811502fd 0x1dbc1fa83b917e1 0x36463bb873a97e3) (w 0x24a6c9c5d90ab9 0x5e40be81270016 0x21142a64d959836 0x366602784809b2f)) (q (w 0x366e2b785710c26 0x29de2c1814914ed 0x1c726cec5991b1d 0x289c31e4d9f8ed2) (w 0x170c1d38b08944f 0x368e2fa863e9b43 0x319c21986ed1985 0x31a2376cb910d9e))) (q (q (w 0x1d8c5c84da594be 0x36a603f817e9b4f 0x1dd438e4dab821e 0x36be03d84449b5b) (w 0x36c62b784e90901 0x5f26d9c53d0ae2 0x36d60398229028e 0x1ba46dbcb5d0c81)) (q (w 0x31d41fa84349b73 0x1cc0a5817c9b77 0x5e4025817e9b7b 0x5fc21483509b7f) (w 0x1cd26e0c02f0076 0x28c06a4b1f963e 0x30e06181f09b87 0x156a6e2c26b06a1))))) (q (q (q (q (w 0x1bf43a086678cce 0x5d26e3c34b0dee 0x15c26e4c10f00fe 0x34143764dcb8a6a) (w 0xebc5728b388ddb 0xf0c2f38a4a9a0b 0x373e3ba8a9a9b9b 0x29f26e8c5350aa9)) (q (w 0xb845f94a7d9a0a 0x8941fd84350eb2 0x46c5e142e19672 0x2c4e1dc8b129a0b) (w 0x374e1178ae50861 0x2eaa6eac7690ead 0x15dc54b4bab8b12 0x37660368c329baf))) (q (q (w 0x104a6edc5d90e85 0x195a668c39f19a2 0x15226eec57f0a4a 0x1e043294ddf8b42) (w 0x155401c85569bc3 0x265610789949bc7 0x171c0fd83e11081 0x379610786409083)) (q (w 0x339a660c5bb1981 0x339e1a8834b065a 0x56a6f3c0f302b5 0xf842084de98436) (w 0x365e6cb8bb09bd7 0x7c26f6c6cf0eb1 0x324a6f7c75905da 0x15fc3274df183ee)))) (q (q (q (w 0x11642ae4df38a4a 0x14a432a4df5823a 0x99c1a84df78eee 0x1c1c4ac4df986be) (w 0x14d42be8a389bf7 0x2f163098bc49bfb 0x1232054c0a91461 0x18643ac4dff99f2)) (q (w 0x126a701c6cd1c03 0x3f419b4e0588b6 0xdfc1dd81969c0f 0x8dc11581929c13) (w 0x38361e187429c17 0x1cfa707c22b02f1 0xd42708c7630786 0x1d62709c26706b2))) (q (q (w 0x179c3a04e158c3a 0x1c7c1e0873c9c2f 0x1ad43a04e198d6e 0x387640d84129c37) (w 0x15c270fc5150cad 0x15ba710c56f09d2 0x1ad43a14e238af6 0x389e1ae834a9c4b)) (q (w 0x5d2714c3691b01 0x2a7a715c2290116 0x3f46cb4e2d8eba 0x155c26385589b2f) (w 0x340668085569c5f 0x388a718c47b143d 0xe0c3ad4e338c4a 0x82431d4e35870e))))))) (q (q (q (q (q (q (w 0x38e6101863a9c6f 0x1d5a71dc3010821 0x19521c3c3870706 0x175c2ae4e3d847e) (w 0x265c38889589c7f 0xfec0cc49598cea 0xe1c37a853b0eae 0x15b402c856e932f)) (q (w 0x390e23e85729c83 0x8242084e45829e 0x15ec7204e4787c2 0xe6c50e4e498a6a) (w 0x39360a785749c97 0x364a727c2270ca5 0x57a51aca350cc2 0x358c3ab4d9380da))) (q (q (w 0x4ec0af4e518ea6 0x39561cc83369ca7 0x29e629a857914f1 0x14d42be81131549) (w 0x395e5238430954b 0x390272cc3a7066d 0x30ec3a14e5b8dea 0x397628c86509877)) (q (w 0x35c272fc4530935 0x702730c5af0bb6 0x1032731c23f0776 0x399e1f08e658402) (w 0x414196853d01c9 0x185432740e5828a 0x39ae29c85569cd3 0x1bc2693c6a91a4d)))) (q (q (q (w 0x52c7214e6d85ba 0x39be16686989c87 0x2aea738c539159d 0x1dec54a4abb8c1a) (w 0x183c39285ac9ce7 0x138c27287589ceb 0x155437a873a9cef 0x126a73cc4bf0986)) (q (w 0xd8c38e4e7b810e 0x2cb61cf8b2c9cfb 0x39fe2ef82270ca1 0x25666fd89591339) (w 0x39026fdc5070dd1 0x2bbc40a4e818a76 0x3a1618186e89d07 0x1d22539c53d14e5))) (q (q (w 0x29406a489b9136 0x2a32744c5231d0f 0x8542064e8b8792 0x1ec271849a9d1b) (w 0x18ea747c14b0ae6 0x12042b64e918c06 0x4642be8a969d27 0x374622b8dd0952f)) (q (w 0x39c274ac53b0add 0x1ec0be4e97820e 0x38761818e1c9d33 0x1cea74dc7771519) (w 0x3a7638f86a90ebe 0x155238ec75d0e39 0x4641a64e9f8bb2 0x18b6252862c9d43))))) (q (q (q (q (w 0x3a8e13381050699 0x9c23ecc7d90501 0xe6c2064ea5858e 0x3aa6041849a9d4f) (w 0x3c00480131061 0xff461048319386 0xabc34e83b31387 0x359a610c31b0622)) (q (w 0x359e2b9856f08fe 0xa1623f80b70509 0x3aae133832b0691 0x3152541c3091505) (w 0x8244514c558a22 0x86c5734ead843a 0x1dbc119893095cf 0x3bc07f879c9d5f))) (q (q (w 0xffc3ae8cda9d63 0x16ec58a4cdb8e3e 0x3c009885e962b 0x2ef2759c8db0012) (w 0x14ec55d4bbd81b6 0xe0c0cb4abb8b9a 0x1bd43b08bf48707 0x143428c800e9d6b)) (q (w 0x3ae61be82ae9d6f 0x3aee39f873b0596 0xa7a6f3c1f71bcd 0x35e201bc0370056) (w 0x51c5514d798a76 0x3af61c181ea9547 0x18fa75fc3a71595 0x1cd2760c505040e)))) (q (q (q (w 0x13c436e4ec38572 0x3b0c19a4ec585da 0x3b0e5128aa9074a 0x56a2cac5951b1d) (w 0x297c5ed4d159a2a 0x18246464ec78f7a 0x3b2e2818af29d93 0x18ea364c5810d91)) (q (w 0x15e451f4ecd8c12 0x3b3e66c815a947f 0x247a768c06b02c1 0xd32499c9330e0e) (w 0x1c444964ed38dfa 0x2b3a48fc91f0cea 0xe12496c5350af2 0x4647094ed588ae))) (q (q (w 0x1a7c1c587409daf 0x190437588830b5e 0x3b661838509043a 0x3602142c0750509) (w 0x1f8c5ea4edb86c6 0x1d6c37a85749dbb 0x363e2c08d8e9dbf 0x268a770c6810f11)) (q (w 0x1902771c12908ce 0x16ec2a44ee58b86 0x38ae1af8e2a9dcf 0x15d2774c5050c81) (w 0x8ac72b4eeb8252 0xd641d68eaa9caf 0x2d641fa8c049d57 0x2b3a602cdbb18ea)))))) (q (q (q (q (q (w 0x115c2ad4c758b22 0x3a461018e909b77 0x32ca516c7771459 0x1d7c6144eed8b72) (w 0x3bc62f0873e9ddf 0x2f92779c6f50ab5 0x138c32c4ef58616 0x2ac655885489def)) (q (w 0xcd277cc8990e61 0x2b1277dc7e30fee 0x18543294efd8b76 0xd94042817e9dff) (w 0x29ce0a28a729e03 0x30ea48fc91f1265 0x211458e49338bba 0x15dc6314c3b8ff2))) (q (q (w 0x45c6804f038a6a 0x39be2688e6e9e0b 0x3862711c5351c45 0x15e46e84e198ec6) (w 0x3a5e2c88e969ba3 0x32b2539c58514e5 0x14d47194cad8646 0x39e62608e789c67)) (q (w 0x3a8a142c14f0509 0x17445174ea386be 0x36ce0058db2945f 0x223264fc71f193d) (w 0x1a54433488d8ec6 0x345e2bc8d1690cf 0x30126e0c0391b81 0xbfc5ad4c058eda)))) (q (q (q (w 0x1bb63b686ec96b7 0x14c629984a10a61 0x327a299c32d1d45 0xd6c6e04c9f8eba) (w 0x265e07189969b83 0x34fa685c5c51a15 0x1f44cf4d3f8436 0x16e424f4ea39286)) (q (w 0x3c46524f078b62 0x178474540f1923e 0x332437a8666994b 0xf242f3873f0e86) (w 0x2be44674667823e 0x247c3c74af9915e 0x33263b08af68f1f 0x3a2e39085d51539))) (q (q (w 0x2292784c4c90e85 0x149c32c4f0b821a 0x1c1438789f09e1b 0x3c4638f86fe9e1f) (w 0x20ee0a581451075 0x15d26aac1211aa9 0x8840cb4f138a76 0x151278ac1f103e6)) (q (w 0x1e743c7849f0b6e 0xac41254545923e 0x3c663e9824a9e2f 0x5e278dc1151b51) (w 0xa7a78ec145020a 0x2d645418f1f85ce 0x1a147374f218d36 0xef42318669007a))))) (q (q (q (q (w 0x2141328351186a 0x156a737c35b0232 0x128c25584410be2 0x182430189da8957) (w 0x243c300891a9e47 0x1c1c4b84f239e46 0x27b2793c7011e4b 0x19c454189d30e1e)) (q (w 0x12ac02b8059053e 0x30d412986fd1e42 0x5a42998267069a 0x15f4737835b0232) (w 0x5a61dd83ad077a 0x2d644ff8d2d11f9 0x1d5414f8f230506 0x8ac20b84250852))) (q (q (w 0x1e40ba8f2103ea 0x1bdc12986fd0956 0x4642998267069a 0xe2c2be8e6f06b6) (w 0x5a41dd83ad077a 0x1c14383896082d3 0x274e369875a91fb 0x25b44ffc71313ad)) (q (w 0x384a794c8fd1e43 0xa7a0b4c11902d2 0x99c14f4f2b8506 0x14ce299886c9e5b) (w 0xd6c7964f2f80f2 0x3cb414185329e5b 0x2a0c5ac8e6f1e5e 0x3b5c49589e1075a)))) (q (q (q (w 0x3cac157416982d2 0x12ac25680791506 0x94c37e832d1a02 0xeb41dd8267069a) (w 0x46476b83b9077a 0x5a60b48e6f06b6 0x12ae451821311c9 0x12ac0fe82071141)) (q (w 0x19c434d8be88957 0x142428289b2895b 0x1a6e77b86528a67 0x1522495c75d15ed) (w 0x17843a04be98e56 0x3b5e30a85749cdf 0x3bde28f85df0ca9 0xb4e16982d90dd1))) (q (q (w 0x2fd2795c5771d3d 0xe7c3984f2d87f6 0xba41648eb89e5f 0x7b454381bf0382) (w 0x15c02d85728593 0x12c02785729d73 0x3cce23b8bee9e63 0x7aa754c4591d51)) (q (w 0x14540044f358462 0x1be42ad4f378a42 0x3cee100815e9e73 0x3cf631f84b30c75) (w 0x1fea04bc91f012d 0x247c3c847fb923e 0x1e4e48f87928f23 0x1e523cec91f0f39))))))))) (q (q (q (q (q (q (q (q (w 0x247c3cd4795923e 0x1fbe48f87ee8f37 0x1faa3f8c91f0fe1 0x247c3cc47eb923e) (w 0xa9648f82a48f33 0x1f223dcc91f0f71 0x247c68847c9923e 0x202648f88089a23)) (q (w 0x3a265ac91f1969 0x247c00040e9923e 0x2bee48f8afa8003 0x1f2248fc91f1d61) (w 0xfa47324eb189ee 0x237c2be89d69ccb 0x15ec2c988d29e7f 0x161c4684f3f9e7e))) (q (q (w 0x43c4cf4f419376 0x1f6c1264f438206 0x1fb4427424d8f36 0x1c5479f8f408fdb) (w 0x3d0633a8964909f 0x25b47a2c70d0e12 0xa7a7a3c70d0e02 0x141445e4f498116)) (q (w 0x16046c64f4b936e 0x3d3628186e89b1b 0x4c004800f10d9 0x1e7424f49e193c2) (w 0x17a42ea8eb29e9f 0x104c1ec8d109ea3 0x2fcc5fd4f53881a 0x16942778eb297f7)))) (q (q (q (w 0x13343b18da7153e 0x3d561de8cc314aa 0x23027abc23b086d 0x38641fa4f599b9a) (w 0x236e46288db1eaa 0x7160e281dd038d 0x233a0eec4c71e11 0x27d2630c8dd18c2)) (q (w 0x23d2784c7010e06 0x19627aac0fb01e6 0x71a7adc2450b06 0x65a7aec2cd0596) (w 0x5da071c0e30b56 0x296a2d5c14b1e62 0x296e0a58eb91e62 0x3d7e6b384810ae5))) (q (q (w 0x1fc572809f0199 0x3d8e1ad81ba9ec3 0x3d9615382ad0799 0x17fe2ff85f91069) (w 0x3d9e26684c30ca1 0x28427b4c2cd015d 0xe6470348119022 0x3d3e2248f4e9c0f)) (q (w 0x157271bc5bb1c6d 0x3dae22c81170b22 0x25a260bc273182d 0x27ee33a89fb0e0e) (w 0x5fa7b6c47f1c99 0x25a27b7c17d01b6 0x7fc0b049698e22 0x9ec09983569ee3))))) (q (q (q (q (w 0x27ec4b489ec9ee7 0x27b60ff815e92d3 0x3a4a4fdc0fb02b9 0x1f227bace490a6a) (w 0x9ec14b4f778d46 0x3bee77d82989ef3 0x11927bdc0711861 0x15c58b40398072)) (q (w 0x15e02b8c009efb 0x30060a2810702f5 0x100e02c80550805 0x378a795c5351e55) (w 0x5d27bfc5d90a6a 0xe5c3f84f818292 0x16ec53a4f83871a 0x3e1e10d84109f0b))) (q (q (w 0x1cb27c4c7d50fd5 0x5242b94f8b8b6e 0x3e3e03882989f1b 0x3e462b88d9902ed) (w 0x1f22437c7f110dd 0xccc2094f938d8a 0x4cc1018d309f2b 0x3e6608981789f2f)) (q (w 0x104a7cdc2550531 0x306c6b34d1b9a36 0x35827cec22d0292 0x2b8c14c4f9f87c6) (w 0x2cd45924ae38826 0x3e8e02a84809f43 0x104a67cccf9091d 0x19b414b4fa59a22)))) (q (q (q (w 0x2b662bf8ad89f4f 0x19427d4c0710921 0x9e43ca4fab8a4e 0x4e43ce4fad8fd6) (w 0xe4c397412f825e 0x3ebe25a86a68e5f 0x2c62753c21b1d4d 0x16e43204b198b86)) (q (w 0x3ece26f860a9f63 0x136c2444fb58dc6 0xf743f74fb789ae 0x17847064fb987ce) (w 0x4745d44fbb8ef6 0x22b645687169f7b 0x151a7dfc11702f5 0xaec3754fc18896))) (q (q (w 0x3e6611b8f989f87 0x19c271dc21d1c75 0x16bc3204fc588fe 0x2c7652f8b1c9f8f) (w 0x1ba27e4c0ff0f29 0x2a7a26fc4df09ae 0x16840744fcb8ec2 0x3f36035829881d3)) (q (w 0x27da652c7771949 0x3c5c14a4fcf8dc6 0x25c27e8c27b1ef2 0xa5a7e9c96f14aa) (w 0x7a278bc2951e2e 0xefc6384fd58312 0x1ec41c4c719a1a 0xef43bd843a9a1b)))))) (q (q (q (q (q (w 0x3f661818c369faf 0x231c47088db11c5 0x384638f8e1091b7 0xa62676c01919d9) (w 0x3f5a011c0190046 0xcf27edc35b048a 0xa627eec257072e 0x1aa43784fdf856a)) (q (w 0x1b1e36387489fc3 0x1723a4c6b70cd1 0xbdc3f54fe3816e 0x16dc41a4fe585fa) (w 0xe4c19a4fe78b8a 0xf6c1f287ea9fd3 0x3fb61ad83509fd7 0xce33480331d49))) (q (q (w 0x3a963b1876112f5 0x3fbe12b83a30679 0x33227e9cfd3128d 0xc0c3754ff18da6) (w 0xfd64b483f49fe7 0x291a157c969055d 0x25a44464a4792d2 0x2ce64b48b38911b)) (q (w 0xeca1dbc969076d 0x25a45ac43b392d2 0x2fce4b48bf296b3 0x319a605c9691815) (w 0x25a457e4c6792d2 0x31ee4b48c7a95fb 0x225ebc96917ad 0x25a45ef400992d2)))) (q (q (q (w 0x269e4b489a697bf 0x3a572c96915c9 0x25a4009400f92d2 0x315e4b48c568027) (w 0x2fc268fc9691a3d 0x25a43764bf192d2 0x2a664b48a988ddb 0x30126a1c9691a85)) (q (w 0x25a46844c0592d2 0x374e4b48dd29a13 0xb8253ec96914f9 0x25a475d42e192d2) (w 0x2a0e4b48a829d77 0x3ada610c9691841 0x25a479b4eb792d2 0xb264b482c89e6f))) (q (q (w 0x2fea72bc9691cad 0x25a47b04bfb92d2 0x3d86109864092d3 0x2322125c2b90495) (w 0xae65ac835106b6 0x1fba43cc00910f1 0x8844834ff587be 0x24009884c9fef)) (q (w 0x3fee00988389ff3 0x24009800f10a5 0x3ffe1dc83f49ffb 0x10d2800c4390876) (w 0xc241898b5907ea 0x3c43c5001a002 0xc4c1fa48798026 0x2132801c4350876))))) (q (q (q (q (w 0x40160088007001a 0xd2c446832b1505 0x22361de8d4506a2 0xec41fa8a830871) (w 0xec63b190030782 0x3aac5415007848a 0x37b2805cfd72013 0xffc1574ded87fe)) (q (w 0x30475e81f0a01b 0x1adc52c4ebd828e 0xcac547875aa01f 0x3ec4644a8f8dee) (w 0x404e04e803ca023 0x3fee004800f1ff5 0x40561c683970fdd 0x231a6f7c3ff1bdd))) (q (q (w 0x231e47488c101fa 0x1d62474c3ff13a5 0x37bc63d50178d7e 0x88411488a0a033) (w 0x239411a88a29143 0xedc529501b9142 0x407e18580cca03b 0x4072810c0b90199)) (q (w 0x624157501d8ec2 0x71c0e080a32047 0x8fc4845025876e 0x236c4655027844e) (w 0x40ae2758752a053 0x40b614180bf00b9 0x24009800f0029 0x2f665ec88c8802b)))) (q (q (q (w 0x4072164c1870591 0x3fe27f8c5e11fe2 0x16f44824ff9801e 0x40c636286e8a05f) (w 0x40ce03c814702e9 0x402a164c1430591 0x1e414f500b9a8a 0x112c7a742838506)) (q (w 0x3b407c879c9e9f 0xb2600882c8a06b 0x1ddc81bc5130ca9 0x40ee6a18436a073) (w 0x40f648080f511bd 0x23525aecb5d0dd1 0x230a81fc8f901ea 0x245a820c8e501ea))) (q (q (w 0x1c3c4f9504383fa 0x411e05381bca08b 0x3bc2529c75d14a5 0x51c4cf4ef18ee6) (w 0x173c44941438286 0x14542908892a093 0xabc34e89c2a097 0x3ba610e8ee89387)) (q (w 0x195281cc61b2071 0x8345c3504d8986 0x413e3118892970f 0x32c2828c0d31175) (w 0xf2460e4cb180ea 0x414e35b82ae983b 0x20e282ac55f1e51 0xd4282bc08500f2))))))) (q (q (q (q (q (q (w 0x21f282cc1110766 0x297c5ee505b9036 0x1c3c3898964a0bb 0x32c618a8cb0a0bf) (w 0x41864be876913e9 0x4a7bbc6a11eed 0x1042831c5cf0bbe 0xfec6ea505ba0b6)) (q (w 0x1bac26c86e49bab 0xc1c5ba815e89b3 0xbe4208506580da 0x41a636b875aa0cf) (w 0x4192690cd2102bd 0x17847275065842e 0x41b63688cc8a0d7 0x224a824c5df2091))) (q (q (w 0x413a837c60f0c32 0x16942f6504f8c56 0x22340b79002a0e3 0x1c4c4b65003877a) (w 0x41d6031815ca0e7 0x3d0283bc5191125 0x25f283cc70f0e26 0x1c244ee507b8e12)) (q (w 0x17142db87c8a0fb 0x87c3e887eea0ff 0x8642848640843f 0x2d061fe8b408fa3) (w 0x25b2840c7951fd5 0x147c32c50838e1a 0x224c3928f2ca10b 0x194c32b84c11cee)))) (q (q (q (w 0x39de1fd861d0466 0xe9c42387a71439 0x183c4494c6998d2 0x42265548e06a10f) (w 0x4152727c61d1c9d 0xc1c208508ba0f2 0xc2c157508d843a 0x29a4846508f862a)) (q (w 0x224a848c509043a 0x301a849c5cd0bba 0x42564f289b50b2e 0x40727fac3d91fe9) (w 0x2ac4703501d8bc2 0x425e2cc86569563 0x3d4435b862b18f5 0x1c7c1db873f0e7a))) (q (q (w 0xb744d348c5918a 0x30ce0378c329ea3 0xfd284cc505187d 0x426e3ab8e199c32) (w 0x284a377c6ef18ad 0x13bc54f4c5780de 0x291a84ec71f0eaa 0x427e7eb84351066)) (q (w 0xabc391832b0cc5 0x3d32331cd451066 0x8645a150a190ee 0x428e10c8ed09687) (w 0x198a7a7c43d1e9d 0xef41238fd7061a 0x2bf48078c7a8cc7 0xfd263dca9f07fe))))) (q (q (q (q (w 0x2b0452c84350586 0x9c27ebc3c3046e 0x2fc15742c5858a 0x349e6938d42817f) (w 0x386463386d31b4d 0x69c04c80969b4f 0x26635a8a58812f 0x203a807ca472075)) (q (w 0x203e0098009001e 0x2f925b2cb650679 0x2ac4494be58622 0x2ae0e081c70316) (w 0x403281dc20d11f1 0x1444067500d87fa 0x429e36e8b90a14b 0x235a829c72320a5))) (q (q (w 0x17a439d50a98e1e 0x18ac40750ab8d6a 0x1b047a0480f8c46 0x42be030815ea15b) (w 0x42c610d80711a99 0x19625b6c21b16d9 0x1d0a859c5990472 0x414e1db873f20a6)) (q (w 0xf32853d09d214d 0x1a7c7f950b586fa 0x1c41068d1aa16f 0x1d1e3a386e89a37) (w 0x405285cc67513e9 0x2cbc4c850bb85f2 0xf943ec8fea965f 0x1b0c7c947d987c2)))) (q (q (q (w 0x147405284d29f27 0x42f635a84530bd2 0x104a843d0870ca5 0x95c19a50bf94d2) (w 0x2dc60878b70866b 0x662860c209122d 0x2b4420545a98b52 0x43160328296a187)) (q (w 0x267a863c3e32185 0x13447b450c980e6 0x3cce2bf8f329ed3 0x3dfa789c61f1e25) (w 0x1dbc7964f7f8aee 0x296e2c28a5a9e5b 0x2232600c57d1801 0x10f43c7488d86b2))) (q (q (w 0x1e3e2bd8f74887b 0x40024e1c3b31385 0xd648054f7586b2 0x25a60038968a003) (w 0x3af27cec6171f39 0x1d8c7eb4ebd8016 0x3dde34a8f769faf 0x3e4a73bc76f1ced)) (q (w 0xfec6384f938d2e 0x400e1b2900298e3 0x47c1a885e71b8d 0x1dcc0c24dc78792) (w 0x40061de9000830b 0x25a2658c2231961 0x160c7ce49698482 0x2a3e1298a8e9f3b)))))) (q (q (q (q (q (w 0xb2275ec4a91d79 0x1db463842c98206 0x400e3b1900298e3 0x2332331c77b0cc5) (w 0x187463d48cd98f6 0x85c036816098f7 0x432e15d86e4a017 0x3152242c485052d)) (q (w 0x3c5262ac62b0da2 0x8340ad50cd87fe 0x21be437846ca19f 0x421a868c18b03d9) (w 0x18646c450878d36 0x26d484a90872126 0x2302843c9e50ec2 0x233284ac2150436))) (q (q (w 0x2cbc14c48cd8eba 0x14245d9908c965f 0xffc83450d3843a 0x1fc0bb50d58c56) (w 0x429605d90a4a1af 0x235a5b3cb67119d 0x3f447550d98e22 0x3f447d50db928e)) (q (w 0x429c1be8400a1bb 0x420c50650df9eca 0x235c07a88faa1c3 0x439638889f0a1c7) (w 0x439e17f82f90fe1 0x325e57e8c97055d 0x235a874c6f30e7d 0x145432850eb81f6)))) (q (q (q (w 0x2d765ae863ea1db 0x56a877c5af1649 0x4d431f90f1942a 0x179c70650f38c06) (w 0x1ea63d487ee9c1b 0x3532525cda71495 0x269a87ac0710a06 0x2cd24d3c437061a)) (q (w 0x33640b04b3580e2 0x1d6a87cc07121ef 0x42ec20850fb8da2 0x162478650bb881a) (w 0x27408e81c69e1b 0x186c05d81f0a1fb 0x17342ee8830a1ff 0x1ad422e8668a203))) (q (q (w 0x10d47a8843aa207 0xa9615283f09ea3 0xfc62e885e31125 0x2e6a882c2dd055d) (w 0xfa456f51078f8a 0x17442f18014a213 0xbfc7dc40158bce 0x17642f088f4a217)) (q (w 0xe3c1ce87eea21b 0x103488584128fdf 0x2e7e0858b9ea217 0x20c2887c10b133d) (w 0xac420951118a2a 0x2c92158c397067a 0x8c46fb5113942a 0x37de11e8df6a22b))))) (q (q (q (q (w 0x12bc00780130881 0x157488bc46308ba 0x1c5c2818da2a233 0x4e609c90ae9b47) (w 0x22127cacf950531 0xf746884885888e 0x4a857c413081a 0x1f9c7ca511b831a)) (q (w 0x352c0af4f959036 0x1c5c2fa89889a97 0x40961119024a23b 0x42fa88fc5c10f91) (w 0x21b285fc5030606 0x33a890c107022e 0x1dec7a85123816e 0x11142208e9e9ea3))) (q (q (w 0x3c0048013095e 0x196434d8a2f0a3e 0x28be3bb858d0bb2 0x1d0c39186b1201d) (w 0x1c344b1500f8e7e 0x10ec1718c66a24b 0x14dc2aa51278872 0x386484e51298ba2)) (q (w 0x7e00f825ca257 0x403a896c4e30de1 0x2d0a807c5e7044a 0x1b44da512f8276) (w 0xafc37851319176 0xaa420046b18d62 0xffc75d4401854e 0x2d940b051338e3e)))) (q (q (q (w 0x2dae5b5848e96cb 0x364a89ac3f91c01 0xd641a451378416 0x44e61278253077a) (w 0xd2236bc6d72269 0xd6454a82670dee 0xf5c80b5135877a 0x44ee286864ea02f)) (q (w 0x3a7a89ec0db0245 0x176451a513f8dea 0x198489f4a358b16 0x376e2ec8ddb0e7e) (w 0x376a89fc4af0889 0x39c0ae4ddb8b16 0x41b630c906ca283 0x401a8a1c05503e1))) (q (q (w 0xc3c633500786ca 0x451e30c8656a28b 0x452627e84f7093d 0x235a807c3c3201d) (w 0x3d4a8a5c8fb041e 0x17043204f538fde 0xbcc208514d89fa 0x3d4e7a983df05e7)) (q (w 0x27d2179c3e705e5 0xc44157514f8e22 0x115c2c885548623 0x35166a2891ca2a3) (w 0x3fd28a9c3031105 0x4556209840d05fe 0x5d22e4c7ed0b91 0x19c09747ed80e6)))))))) (q (q (q (q (q (q (q (w 0x2f8e0338be2825f 0x27da033c0671735 0xbec2094fd99fb2 0x196c3495157873a) (w 0x111c34f82550cd2 0x1bc61f86eb0532 0x23228acc483060a 0xba4633515b8e0e)) (q (w 0x904069843b0872 0x45761b2831d0116 0x45543f783df20cd 0x9447a4887ea2bf) (w 0x44003800d049e 0x1a5434b8fce90ff 0x3f3e3f791549e93 0x23922fac5f50e2d))) (q (q (w 0x3ac3ce51619b9a 0x1c2446b516381ee 0x459e0898556a2cb 0x3ad63b091331d69) (w 0x217a5b1c53716c5 0x9424651338242 0x433c0788fce804b 0x8f47d5448d841a)) (q (w 0x3f3e0fb815e9f57 0x260a7e6c3051f99 0x1f223b8c7710ef2 0x169c2f5516987ba) (w 0x18542bf856ca2d7 0x45be11e8654a2db 0x3d264fb85031e91 0x5827dfc0871f7d)))) (q (q (q (w 0x15b28b8c7c51f2a 0x1c728b9c5350aee 0x35f44bf51758b0e 0x4a40ae495192a2) (w 0x45e63c18e3ca2ef 0x15526f0c23f1bc1 0x3ec0ad517ba22e 0x10cc1c48d42a2fb)) (q (w 0x3eb613a8fac9a87 0x43b2507c70d141d 0xb8c16d50ed8c36 0x45fe3b08d6485b7) (w 0x37c1bf81ab0321 0x2aec74a873f03b2 0x173432987210357 0x28b6516852ca303))) (q (q (w 0x422c8c1d18113ad 0x12942548a2ca30b 0x1a1c39085cd230f 0x8c432791852313) (w 0x276a8c2c5cd0ca6 0x3a545fac70117ea 0x76c0ec91850e0a 0x76e39085cd0ca6)) (q (w 0x24a475a870113b5 0x1c840ed8abb0b5a 0x76e2e691850e0a 0x194c39081ab11f9) (w 0x14a48c44eb58b9a 0x21f440d8e64a30b 0x273c4ed86c10dc6 0x91c33a89791ca2))))) (q (q (q (q (w 0x1a7c8c2852d13aa 0x234c39f873b0716 0x12a48c089d7121e 0x13d43298721094a) (w 0x422c0ed85cd0c9e 0x6ac4eb41db9d6a 0x194c39081db0d0e 0x6ae75a908b0b9a)) (q (w 0x3ad484586872305 0x12a40d58243145a 0x193c3298721094a 0x31cc4e541ab8b9a) (w 0x28b6382897883b7 0x257a639c7051375 0x35242474e658e0e 0x22243e2882d02be))) (q (q (w 0x4c43ce4d499116 0x22b275ac49f0256 0xf0c4bb870103b6 0x1c842e6873f0716) (w 0x76e46888b103fe 0x1c044e58ff11ac9 0x24340ed8df7124e 0x31ca0edc5cd0952)) (q (w 0x273a0edc1db1622 0x276c7f891818e06 0x1c142bb89290e02 0x1bfa0edc1ab03b6) (w 0x38406e855b0cbe 0x1cfc1bf873b0322 0x3fc41fb8bf49fe3 0xdfc16582af079a)))) (q (q (q (w 0x14dc39f873b0b5a 0x173439089291376 0x461a165c70503b6 0x1c842e681ab0b12) (w 0x18c2468960879b 0x1f140f8812902be 0x22b444583d71036 0x445405c89d50e2e)) (q (w 0x1cfc1c58655079a 0xb4410689d1131e 0x17340d585891356 0xf8c4b043cd8e42) (w 0xc1c4ea8ded13b6 0x22b4445881b0826 0xf3411888b30e2e 0x1cfc4948afd0716))) (q (q (w 0xf3639085cd041a 0x22b41f48f1113b5 0x434070855b0cbe 0x16b41e6890f0322) (w 0x23dc4698537041a 0xe2c1da87051376 0x39cc516873f0e76 0x76c2e687210596)) (q (w 0x76e38089ca81c3 0x6ac07085771cc9 0x16342c18c7281c3 0x26a070c1ab01c2) (w 0xf043a142cb8f52 0xf363f98158876b 0x582246c30517a5 0x1b44d4465f8fe6)))))) (q (q (q (q (q (w 0x1c2450647a99162 0x1d0a469c9f11167 0x44ea487c6b50842 0x13ac378498f8c26) (w 0x27465c481609377 0x25a516c07101f6 0x2fd61c58c6705a2 0x36223efc83f0fbd)) (q (w 0x27b2639c57f0c26 0x4c09349ed80d6 0x49c049817e9b13 0x39ce16d8f7c9bdb) (w 0x3c462b686f90ce1 0x13842728e730d26 0x2460886130cae 0x36540a581451bda))) (q (q (w 0x160c122877b1b1a 0x36562e685e10bba 0x37b6270800f0901 0x27c2739cf092125) (w 0x44563888ff19e12 0x445688a8f0912d9 0x25564aa870112a5 0x1b7289dc3692229)) (q (w 0xfe420a84e51a06 0x1dec54f8cc907ea 0x9143bd86572276 0x39ca36ecd950b06) (w 0xda436e86130c2a 0x1c1c7fc46dd9b2a 0x17342ee90931a07 0x2fd2739cd9506d2)))) (q (q (q (w 0x3f40fc83370f8e 0x27e448088bb122e 0xa5a3e3c38b0e0e 0x436c03783050fbe) (w 0x257449e88a712d6 0x1f7c3e389548fbf 0x39944e347c792b2 0x9cc7be8b3f0f8e)) (q (w 0x15cc27281491e22 0x184c23d906d0cae 0x1b7473984d51822 0x16bc2f08d9506d2) (w 0x1b762c182450ef6 0x317463c82551df5 0x130c25f806f0716 0x22c44a689330a3e))) (q (q (w 0x3d6c4d48831127e 0x160c329860d0d36 0x3e6a3e3c77b048a 0xcdc3fb8c790fc6) (w 0x2814480830501fa 0x12fc037838b0786 0x26d4499851f0986 0x1c1c4a188931176)) (q (w 0x183434d8f5b1c52 0x1dec12285830ca6 0x3c9c4b647df8f8e 0x185471487df127f) (w 0x1dec12285830ca6 0x194c30a8b3d0fbf 0x1dec2c182450dba 0x247443c85210dbb))))) (q (q (q (q (w 0x194c306869b1eb6 0x21e63bd82450b06 0x1f7c82585211a05 0x194c34d860d10f2) (w 0x38a42c182451eb6 0x15b23efc5410ef6 0x12bc43cc443088a 0x191479b800f0026)) (q (w 0x17342ee85830a2a 0x18547939092929b 0x160c12286570c26 0x44ea4aac77b1c52) (w 0x13842728cc91e22 0x1b746ca8251095e 0x15042c18645129a 0x25543ef85cd0bba))) (q (q (w 0x387c36e42518fbe 0x176488089270c26 0x9442c182450ef6 0x12bc2208f2a8dbb) (w 0x3cdc418800f0026 0x39e429647df8a42 0x18343ef87c7145e 0x1b747ad86530d36)) (q (w 0x160c122877b04a2 0x1b763098e1e84a3 0x10d416e86630651 0xef46a288331a4e) (w 0x9441988fdb06b6 0x2c2128c77b048a 0x449c4c68521006e 0x5fc1e08c6722ba)))) (q (q (q (w 0x10ec21c887f1582 0x1dec063831d0116 0x942063c365048a 0x17346c442dd8d0a) (w 0xb742968f5b0bb2 0x160c06382452002 0x9441b283091582 0x19e46cd40c78ef6)) (q (w 0x49c0a28f6f0a7a 0x31c2ee8f5b1cf2 0xc2456085832002 0x91412883650ef6) (w 0x20ec386884c818f 0x31c0bc8dbf028a 0xd9415590070b06 0x3c02063c24504a2))) (q (q (w 0xc2416d80c7006e 0xd942c182450ef6 0x18340d5403784a2 0x12fc1278c78818f) (w 0x24cc7ad8c670986 0x9143bd85830bba 0x224c8038f26824f 0x38a401b8127095e)) (q (w 0x160c128877b018e 0x49e872896c806f 0x94471486792229 0x1dec32b84e51992) (w 0x160c01b8613048a 0x38a46818892806f 0x31cc2c180c7180e 0xde3bd8245006e))))))) (q (q (q (q (q (q (w 0x2832128c7012105 0x1cea155c2511e4e 0xc0a842dd975e 0x58400e85468cc7) (w 0x297c43087c501f2 0x174c5b147c790ae 0x20ee1d38a409067 0x86c17d839f15c5)) (q (w 0x334466987ea90ff 0x2556381897c929b 0x3f2a4fbcc3713ed 0x1c7c3c54a2f8c2a) (w 0x34a520c7430e82 0xf045234ac1848e 0xaa415683288783 0x445c2eb85548653))) (q (q (w 0xcd61d2833495c7 0x15b259ec11f1bad 0x422c4b04b638dfa 0x2fd62839158975f) (w 0x1a9a070c61101c1 0x102a603c7f110d2 0x1c244df440b8736 0x31767c986e2986f)) (q (w 0xcda681c2171771 0x402414f4d898736 0x19d44974d9586b2 0x1c008884d0e22) (w 0x195a6cdc935001a 0x1c1c4264dd78b06 0x3400380111c3f 0x3bee10488ac9ce7)))) (q (q (q (w 0x368a664c6151991 0x1c7c7774f378412 0x39762ef8e5c9efb 0x3b7a70dc5e91c35) (w 0x3b7e0f884ed09e2 0x366a7c9c0ef1f91 0x13b40f54d9b9ce6 0x3b926c5c5731b16)) (q (w 0x17dc6b94ee58a06 0x3f2627084809ae7 0x351648e83bd1a89 0x375a7e5c6070c6d) (w 0x3d326ebc76f0c2a 0x1c7c3ad4fdba0b6 0x3ee2803c7590f1a 0x1c444264fb99a5e))) (q (q (w 0x55c6188ce0a013 0x298431b415781ce 0x30c6350872c94c3 0x247648e835b1a89) (w 0x33da582cb050cd1 0x2e526a2c21b0606 0x8cc607505b8c2a 0x214e8048852a1b7)) (q (w 0x1962804c4c10ca5 0x214a88ac1dd036a 0x172c32948538cea 0x3a8289dc60d224f) (w 0x3a86127825306b6 0x456618382170825 0x2cf2768c2171da1 0x149c56c4b3d8bb6))))) (q (q (q (q (w 0x45762c0856c95b3 0x2ae62c181491571 0x15d270fce1f133d 0x16dc39851838c52) (w 0x45541cf8ff4a30b 0x214e4298e1ea30f 0x1e6a70fc5c51861 0x15628c4c0ed01f2)) (q (w 0x1c44fd518b8aee 0x46362bb855493f7 0x18da8c7c20322f9 0x18548ae51918b76) (w 0x465605181bca327 0x39028cbc6131c81 0x91452b51998c1a 0xa9c1fc83d294af))) (q (q (w 0x1d840d5519b86fa 0x46760998b428357 0x393a8cfc1170ab1 0x244294e4f8ece) (w 0x146475b80132343 0x469603b9122a347 0x2ee28d3c66506a1 0x8142094bb9843a)) (q (w 0x148450151a98602 0x34ec14c51ab8a2a 0x46b62df86409a77 0x1c46a551af89fa) (w 0x46ce8a78970a363 0x2de28dacc230ec9 0x19d46d951b7841e 0x86c1cd8b64a373)))) (q (q (q (w 0x35427380cc96cb 0x3a528dec23b2377 0xc0c7ed51bf8c42 0x25c438890b8a383) (w 0x14145d98bb8a173 0x4716181840aa387 0x25c285cd0b91419 0x3c9485c51c78e22)) (q (w 0x172c2eb8dec9e4b 0x15ca85cc6530cae 0x348a8e4c4eb09de 0x1140af4d2380e2) (w 0x1c46a451cb80c6 0x17942e98008a39b 0x2fb623d8beca39f 0x42128e8ca470861))) (q (q (w 0x37c0de50858bae 0x169c0cc51d381b6 0x357e29c8d5ea3ab 0xea61d486a30e65) (w 0x1942078c0f11ea5 0x8841644f538b12 0x6fc1e781c68593 0xe841088412879f)) (q (w 0x475e3068e948423 0x4766289877d0c9d 0x467a310c621222d 0x44c482445988b2) (w 0x476e2e98556a33f 0x155a7a9c5db1ea5 0x10f28eec539021a 0x33bc03080710976)))))) (q (q (q (q (q (w 0x2f8c0b081a70a8e 0x3d43e187a5108a 0x211633a89f2887b 0x61433a871113e5) (w 0x33fa677c18512de 0x13dc41187c91a22 0x33443208c8909fa 0x289440c886119a6)) (q (w 0x16ec3de87c30f8a 0x1cb479786a499ff 0x21942dd84fd0a06 0x3fac2084865944a) (w 0x218440d8cd11e5f 0x334c68888650c82 0x4522432c5bb144a 0x219442b86411912))) (q (q (w 0x32dc098879b0f3a 0x33fc65a8c8b19aa 0x2c3a432c5bb0436 0x16ec68586410972) (w 0x33fe0a28570961f 0x452625084a90be1 0x342668484710011 0x29e422b856d2252)) (q (w 0x478606d892ca3bf 0x16bc2e18a810aad 0x117471f4a818a82 0x59c27085729c7f) (w 0x478e309869b0c9e 0x19d44a78711128d 0x12942ef80a8a3cb 0x479e08781768153)))) (q (q (q (w 0x195a8f4c68906d9 0xd9c6d651eb83be 0x14145bb900a86cf 0x53c0a6887896ef) (w 0xc0914dad9ace 0x38363308e0c8247 0x464a575c20115d5 0x402e37a8e5b0cde)) (q (w 0x31c28f6c41b0cad 0x47944a94c718c52 0x2cd659a8b2492a7 0x2fca310c6270c41) (w 0x2ce41128c0b061e 0xbf617e86eaa3df 0x20d24a3c707128d 0x319c69351f1996a))) (q (q (w 0x43c43204c67861e 0x43c63048da29a4f 0x47ce6bc8e810901 0x47d603480630f29) (w 0x15b28fbc5f50c81 0x7aa8fcc5350afa 0x28ac50f51fb816e 0x251e4a38952a3fb)) (q (w 0x254e27284e123f9 0x47fe33a86811ca1 0x48062bd85350ad9 0x2b52901c3a10e61) (w 0x1de46334ad58a12 0x426e3b1909a98cf 0x126a902c7632255 0x18548bf520780f6))))) (q (q (q (q (w 0x36be0438daea2ff 0x3d5a316c4a10c59 0x18946664f578646 0x1d4437846cd8d9a) (w 0xfbe1f7889a8ea3 0x333629c810b1b75 0x15c2635c11718d5 0x2bd26ddc535009e)) (q (w 0x15c42b784670bee 0x482e2fe87c8a413 0x392471180db0885 0x17d431d520da402) (w 0x38e63048e38a41f 0x7aa091c00b0245 0x2dc658902d2046 0x9fa811c223029e))) (q (q (w 0x8646c9481d903a 0x2b945f98b4e9b27 0x1c947284b4f861a 0x48462318ce0a05b) (w 0x35b2909c0051461 0xbac57b4d6d8ebe 0x3aee38f87571d76 0x15ec6f1920d1a65)) (q (w 0x13dc6bb52158a6a 0x48663af8ebaa42f 0x215a90dc2e90189 0x3cfc2ab4b1d963a) (w 0x487e1f18410a43b 0x8e4002810f0151 0xd42658464a443 0x132e0a48a48806b)))) (q (q (q (w 0xafe1be82bf2209 0x15b461e853d02a1 0x12546cc437d8c2a 0x2cb2524ce210ae2) (w 0x4692596c881144a 0xfcc7ea4d998a3a 0x134a7eac22315ca 0x4c484040338066)) (q (w 0x57c17d90818256 0x222c40d87c50826 0x22b61008717115a 0x441609581310f29) (w 0x3c3611e85db1e19 0x1c5a620cc411415 0x2c6a6ffc0711bfe 0x11843344b1b8a76))) (q (q (w 0xc0c68d51a584de 0x488e5cb8c229a37 0xf1e13583c7069d 0x2392912c1fb1845) (w 0x2f7447652278402 0x42408d885297bb 0x2bac1008b96a453 0x1d26135874895d7)) (q (w 0xa5c5cbcc4d18d9 0x8144884c6d95f2 0x2acc4804205916a 0x3f6a915c9c71416) (w 0x174c091522d8412 0x48be29b85590aaa 0x44ca918c5b70b45 0xc041085133821a)))))))))) (q (q (q (q (q (q (q (w 0x3efe2c88fbe8423 0x1cd416a84b50f91 0x33446698413081a 0x1b7612386dc85ab) (w 0x8cc1de877b213d 0xed635d83b48e6b 0x214a3f6c1470fd9 0xd44137834b065a)) (q (w 0x39ce73983f4a13f 0x3ac2294c52922dd 0x3cf431d863f0b66 0x3cf63b08eba9d63) (w 0x175c449516f8bc2 0x6240f752338b96 0x44062ec9100a46b 0x38a236bc76f0dad))) (q (q (w 0x183c0d54e298eea 0x44ce08c91328357 0x2dc24b4c2a912d1 0x8c487f4b71846a) (w 0x37de2f08df6a1ff 0x376a51ac7731469 0x9146eb4ddb8ee6 0x263e2bf898e9baf)) (q (w 0x2b628ccc53b2331 0x14f467f4ad98462 0x462e29a918a99ff 0x400a4a9c62512a5) (w 0x1de48075003a272 0x18ae3158edea01f 0x301a3efc5150fbd 0x140544c078d2a)))) (q (q (q (w 0x3b7e2c191e28153 0x406289cc62523f9 0x165c84350199b36 0x386e38f8e1a8b2f) (w 0x43ca5a7c23b169d 0x8645bb50878406 0x3e467108f9096ef 0xf42879c21d2385)) (q (w 0x7e404b43d1a1be 0x2536667894c812f 0xb52456c0711159 0xa3c5fa42d5999e) (w 0x2a160858a8497eb 0x35406782df0189 0x254634a895085bf 0x38f286fc51309e5))) (q (q (w 0xa9c6234e3d8ede 0xfbe30483ee988f 0x3cf22d0c5a10e61 0x13f47d851c38c2a) (w 0x17841e481c69f63 0x140058094a3c7 0x5140a5886ca3fb 0x1a1c2c391b8a46f)) (q (w 0x48e608a8feca373 0x1de43548c771851 0x36660528d98a477 0x26ba91ec0a30385) (w 0x48fe4dc86750e12 0x252e4a583631b3a 0x367630a87610ca5 0x39aa920c6151c81))))) (q (q (q (q (w 0x1c444d74e6b8216 0x185c8048c0ea487 0x40262908ffc981f 0x3fc2922d08b139d) (w 0x367460a8ff18ee6 0x8f484589cf0bc2 0x402628a9008a48f 0x491c8048ff10cb1)) (q (w 0x273c11e85e11b3a 0x45fc7844ff1a116 0x16044f884a1248f 0x492684589cf1fe2) (w 0x37dc30a870113e9 0x3fc42c089f12492 0x2592924d08b139e 0x1d84784524b8e0e))) (q (q (w 0x49247fe86130caa 0x27c411e85e12012 0x422c4e78ff10b02 0x18346fb9246a013) (w 0x16044f890090952 0x37de84589cf1fe2 0x3fc628a86130ca1 0x184c7fe8e792229)) (q (w 0x24bc79592151a66 0x16043b980c70bc2 0x37b48ae4e79a48a 0x3ff4309898f0c9e) (w 0x1d0c37a86b52013 0x31c2f081b51de2 0x6d63b992450b02 0x253c18383e92185)))) (q (q (q (w 0xf0c1e489ef12fa 0x24cc28f89130716 0x36747fe861713ea 0x6d432c869b0ca6) (w 0x37dc45b85e101ce 0x49142c08773018e 0x6fc06f8db2836b 0x160430b86471462)) (q (w 0x396c240915ca187 0x1cec37a90c3222b 0x178426184c50a32 0x12842c08773018e) (w 0x244c88489f4a187 0x7d4113861501f6 0x42cc32c864f11ae 0x49143b985810bc2))) (q (q (w 0x253c1e1897d0716 0x253e73c89bf0792 0x1b4183812915d5 0x26bc4f785731226) (w 0x13844fa88d720d6 0x3b7c309898f23b2 0x253c8618ffd12a6 0x22dc2f083c312fa)) (q (w 0x16043b980c71bee 0x6d60da92451b1a 0x1bd435a85812011 0x31c0da8ef10e86) (w 0x49142f087730b02 0x15b428c8480836b 0x1bd4250864f1cb6 0x6d492589f08a33)))))) (q (q (q (q (q (w 0x253e1db8e16836b 0x47924c7c70712dd 0x18448934aeb9cfa 0x13849008ba29bef) (w 0x191426085cb1ff6 0x155429a8ba28c8b 0x18345d14e79897e 0x1664329869b1ff6)) (q (w 0x388c5d14ef192de 0x39e477881670c8e 0x33bc4b785990c8a 0xcc48f48d8e8c8b) (w 0x425a323c40502a6 0x388c54d81670c8a 0x47fa322c6150ece 0x13044a98ffb0e4a))) (q (q (w 0x18543b38653212e 0x281a677c8e10b02 0xc0418389450d1e 0x381c55488130812) (w 0x246445e888f07c2 0x8b41218903130a 0x33bc0fa8239048a 0x102647086451392)) (q (w 0x2f52322cd370ff1 0x19d462d89f304f6 0x1a244a2468f8d02 0x379c3e087e30d1e) (w 0x1a3e0998687136e 0x91c32985af1925 0x160448181f70d1e 0x191c4c286150ece)))) (q (q (q (w 0x254c32b468f81f6 0x177c11f8ffb111f 0x1d9c2c08de10b9e 0x254c8f64cef8c2a) (w 0x34243378ffb0eb2 0x392454d85d70b96 0x1a3c4e492152402 0x24dc323898519de)) (q (w 0x1a3e30a87670b02 0xd3c0ef840107a5 0x254c37b87270cae 0x3fec3a987590cca) (w 0x175c2e5866f1aaa 0x388c7248493167a 0x24dc29a92152402 0x1b2430a87670b02))) (q (q (w 0x1bd488a4493a3ca 0x1d9c2c0867523fe 0x34de3438a9b8c2a 0x34dc25084a90be5) (w 0x37842004de78926 0x37c1758191055e 0x1d4c3ab81d9070e 0x3a5429d87251cea)) (q (w 0x193c4a989371ff6 0x6463b385810c2a 0x18542c086750a31 0x1bd48ff41d98ece) (w 0xe1e30a87672326 0x25ba54dc4a11535 0x16044708aeb0812 0x1a3472844098ece))))) (q (q (q (q (w 0x18543b38a9b08ee 0x379a346c4a1070e 0x76483184090d1e 0x25bc0ef891902a2) (w 0x312c343866f0eb2 0xe1c34686f51cb6 0x18543b385810942 0x2fb20ecc40902a6)) (q (w 0x9ec1a789f30dfa 0xc0469d8d3104aa 0x363c1b0894500d6 0x4cc32383e123ca) (w 0x195c0fa840912de 0x18542c08ffb12a6 0x6e445e89190ece 0x195c11e8227036e))) (q (q (w 0x33bc7fd898512a6 0x18543b385810b9e 0x191c522865686c3 0x3fec24989530d1e) (w 0x1d9c2c0862f0be6 0x18541b0896f0812 0xd842548d3686c3 0xd840c8865286c3)) (q (w 0x64630a87670b02 0xd8632984c10cad 0x1d9c30a819103b2 0x2df44fd41918b02) (w 0x25bc0c88a0e83b3 0x1a720c8c96f1746 0x21c8f343878da6 0x124e13d88448813)))) (q (q (q (w 0x191e5ea87dd06ad 0x16b2346ce5d1a11 0x2eaa347c18b0b9e 0x356a3eec5370b96) (w 0x41441c4a0f8b0a 0x21c6864a45822a 0x2df612c879c9537 0x2da41bf8c47055d)) (q (w 0x14e4196879f1522 0x31ac37e8c028f3f 0x1fc0398838988f 0x52c0a2883899df) (w 0x34de3838a0a9a1b 0x356e4f3896f0322 0x5fc6238d0d1705 0x34da623c11902f2))) (q (q (w 0x311e623896f06c6 0x25bc3898ed513b1 0x16bc5ce863a9a6f 0x222454b853514ca) (w 0x282c389871713b2 0x311c0fa8d5b06c6 0x2a440dc879e973b 0x6e48d3479fa3ba)) (q (w 0x1c4c4ec8a970a6a 0x10143cf8cef0492 0x311c6ad862f126e 0x6e608c8b9d02f6) (w 0x340404985a51e61 0x2a5c1c28535005e 0x90411b8b8113b2 0x5ec6238d5b0c5e))))))) (q (q (q (q (q (q (w 0x6e44c242498232 0x6e669b8b9d0492 0xd7c785905702f5 0x6e44b742498232) (w 0x118c68641b98492 0x25bc0dc8ba3070a 0x6e40a48b828373 0x31ac0168ed28493)) (q (w 0x46fc680479f8232 0x9245c089d90a6a 0x46462381b90442 0x31020dccd5b0c5e) (w 0x6e60dc85930afa 0x282a124c2290fd9 0x3a623f6c98f0d12 0x113a49bc14b0b0a))) (q (q (w 0x30fc247844b1fa2 0x113e41a87d51042 0x312a410c02d1071 0x20e62c181450a7a) (w 0x1f9c4f98c5b1ef1 0x18fc43086750d02 0x22f47a585f70426 0x2a6c4818f3112de)) (q (w 0x444522805f00e6 0x1fb44a2817902fa 0xd8c78e819113ce 0x27644c78a0b0b0e) (w 0x1b044224a919702 0x29443bf83ef140e 0x282c0c889e7130a 0x2bfc303844e87df)))) (q (q (q (w 0x16c42dc827915de 0x43cc4068815081e 0xfbc18091a907c2 0x17c61282070716) (w 0x5fc4db88bd1e96 0x25bc52281bb1e36 0x5240a58d0d1232 0x3b6c2c389e71522)) (q (w 0x263c505819106c6 0x276419889a113fa 0x25140dc89c91702 0x2084769440f8fda) (w 0x113e2b78f310a7a 0x15c47698c5b1f35 0x218423386810fce 0x25147a5863f15ea))) (q (q (w 0x6444f381f50fda 0x113c2fb805f136e 0x161c207816502d6 0x113e5c089d906c6) (w 0x59422791b919dd 0x282c2078b8113b2 0xe3c2248c06889f 0x297c8da91570a8e)) (q (w 0x1b1443088571036 0x2d7c6dc87450c82 0x281c3c483030a06 0x261433a868113e6) (w 0x16f44db81f50482 0x2d72224c19113ce 0x27cc5038c5b1f4e 0x15cc33a86810bee))))) (q (q (q (q (w 0x2bcc43084670fce 0x22f47a5806f0c82 0x44448185bd0892 0x1fb44a2817b01ce) (w 0x161c1b1840f03ea 0x276476d819113ce 0x26dc0dc89c91702 0xf8424983d48893)) (q (w 0x22f47a583ef0602 0xf56505819113ce 0x2edc18185031769 0x261448183e10b7a) (w 0x25bc1ea8241046a 0x112409481491232 0x1fb44a289b7089e 0x6444f3840f03ea))) (q (q (w 0x2e044ec8a0b1db6 0x282c34381b91392 0x179c67d41b9931e 0xfbe0388a1687ab) (w 0x4be0ad812f02c1 0x1902207cb012359 0x2b5a224c509040e 0x86c65d444f8482)) (q (w 0x1fb665a8f2e8927 0x1522406c45f0ab9 0xc6c1884821a312 0xc6e1138c128623) (w 0x1e6c4a6918720cd 0x57c076806323ea 0x206c3e28a251bd2 0x2116592886110ae)))) (q (q (q (w 0x7060e084cf0379 0x2182267c4cd0bd5 0x217245ec6411c3a 0x217610a83a10b86) (w 0x1fac17c83df1f0d 0x2d6c3e3884515f6 0x289466988611036 0x211610d8b2510ae)) (q (w 0x2a824a2c0a31749 0x37924a6ca2f0402 0x285e28189d98b86 0xb3a522c6bf1e99) (w 0x4c481a4a91806a 0x20d48fa816102be 0x18fa54dcc8b093e 0x485c54d4ad789ee))) (q (q (w 0x435a54dcc891f62 0x80c54d4af3821e 0x2bd61ef87989537 0x290217ec6a305f9) (w 0xfec3154b818d76 0x1a42484b838292 0x2e8e09b9074973b 0x187630e82271ea5)) (q (w 0x36b41b7808523cd 0x40b25d2cf9d0292 0x15fc3464bb58952 0x13b62768fa2976f) (w 0x304e0de81891ba5 0x3af261fc5f71919 0x334262852b09c6 0x310605b807301a6)))))) (q (q (q (q (w 0x311e19681051c4d 0x3012606c6191819 0x38646554c0586b6 0x3016602894698b7) (w 0x3962635c619206d 0x1aac3344cab81fa 0x33be5ac89468d57 0x212a686ceab128d)) (q (w 0x251a69bc5cd0bba 0x12dc25c4d5b877a 0x183c30c884a8973 0x212e3608b5c8c33) (w 0x37125aec457136d 0x2d661fb8a4716b2 0x3a6c7c50323ed 0x2c1a6e2d199232e))) (q (q (w 0x15dc89d4b0789ca 0xee418b84369bc3 0x379e39287569bcb 0x387610186032361) (w 0x272272cc20321e1 0x1ddc55e4e798b7a 0xe061c082ae957b 0x3a6629186af09a5)) (q (w 0x2b9418b8a472469 0x323e3128c8e9d57 0x3af62448c190dd1 0x3dfc76ac10710a5) (w 0x3542778c53518c6 0x16ec3fe4f0b8296 0x3d2e38889ee9e5f 0x27ba7bcc61f1769)))) (q (q (w 0x42c4294f9b8e12 0x2c7431c4fa3823a 0x3bf607d8efc9f4f 0x25747d8c6752485) (w 0x20ec09986449fa3 0x3ec5c4464581e6 0x402603590f69ff7 0x426a308c6110d1d)) (q (w 0x1a3e38f8d9b0c2a 0x1c9430f818d1525 0x40b61c98336831b 0x29cc23b920710a5) (w 0x10358b0a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555024665588318212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1139532216055480348),(15,1315075283132653581),(17,1333091880732368901),(18,12101392913610580230149),(24,66800826099900788803485832),(25,584376010969011970168549965992),(26,116561655931021),(27,1139534415212847257),(28,954875284611965077),(41,113260906021007),(43,7969822193993922060423),(51,10330415394599735599109),(75,386578382959305066761281567924922548912145),(76,1153061709319610556),(84,68009641239055924328562821),(85,41210530509533317509903960959219826808),(95,6862963503626974257287),(97,4503205020737253030085446568378502),(99,9445872500154771898583),(112,77380587521267887567216724),(113,116010960257179),(114,968373436022988947),(116,168797668190788820784223236571619326476292),(120,435579043268545366038795617218795504050182),(128,8228216236355917185054),(145,810733705035423879),(147,16644882552),(151,1012719580152844817852717539348),(156,10330568516987066195975),(161,9150301217023463555192),(171,6653175108602654943965477024768021),(180,8265100717857529208985),(193,5030626909475928572693020187893799),(194,1139547610023633080),(198,5172559208745083154613084496306308),(200,138555177050236),(213,1148557008301678808),(218,1139537164662710374),(220,138550613057660),(221,65289410679069454651039877),(224,7564011834922329391252),(226,67405731857672160349945996),(236,103064062397431580375326742),(237,139652204798036),(238,1153060606586691772),(258,8264852992934283845665),(264,11806479192864413949969),(271,17613569161979717850374370065301831696),(292,6789117975588439728263),(293,1315111018065862660),(294,252559716987521837668862312452),(296,2031743),(302,1315075283132653572),(303,9408812373322373521543),(312,810742502202318980),(319,1459212463857246212),(320,10847144912193109417990),(321,55617081744409742328144007),(322,8523364128893101547655),(324,105014636109975),(325,126455515512999),(326,126455112851590),(333,101716705206406),(338,311992928758686608703401328670),(341,2081016),(343,102266259734690),(344,96725429056282854917668884),(348,477899565477699965141404532760),(351,105016045478050),(354,851279296895164548),(356,8191345248066774179987),(357,262466260059102798556430442500),(361,1657386790648406055),(362,517282369375186869726752533728843304239136),(365,9445602261634188107936),(366,633901773380059439514267467926),(367,515045321926098099812703469702),(368,633902377326338797979305238685),(377,11806488200064071442464),(382,13577366650331427348521),(392,1085469776657268881),(397,77379554463061318959358109),(404,1080966726785761424),(407,12081062043),(410,1387177408263987241),(425,1072075116632156291904443719688),(432,9445746397715736666272),(435,1139547609419489449),(446,631417430082859085714297127046),(448,1130507421997170850),(449,981889732597473426),(450,968391031027835033),(451,9408970012505484394658),(458,1711436584052023325),(468,14020088508101261893661),(472,77078355922229801415622816),(473,851279847053607069),(474,9445872497405053116589),(475,1139514621251829917),(480,9334921801041160978591),(483,1139510223473844372),(486,18135842793220184280825864),(487,5111711971772587458231506138464396),(488,5192928280498898716417396143538332),(490,9335020892328060952733),(503,240188780772654411993527296020),(504,9335169515514951745656),(506,1148524020670759074),(512,105565935476894),(513,628940642682630719701058314375),(516,65289410570969868984828037),(517,11806479192865823432752),(519,67797767502730360792979213779187810336),(542,1062180362136924143384868921369),(543,12027736546106405347334),(544,887298196832829572),(545,896305396087570564),(546,950348591616016516),(548,12987016787981905420305),(550,1459208065542299652),(551,65289410719603500095029393),(554,7969916788280344584325),(556,7969952822025367265413),(562,954875284611965060),(566,13503584176538181550126),(567,7969862734086948462728),(576,1035941177416278150),(578,89463204195910830438817830),(581,227806659853984634505198206984),(582,279796513287508077533527703569),(585,106390084249001693230407705),(591,15053020595190753755202),(593,923326993851793540),(595,932334193106534532),(597,711654512695975969),(598,631419243840446821342454792354),(599,119860593524899),(604,208915598516293),(613,65289927228437564365152392),(615,9298226489421435977940),(620,1657386792527716400),(623,1657386791655301168),(630,126457260597391),(647,9150670547930928717944),(651,8892371093253319286929),(652,5192918373956085552022920585994445),(660,77380144799411771899355281),(664,1080987069898621072),(665,1080973868241920017),(671,9408852893621573304462),(674,462804790350056340991316879557594156417028),(679,29319845709414273399390228),(688,12618009843414641926169),(714,1148554809278275768),(715,631425893743940267971311108120),(717,977365239832690760),(720,1711436584253612092),(721,1878052727834763290),(724,1004404982089474194),(725,67103352950413652806238343),(740,2515281262251981731506388558430236),(759,1135030266232471708),(762,2891897),(767,119687567288493311217205314),(773,2555846082063747991168796903096350),(776,9224385467181551575197),(780,9408852910117939150934),(782,77077322994646862515134621),(784,1004420928699408543),(789,77076954032733892203765910),(790,1144037465621373086),(802,309501634506863773921598185480),(803,180757986115227590320183255062),(815,2213847997219260760072),(817,711652314142883973),(818,972894631594598548),(819,1153060607123431581),(823,131405062922374),(838,37389040616189916651943964324111057053),(839,1148557008301646017),(844,1135039063399170220),(845,9445746396616225054880),(846,1148555905367113890),(850,1639371844329504812),(851,1639378441399271468),(853,1085491768769151140),(856,77380587593335930254500013),(862,7674552683927042113669),(867,14093884491595489198127),(868,1121520016703365301),(870,1148557009375387855),(875,1148541613930717359),(876,1144046262788341966),(877,1144046262788341934),(878,77379554463065167384551569),(879,1144045712428351662),(886,77078356138407532338520226),(887,1148550409084084386),(910,1148557009912266936),(919,1711436585125765173),(922,76472859994754359898685599),(931,111225861386499596363489328),(932,1139534963693494445),(936,633902378027508749007809142960),(946,1157562001888608368),(952,1157564208629350464),(967,75264118773201901591314632),(968,1751936540138848260),(969,1769950938648330244),(970,1787965337157812228),(971,563000535318700052),(972,1751958533056086060),(973,1823994134176776196),(974,1842008532686258180),(975,65289853400927223210385541),(976,229252201357332),(977,563009333223923732),(978,3514653),(979,3547445),(980,7822320286348798533641),(981,3350797),(982,3350799),(983,3481873),(984,3514641),(985,3547409),(986,12987079838376621506589),(988,212945636025492529259076435972),(991,3449113),(993,3514649),(994,3547417),(995,13023815693936053395461),(996,262470492037476332793191841836),(997,3547421),(998,3383583),(999,3547423),(1000,12987016787981905371153),(1002,3252517),(1004,262474118335261271873208705030),(1006,123709756711113),(1007,76472860107361394892087380),(1008,1589797059492626440),(1009,3481897),(1011,3547433),(1012,14352044320389790793794),(1013,1783483730447679532),(1014,3568500365629846266118971612470086499058311193),(1015,14905446628856040898589),(1016,1842030525603495980),(1017,154485410668564),(1018,169882935853116),(1021,2150190453584585897409895756611588),(1022,29319845709414272392757277),(1026,3547447),(1028,307041168527758110209454997532),(1029,3350845),(1030,8117540287063461625989),(1031,9408843892472384053320),(1032,11474167580812160262173),(1037,3547457),(1038,1787975236655292420),(1040,122416283436329225825755142),(1041,14942340130748496445506),(1044,1481746407060275248),(1045,3481929),(1046,3514697),(1048,981901280825409620),(1049,1148538315798208669),(1050,14610298737421724516418),(1051,1860038329325281306),(1052,1148541614467260563),(1053,1387177408263856153),(1055,229254349103124),(1056,4612068860133533540381),(1058,170159960956085299831520625130412318318617),(1060,3383639),(1061,314470925933356883129001181216),(1062,80273342496822),(1063,1121515609998917656),(1064,1148548761762881695),(1065,9798992004),(1070,4612122911576070422557),(1071,684627416702812184),(1074,20771337609743357579739415999789916185),(1075,37480722203628425615786028),(1077,13540387581146570522690),(1078,1008886589873487968),(1079,311994441502579288907440308268),(1083,3481969),(1084,67103352950414751847989380),(1087,309514328670750137590145556488),(1089,544971293066657824),(1090,7268526131177983385617),(1094,9408978994412616229012),(1095,633902377437149884406499500192),(1096,229256563753020),(1097,1117012568181407864),(1098,563000536660934676),(1099,235303877705788),(1101,38387453493361538668937248),(1102,3136239255646682480669),(1104,725166961448943632),(1106,828761848581095571),(1110,20106723552424035064771149813984206852),(1111,900799093062967305),(1113,139654620708967),(1118,279803768724182830155590606880),(1122,633902378469951348412146450456),(1123,810733705034899477),(1126,631425893781113018884086472866),(1129,139654621610104),(1133,7121127828872801714200),(1139,139642339319839),(1140,9408965504507206557855),(1144,77380144799411771899838671),(1150,1753209),(1159,77380587498742195131195553),(1166,1139516819536814132),(1167,15089819494550180372486),(1169,900806791725064255),(1170,1337631218984419376),(1173,1148557009912447198),(1174,118211795820692),(1176,633902377068084380947371524255),(1177,77380587521266241387331744),(1179,7933005276386017091719),(1180,5192925790412392166615818428465168),(1181,833250051756556328),(1183,17047683126),(1186,72845455256526777952116878),(1187,1474612),(1188,9150296695275450998807),(1189,9187491968584946090036),(1190,6491002499061430173371440797311001),(1191,76473782525628771802038429),(1192,1711473423597674603),(1193,9445881502405955821775),(1194,126456723087424),(1196,67),(1197,1445681871416770596),(1204,7121222419309793493125),(1220,106389641527147772022104089),(1222,7047444454062500708488),(1223,16912449657),(1224,12101573072442572177416),(1226,3579051193653321211912),(1227,77380661294731187990306971),(1228,29319845686892426971840520),(1231,1116972980930379896),(1233,968389381894357087),(1235,5192923322692747408753945948192913),(1245,77380144848943670346965168),(1249,77075699505508196780597405),(1256,3394583733124747919368),(1257,9408965504507206680751),(1260,12987070831176628543513),(1264,1008926177124515936),(1270,10330361345906179227665),(1275,202326246514736),(1277,84627943648308485461057558),(1279,136353804124215),(1281,1144034165945630846),(1287,8523395679382079217814),(1288,11806208974138932191261),(1289,12101573072442572193800),(1290,2892057),(1291,106390084321065883868045337),(1292,828761848849604741),(1293,77077323026176458423279776),(1294,1387155418501259289),(1295,9408812373322977894598),(1296,3383607),(1297,1265545583842869270),(1298,3416445),(1299,14056855885013754445856),(1300,131401304367238),(1301,1153061708313116883),(1302,27808430126420914249924633),(1303,1148557008301646014),(1304,544759509646406076895413289100),(1305,74959046136860937992806449),(1306,1139547610023633044),(1307,1153061709319864540),(1308,9408812373322977501337),(1309,3383679),(1310,1013428127551529110),(1311,968391031363379333),(1312,626472622134718654160500687036),(1313,1148557009912430812),(1314,13577880060690088665136),(1315,869299742987010207),(1316,8486475169637499846793),(1317,9408979015305954599074),(1318,9150310206077084893214),(1319,3121473),(1320,1157494381789249600),(1321,1148557009912299708),(1322,1148557007965921461),(1323,77077323035185857238147225),(1324,1153061709319864508),(1325,8191322753158112985223),(1326,9445881521097653362847),(1327,3416405),(1328,29319919527918515213860884),(1329,110511120121880),(1330,3514721),(1331,2892097),(1332,1445708813008764960),(1333,2629941),(1334,15827743316089871400992),(1335,15348127970173423058976),(1336,229251731456020),(1337,1040449724912705683),(1338,4612100396326712680473),(1339,1013428127752511641),(1340,1139528917520589001),(1341,8191327264457543041159),(1342,77378373727300121617735825),(1343,1148557008301686972),(1344,534854480019500388186961190964),(1345,869296994543542434),(1346,66498890031623881197068435),(1347,67101249760377172994998414),(1348,61151627840759840220177419432091844640),(1349,689132662241542196),(1350,1153060609002799292),(1351,77077913330979720920457388),(1352,584371778990724007074964283556),(1353,7933005284632488460420),(1354,9445872513898734166197),(1355,990910129817165977),(1356,77378373727310567179542673),(1357,7140101458947501073167453675315225),(1358,9445872513898734067869),(1359,1153061709319749822),(1360,1441256888481480736),(1361,65287861030954679141466247),(1362,1139528917520195737),(1363,633901771793477300343650123924),(1364,3416373),(1365,9445872508950931939516),(1366,9445872508949925167261),(1367,2213847997219260776468),(1368,3394583751268568899604),(1369,68725181423645),(1370,7969952819276588228755),(1371,9297843613625530097688),(1372,1013428126947205273),(1373,1139534415481462938),(1374,76473450434700799750308045),(1375,9445872513899069612189),(1376,68009752068149049088393352),(1377,544758907139085310978716827701),(1378,563000534983155732),(1379,563003283292266521),(1380,4612100382582011887636),(1381,1711436584387575837),(1382,7969952819276588228756),(1383,972894631594893460),(1384,176475643224084),(1385,139652338729015),(1386,106389641527148872808505361),(1387,12986944728737727979552),(1388,8302025743298309906577),(1389,1121498015665127448),(1390,1139529467276443853),(1391,2398355985748044546068),(1392,65289410679057909577621637),(1393,68010121106633660036661453),(1394,869296994543485073),(1395,711652310518341665),(1396,10201587736),(1397,1153058408301273140),(1398,11806488217657465503775),(1399,3449161),(1400,2892105),(1401,65287897924442826694860933),(1402,117571946960034927953240108),(1403,1153061709319880926),(1404,900803498021822473),(1405,14647012062339038109700),(1406,1139514621721690274),(1407,3449129),(1408,123314603042287727034376258),(1409,959382182504931349),(1410,14020543417298191360060),(1411,9408839391622005768371),(1412,4612122919274463854624),(1413,4612122918174146920480),(1414,2793801),(1415,14020088499304699371552),(1416,1139531116677685405),(1417,869295895300423853),(1418,1878069770600489028),(1419,95668787273862),(1420,12987070831177568067609),(1421,1139534965237276850),(1422,1589824000480419869),(1423,37782916796576829731733536),(1424,29319919527907518889558048),(1425,1531274456545533977),(1426,12987016787981905764384),(1427,14363033684),(1428,176480005619772),(1429,16107167856),(1430,1697925786579247149),(1431,279803768023152502811975254024),(1432,279803768023161519357078847496),(1433,14228119636),(1434,279803768724151291762180300820),(1435,17047388244),(1436,77378373727307818400473245),(1437,1261090910939324424),(1438,1013428127954018461),(1439,9445602263833211363488),(1440,77077212197062438848536726),(1441,10330613552982870114321),(1442,17047404670),(1443,13422813256),(1444,1261090910939324436),(1445,277331515939624790701357154348),(1446,99136086609449551411879961),(1447,544751954487240799467821211788),(1448,1387155418031357977),(1449,194069977014292),(1450,3579082728199984250900),(1451,12101573072442572193860),(1452,58337718281403862839713940),(1453,4612194975767178092576),(1454,1135024217307185224),(1455,34156139337732942207516704),(1456,1589814653826416708),(1457,999917878962077875),(1458,309514328670786163637647212552),(1459,7379400274594278998037),(1460,828761849185280148),(1461,24181209932196912868540424),(1462,279803768023161519357078741012),(1463,900799097895395409),(1464,8117414155484079988869),(1465,1139548159443697837),(1466,1265547233580154912),(1467,29319845655362828647956497),(1468,29319845686869884097691656),(1469,864776896871931929),(1470,123615100264526885496700934),(1471,67102393472023290916814995),(1472,5132063720527172475002407752269997),(1473,77076954032735541471207577),(1474,2433305),(1475,27808430090378922017603604),(1476,154487558414356),(1477,10330424401798990340103),(1478,2629913),(1479,1445673074249875476),(1480,1153061709319880894),(1481,702614874425565238),(1482,1013431976379195542),(1483,1080969473349263401),(1484,117661971939383),(1485,10330415389651463372805),(1486,12101424440460393521157),(1487,66498779238544706425299091),(1488,62870636653085369849487502),(1489,10330505474288394600455),(1490,22655851420990446206390457455807529155595026538649),(1491,154489773064252),(1492,990910679572709509),(1493,1013430876733325513),(1494,5679624391829790533496166651469832),(1495,1753142),(1496,235299515310100),(1497,1445708812874547232),(1498,9445881515601102094555),(1499,4564091872093458728512109260570781),(1500,11806353092076122742801),(1501,4868332964281059952614886513688712),(1502,8191075032088595030158),(1503,186926976696405),(1504,124258908332187),(1505,828761849185075333),(1506,68010194893611054185111712),(1507,1661854653530554376),(1508,19647258394216945212899348),(1509,972895731307806868),(1510,11806479192864883712025),(1511,15033172055),(1512,562996686692261908),(1513,22064667280066536146149396),(1514,10920801280799883444249),(1515,633883637795502616463772221585),(1516,702645110458204181),(1517,1531292598487195668),(1518,102765778919598051369156633),(1519,633902376256405123706014400657),(1520,1153058408905760952),(1521,10330361346456203501573),(1522,72845455265533977341075592),(1523,66497856833787026402869393),(1524,12544348980005004877844),(1525,1535771458297954312),(1526,8523409190731657134287),(1527,1013430327178879174),(1528,5172571580286572660634116523557012),(1529,869298643609600157),(1530,7464738912279247242942079039774737),(1531,129757540024389),(1532,562996686692261913),(1533,633893309312739995191453434013),(1534,16710697014),(1535,42540407589477549259031706479166587036),(1536,7933059319581075726472),(1537,65288783476258500376731781),(1538,77077913200359937154424884),(1539,4575283464424686731308),(1540,139654687866952),(1541,633898145016036472503902929055),(1542,77380661380305078804144288),(1543,77379554463065167250063519),(1544,77380144799408473029337248),(1545,262729560241413001934077090652983817019532),(1546,77379554476576516559077533),(1547,1071983720074371111),(1548,1040455769877504071),(1549,7969822190145161576581),(1550,9334881263145278742681),(1551,12986944727639021322271),(1552,631422264494694302494345109649),(1553,11806425149670160670752),(1554,846777897163235461),(1555,124257968619629),(1556,1153060609606951100),(1557,841874186793285181288087486549),(1558,7969952822025031950489),(1559,1022420481855627428),(1560,1711436585461579853),(1561,12101573059248096878609),(1562,1022418282630906004),(1563,126458065313876),(1564,9445881521095975510191),(1565,1391665616876118045),(1566,9408852906269715513494),(1567,8227684756621554352148),(1568,39881383628527908515178591336019402887),(1569,67102393539577835217404049),(1570,5030552625516973389041000359534712),(1571,9187347846801680179347),(1572,1153061709118161007),(1573,9408852906269715611798),(1574,1080943079768596521),(1575,72846082459336082153635976),(1576,8855301943827497287845),(1577,8855121781692070961176),(1578,77077544328550300773507217),(1579,99136086609449551411879953),(1580,3023129),(1581,1148557008100139170),(1582,61146779985817524438604509915531132972),(1583,6494006103054195196039),(1584,8855337958878606925848),(1585,9335065929974743187604),(1586,968373436358566035),(1587,1139543209829343394),(1588,562996686222499865),(1589,77380661380305079072579744),(1590,732933046185684404675587416102),(1591,1134992872366907446),(1592,77077913299456171521073309),(1593,9445746393866841956512),(1594,959382182840967316),(1595,138004548583588),(1596,9445872506202152796324),(1597,77380661434348271983411359),(1598,9150454357554480742416),(1599,869296994542600208),(1600,1531277205727518788),(1601,65289669037080275546341511),(1602,9445881522746920779935),(1603,869299739899117598),(1604,12986944727088862855199),(1605,10330559504839942021139),(1606,3579091739247865233428),(1607,9408956492909435781240),(1608,633902378470284645573112332408),(1609,27808430045344575414018068),(1610,42041906434598487902924655738575257632),(1611,77380587498728999716487330),(1612,1148557007630377119),(1613,8117540287063797440669),(1614,9335025395928627847325),(1615,1148557009912176828),(1616,9408812373322977894601),(1617,9150589481488032718968),(1618,1139543211976859805),(1619,19647073881740212246355976),(1620,9150553421901131186296),(1621,1387177410411536413),(1622,9408924951217557463185),(1623,53199119357155448965939336),(1624,6383334645262242160775),(1625,12987016787981905797152),(1626,983009019136208714960300400665),(1627,10330505466592283009046),(1628,869283249304879120),(1629,12987070831176964505632),(1630,990910129817329812),(1631,7969961827575153287318),(1632,1531292599292960835),(1633,1148557009039663292),(1634,36558131129541748269041708643156959240),(1635,77380661164111953040498845),(1636,1148557009174143191),(1637,1040453574143418569),(1638,990909029500035219),(1639,208915598762076),(1640,114859759342597481028755488),(1641,1711436584052072507),(1642,10330559509787811454981),(1643,869298644079050780),(1644,2302073),(1645,9408979025201223557279),(1646,9298163434072474353694),(1647,77380587498735597255950484),(1648,990910129817288852),(1649,1004420922859765790),(1650,12101424440460527869977),(1651,7268863942938726662278),(1652,10330505466592283009044),(1653,11806479192865621934111),(1654,1333088032240345093),(1655,869298643609600052),(1656,990910129816248341),(1657,1040449725718405270),(1658,1265537886321950728),(1659,14508622630536774728974344),(1660,1697901044883308552),(1661,8117535783463230546077),(1662,972895723387936791),(1663,972895730300821651),(1664,623989487689483388551901184148),(1665,11806208974137992618001),(1666,828761849185149061),(1667,72845418376549429549342860),(1668,8043748802220925706402),(1669,1711436583582441549),(1670,106115422822452),(1671,1589788262325731336),(1672,14905446628855839596585),(1673,29319919527915765965029384),(1674,19647332235236435579551764),(1675,631424382328659081766752018552),(1676,999917329072046230),(1677,279796514173050877211459133460),(1678,9335169515514481582200),(1679,9408924967160811716770),(1680,24181209923189713613799432),(1681,89464311009554755215458329),(1682,927837191354343567),(1683,29319845686869884097708052),(1684,67103352950441140932509842),(1685,38388006895682649101434911),(1686,4612122919272316141597),(1687,122408425186410819356295234),(1688,18740379517029239962648584),(1689,1121517267924459668),(1690,8228216240753963761694),(1691,9335065932723589333078),(1692,1148557009912430780),(1693,14508622630536774728990728),(1694,14508622639543973983731720),(1695,2292152473992968654439164059787272),(1696,8855446076609772716231),(1697,42540367064263657467487037007441707162),(1698,279803767727882993844539785224),(1699,1130504673687797908),(1700,7647018130941633255795549609861128),(1701,29319919473846178935914504),(1702,29319919473846178935898120),(1703,1134960438653132854),(1704,8523368657784918950023),(1705,7121271974300132548756),(1706,7859209291242790887558),(1707,13614134027244725207072),(1708,279807093454717276362448961568),(1709,139101174472756),(1710,255035295425001063863829135382),(1711,972894630655205523),(1712,255035295425001063863829135368),(1713,1080995317645164735),(1714,77380661434356521609445582),(1715,69823657410009289765077124),(1716,66498484090639526938181777),(1717,9445881521099398168751),(1718,1148557009375371469),(1719,15053002578593220976646),(1720,186931204554819),(1721,972895731105652807),(1722,7674638256168252850309),(1723,12986944721041146249247),(1724,1148538315999994054),(1725,11437274089914821238809),(1726,1711436585125814325),(1727,1076486768202145926),(1728,1153058408234418329),(1729,12987016787982040137801),(1730,12986944728737324933137),(1731,515044718053547161499015979150),(1732,1387177409069359124),(1733,4503229787093308596941964618891398),(1734,1139547610023649464),(1735,4464621025928092917792),(1736,9335178533710866424028),(1737,10330613570575056158737),(1738,58337349278960148035158152),(1739,3394583752918306299933),(1740,61964864567030738534408327),(1741,163),(1742,77078356066364783855329440),(1743,1148554808674230456),(1744,4612122919271846379549),(1745,4464621025928227135520),(1746,1878069769794920477),(1747,9408979015304142626978),(1748,65288783381669163501232261),(1749,65288783381671362860032133),(1750,69823657410009289765150852),(1751,7785431311701242953865),(1752,569517707998579934010404946054),(1753,8486475169636828758163),(1754,7969822189595405721735),(1755,1661881594988331040),(1756,34156213124709237045723168),(1757,7969961830870466764935),(1758,65289927187891973176565895),(1759,7969822190145161560199),(1760,77681453790995008613195909),(1761,62870636653085369849487496),(1762,8302007728900404772999),(1763,1139527816062607517),(1764,55616491367525793297211525),(1765,972895731307823254),(1766,1148557007496159389),(1767,9335174015816044126392),(1768,120960709206217),(1769,477902286077402023408285507729),(1770,9408965514402811355295),(1771,9408852905719489896601),(1772,12101573059248096747537),(1773,1139547610023633084),(1774,77380144799411771564171424),(1775,1531276106215890964),(1776,9445746396066402181280),(1777,990910679573217413),(1778,77378373754332165681971345),(1779,1153061707239350462),(1780,10330613566177009647636),(1781,11806208971389683367967),(1782,8486484173537817460935),(1783,77380661294709194334920854),(1784,27808430045344025523986452),(1785,77380144799411771899830473),(1786,8117540287063193264261),(1787,77379554476576516424859807),(1788,846776247090618516),(1789,13577312605486161723409),(1790,1148536116774953113),(1791,4464440867097980248089),(1792,9445881514501254799550),(1793,9445881516150522241214),(1794,7969930299079226622085),(1795,1387155418836803613),(1796,8043649714781443809426),(1797,8043649699386536173714),(1798,9445872493556225548445),(1799,65289115531152180200521876),(1800,1148557007965921437),(1801,869298094323605652),(1802,9445881514501254660255),(1803,9335178530960543547549),(1804,1148557006153965730),(1805,1148557006959247517),(1806,240186664709748228623375212566),(1807,1711436585461522509),(1808,972895731106570390),(1809,1121518367436087446),(1810,1153060607593390268),(1811,9187347846801680384148),(1812,1139547609352380569),(1813,54710129053215347442876561),(1814,1148557009912316094),(1815,972894631594926228),(1816,9408879927867479834831),(1817,9408960992110882447510),(1818,1148548761762881691),(1819,106390084249006641368277023),(1820,12987079838376688607257),(1821,11806353092076256960529),(1822,77077323035185856701276317),(1823,1013428677710028948),(1824,999917878962176135),(1825,8191327264457945718919),(1826,8191327264457945768071),(1827,11806353092075787255839),(1828,1121518367436087431),(1829,11363757346092111798297),(1830,8191322758108935348359),(1831,77078208492412194178457757),(1832,77380661420845722727334094),(1833,10330568524683647590408),(1834,1387144422915022868),(1835,477901681466873220910678270105),(1836,38387859393790403114426393),(1837,1130525566757953671),(1838,68010268680581851062206621),(1839,7969930301278451712136),(1840,1531347583196438595),(1841,68010194790009567702106260),(1842,14228070484),(1843,11806208974138932191257),(1844,77380661308244735987212496),(1845,990910679572783251),(1846,77380144857966262831538351),(1847,9335178530961348853917),(1848,972894630990479507),(1849,1148524020670759033),(1850,9408852908469007302810),(1851,77078171598921846192595064),(1852,9298113844446847803421),(1853,65289669010057028514816133),(1854,1153058408301502617),(1855,68010268680583500598075549),(1856,999919528296767623),(1857,2695489),(1858,13577312605486631624745),(1859,62871706577752443885592712),(1860,72845344589573134576918664),(1861,1153060607526084765),(1862,11806353092076257116189),(1863,534855084371945943980223701127),(1864,12986944727638752878617),(1865,569519521424225367597751271558),(1866,999919528296767638),(1867,117111478493331),(1868,76473450412173454421926028),(1869,1139543211977179324),(1870,140204713058524),(1871,9335065929974743187652),(1872,959372835650035865),(1873,74960817064825511073480744),(1874,1157565308946088000),(1875,96718677692073663508422681),(1876,65289853509024612403519621),(1877,4503172830366779974592985813885070),(1878,711647912471830561),(1879,77077323003645814291841183),(1880,479138343962291102634094280808997119688736),(1881,981897982155882520),(1882,2150158270771006118226982751887364),(1883,1013429776953188487),(1884,999917878961823879),(1885,9445881522747390787746),(1886,61151141008452736484956076237912571952),(1887,1711436584387518493),(1888,12986944728737324982289),(1889,1878069770264682541),(1890,131957436235919),(1891,1265580220472336404),(1892,38386973855492673059938324),(1893,34155733486834876428845064),(1894,12987079838376688615455),(1895,544953148775776276),(1896,10330469437794794242065),(1897,950360688592978068),(1898,959350843269759108),(1899,9408852905719624155286),(1900,7464798320405253631385951361572881),(1901,1153058408234393753),(1902,15680061251816947761177),(1903,77379554481079565893968025),(1904,9482770506747238678720),(1905,968389374981496855),(1906,106390084321065883868069917),(1907,1531292599292960788),(1908,12986944727637813633041),(1909,999917328870719511),(1910,12987016787981436035104),(1911,1148557009979580604),(1912,76472860098354195905847430),(1913,1130524467044843668),(1914,62870599741582824055120008),(1915,77380144799411770892746909),(1916,237502900961340),(1917,4464548950739855573023),(1918,4612122914324513988633),(1919,77380661308244735987212448),(1920,65289115463598735545761925),(1921,1139534415213011092),(1922,5111721883152247919017174500581509),(1923,123314344747336099095494722),(1924,17047535737),(1925,8523368657784918974599),(1926,9445746392766927315089),(1927,16644882519),(1928,71939609662750368669941926),(1929,1148538315932745878),(1930,4503234731298638596562915014361230),(1931,89471283784231328468238340),(1932,1747425245675167748),(1933,65288783476248604302254213),(1934,65289927187903518518485139),(1935,72240106916522971331068040),(1936,16644751480),(1937,1144031963700273247),(1938,2080894),(1939,2080889),(1940,2031830),(1941,1139534415213011140),(1942,1148555359034024095),(1943,37782510914157413711216669),(1944,999917878961578119),(1945,1040455223679312073),(1946,68010268423848631332905102),(1947,36574175444404036694450207),(1948,1022438075987951764),(1949,10330469432297236119560),(1950,9408979012007554154658),(1951,977398225181523992),(1952,16710942774),(1953,9150292209824074612856),(1954,2039935),(1955,127),(1956,1657456611449118793),(1957,131956831289399),(1958,13577312605487772540976),(1959,262470492295739760873408970758),(1960,626465670073192432516761665696),(1961,68010268667072701447536797),(1962,954848886466486293),(1963,77380144655278989489971345),(1964,77078356012306740623409176),(1965,77379554481079565961142425),(1966,8744747577974843482260),(1967,4503229787095005882048728666259588),(1968,12986944727638283100177),(1969,65289410719601851297374341),(1970,864795044384989340),(1971,8744770122914773704864),(1972,130302598054029),(1973,990909029500002437),(1974,8523395679382683246727),(1975,7969822190145161552008),(1976,10330316306611035054088),(1977,93695551328666361425813529),(1978,77380661164108104280064160),(1979,309519165997544756919495245870),(1980,9445881515601102069975),(1981,12101951365465422241817),(1982,140204713058492),(1983,1139534415213011077),(1984,64986551926768805078007944),(1985,15089914069593136472110),(1986,4612122914324849532953),(1987,11806353092076257017881),(1988,1319612968828518444),(1989,1711436585126027349),(1990,8191327264457341788313),(1991,10920801280799883427865),(1992,4665489063924366819391797042790548),(1993,14647097636781151133702),(1994,1072075721021279122924192833544),(1995,29318738769638769777909768),(1996,65289853441461269392728214),(1997,131956831412336),(1998,69823768085953089964859545),(1999,314467902216666120478404116488),(2000,279803768724151286813908172808),(2001,117108525670534),(2002,1000352269719158943043914375200),(2003,240188780772708476630941827101),(2004,12101424440460393652249),(2005,68010268698602296885616785),(2006,2150098843603716459575852614696964),(2007,1639378441399312428),(2008,136902620020791),(2009,2555858464788871334371309776289822),(2010,4103508637620099014199292425659257700630413342),(2011,1477232909882040388),(2012,2576128492272046993798201755557932),(2013,1139540463197888669),(2014,990910679572783237),(2015,7859218300090709098629),(2016,12544200348022356475909),(2017,13577312588992682000429),(2018,8781690634858912858247),(2019,1585388571379499040),(2020,1035942826683719814),(2021,12986944727638283509791),(2022,10920981420936351916049),(2023,10330316308810393894920),(2024,16711745608),(2025,8117436656437839708212),(2026,477898356109135971996419629198),(2027,77078355922229800945819801),(2028,1657456611448856617),(2029,279807697917532493240246599712),(2030,11363487112520941248532),(2031,10920963408737201324040),(2032,9445872508952139923632),(2033,59847953106111429574983815),(2034,14610330271413866733609),(2035,119688268305299409180672066),(2036,1387177408666705956),(2037,14610298723676822274079),(2038,7121289988698641997972),(2039,11363433064927097757716),(2040,68010194893611054184792209),(2041,13577312604387119996969),(2042,14905446628856175190060),(2043,725165861937528862),(2044,119860593524790),(2045,1265562078530674713),(2046,1035947774888738918),(2047,9408708777335999340706),(2048,9335065917328211648672),(2049,77078356030321141080203417),(2050,1335350),(2051,631424382291869182459486142654),(2052,4464296731016297611281),(2053,5172635970095348047114424175747272),(2054,1148522919883980959),(2055,76473450380641657678979229),(2056,684593876228808725),(2057,59243416400319521383055493),(2058,14905446628856040955950),(2059,1153061707238465599),(2060,77380661294707545067479190),(2061,725163654659670032),(2062,9408979012004332454045),(2063,52896740328292604724740232),(2064,53199193144132843315757192),(2065,36890438091371539232572340068531896455),(2066,626464157218677831915835392145),(2067,1013398437381013534),(2068,5608377720134768689176),(2069,9445881521098123239623),(2070,1387177408666705940),(2071,9371648620262064889941),(2072,13577312601638340788271),(2073,55616823422433217687486599),(2074,69823399119555766512722052),(2076,76473450434699699634307231),(2077,8264843959344669401113),(2078,9150287705672744869909),(2079,8264843990133075779605),(2080,5829873772402676318229),(2081,9150296695278269636637),(2082,138553901154391),(2083,56825896815999337094086789),(2084,9150598491985956544632),(2085,9150598490336890331256),(2086,77379997225459182223335584),(2087,9408956492908697215096),(2088,614081130122143145027645145104),(2089,9445872497402972487837),(2090,2031703),(2092,55617266207344130883035289),(2093,1148541614467752086),(2094,1878069769794723865),(2095,1884247),(2096,9482747976646218530880),(2097,1013431426018943123),(2098,34154847921516098097430545),(2100,9408965499558397722799),(2101,77380587521269540660175005),(2102,1148557008704381135),(2103,9408956494009484279928),(2104,8265145769249046364316),(2105,16643981399),(2107,74961702832839809687953528),(2108,2039895),(2109,126456723136576),(2110,126458870620256),(2111,2535563671855448907461402672087084),(2112,2150098845719631791801134525636612),(2113,16644038776),(2114,77380144799408472895103136),(2115,3579060207449779937300),(2116,1878047778220187677),(2117,87),(2118,11806425167262682431505),(2119,837766848812695697),(2120,4169401061503622692881),(2121,9335169517714511872120),(2122,702645111263600673),(2124,12101501001654058950673),(2125,9408979025751449280674),(2126,1153061709319626942),(2127,846777897163325574),(2128,15680241429890661425200),(2129,10330613552982870097937),(2130,62569327476838052316414088),(2131,77380661434356521609183406),(2132,126454038454296),(2133,1153060609606656157),(2134,1121466133787828278),(2135,1000352270494106844473351020576),(2136,240188780329932567419241570324),(2137,77380439947315850935247001),(2138,7084410015749225414812),(2139,13577871053489693007913),(2140,5192866378963167584043198968291488),(2141,1000352269977598010409617891360),(2142,1139523419156750481),(2143,279803768797938281253037219872),(2144,9150296695278269898785),(2146,10920801280799883444231),(2147,38385793119740276307787796),(2148,74959046177398833338679416),(2149,13577312605485356417069),(2150,42373645600374282755757428710665502862),(2151,10330469431197724491796),(2152,67103463518288104782012566),(2153,4169401060404111065105),(2154,1148555357825917087),(2155,65287897906426778783719557),(2156,126454038192152),(2157,77379554463065167451660447),(2158,8486204891529061244949),(2159,72846562295392469364818062),(2160,17047683192),(2161,8486204919017993052181),(2162,136354877866039),(2163,15089945617330784911409),(2164,1153060608063275196),(2165,8486186877130551762965),(2166,68010194893606652984156305),(2167,12987503185538090344480),(2169,29319845655362830996938769),(2170,279803768797938268057018507284),(2171,544953148775759880),(2172,4464440851152645595156),(2173,9408965504507206820030),(2174,66498779238544706290983045),(2175,8301967182756440096913),(2176,1139534415615606868),(2177,1139534964834541732),(2178,14647012049144898576388),(2179,15975119076206586167301),(2180,38385793119739175386734612),(2181,1000352270494138392211066683424),(2182,1139534415614607388),(2183,74961259836229473207877752),(2184,68010121088617062100770900),(2185,10367579129515149434912),(2187,119861063303365),(2188,8117549295912521154708),(2189,75566055071188231870718099),(2190,36574175444402937182822425),(2191,17614238568165740544017971682778382365),(2192,8265100695865148883040),(2193,62870046294216368882516103),(2194,15033426016),(2196,1139531116745236676),(2197,9445881522746383933602),(2198,77380144857966263838302384),(2199,84628386433217748785111057),(2200,9150485859658302169097),(2201,959366236432547864),(2202,9445872497404247711913),(2203,10330505459994743455761),(2204,77380661366789332052598982),(2206,6641530511650326749316),(2207,65894242622850078675615876),(2208,1261089810957910024),(2209,67102725648525156399890567),(2210,9335137974922786513058),(2211,77380661308242536427020448),(2212,1135030266232430748),(2213,8486204919017993150497),(2214,12986944719391476154397),(2215,139653412798519),(2216,990909030104375449),(2217,4464621008333759127584),(2218,1000352269977598010409483690016),(2219,11806208965891655467037),(2220,11806425149670160539665),(2221,10201538584),(2223,1000352269977598010409147957277),(2224,77078356012306741026078748),(2225,15089733919008555704326),(2226,126454038781976),(2227,8117540287063797244057),(2228,21103644591356310488466182758950354988),(2229,9298167940976408625307),(2230,9408852905719624179910),(2231,9408979012007553679517),(2232,1072075721021279122924192866312),(2233,1013431976379195590),(2234,9408979025201223631001),(2235,1261090910469521416),(2236,72846082666534654589804701),(2237,8117549295912521187534),(2238,10330559516384881221654),(2239,77078356133924276428005582),(2240,126458199482454),(2241,9408807866973765755030),(2242,1711436583985127484),(2244,14942245541958624911366),(2245,1013428127954141332),(2246,8302025743299115630788),(2247,84628386424209449347653654),(2248,12987070831177568526416),(2250,56825896815999337094086801),(2252,1013430327178879111),(2253,9408974489714014150812),(2254,84628386289094863456772113),(2255,9371905340287721914396),(2256,981897982155833478),(2257,1013429776953229513),(2258,1062973770632175749),(2259,65289853518024663893450900),(2260,11806208974137992667153),(2261,9371959419221404950654),(2263,12987070831176427577376),(2264,240188780329932554224498057238),(2265,17047535742),(2267,29319845686868234830249992),(2269,7637744768020833730696),(2270,62569032400989367489888392),(2271,986407080079646870),(2272,279807697917532493240246542368),(2273,9408979012007419895970),(2274,96718677764131257546350633),(2275,17046683751),(2276,1076479072627450006),(2277,10330505465492771381255),(2278,7647018130941633255795550213898265),(2279,995412629462950021),(2280,477901681466873220910678278303),(2281,6936696433976968110220),(2282,995397782834733202),(2283,1013430327178879126),(2284,75264524615086170844102863),(2285,8080646798916378140820),(2286,990910679572979859),(2287,626464763231352861892646871202),(2288,968391031363133587),(2289,76472859940697968619978892),(2293,633893310382795284248010154135),(2295,77380144655275689210273949),(2296,381133865048022566926482073413704879431705),(2297,631418941461512557183219908808),(2298,14647043593583743614985),(2299,544988887400448032),(2300,999917329072046233),(2301,67101286662872519467475079),(2302,900812294652584073),(2303,9445881521099935301838),(2304,1121518367436087494),(2305,1711436584052072477),(2306,1148557007093506210),(2308,4381532852079793514974106658013192),(2309,17614238573113873849913672600012554271),(2310,75263823593770421912248452),(2311,544988887534764064),(2312,990910129816895621),(2313,544759509646406076895413239941),(2314,9187478468785342161058),(2315,12986944720490987782175),(2316,9408979020803647176866),(2317,927846537203146886),(2318,66498779337617298539855896),(2319,11806488200064608370720),(2320,8301958157964865118341),(2321,279794096136858633875023380488),(2322,96718234826097956214792221),(2323,5829873724570430832665),(2324,99516339626118),(2325,9298276022415904407605),(2326,279807697917532493240246599711),(2327,66196658576715274691739783),(2328,15385147559110341468186),(2329,9150598491986426708088),(2331,8265109703064537825376),(2332,7121289988698641997957),(2333,9335137976572322480292),(2334,66497856833787026402918545),(2335,139654688473160),(2336,9408852906269715611783),(2337,126457259556919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598598,get4 s2598598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10240bb807b10a5 0x40de30f8e948813 0x6ec78e893710a5 0x415e6df88528377) (w 0x6ee1ad85850375 0x3402833cce71795 0x297c7735075a06e 0x1c148c050978f7a)) (q (w 0x37ce3068df2a187 0x48e2878c1b911c1 0x170c47a511584d2 0xac25351278b76) (w 0x308c21e8818a277 0x457602c81f0887b 0x151a8c0cf851191 0x40548574b0d961a))) (q (q (w 0x3e144e2501585e6 0x4342857c8dd140e 0x160406350d18c46 0x6444f351878ee6) (w 0x465e3078de6a327 0x214a5c7cb8f1f0d 0x2d225cfd0fd173e 0x24947e64b498f8a)) (q (w 0x39ac4294925860a 0x11ec89c51ad9bea 0x148432c51398da2 0x42647ca882ea36b) (w 0x1fc284cc06f043a 0x185c83551b9873e 0xef469590f0a0d7 0x179c69943bd8716)))) (q (q (q (w 0x11ec31385749a57 0x46c46b98b6aa3cb 0x2dae03892090252 0x29a45764d738a06) (w 0x4d470e4aed8c12 0x479e8ea81bc9c3b 0x47a62ef85cf0011 0xfba884c2012211)) (q (w 0x342c3e451ed8c12 0x45ae8b581bca40f 0x48d6196810d069d 0x5dc57980730889) (w 0x49163069116a473 0x251a6a9c35d1aa5 0x15ec2aa4dc19b82 0x47c6a952478a6a))) (q (q (w 0x34447c34d53928e 0x248e7880c9f0f 0x49263148dac901b 0x230a925c14b10a5) (w 0x1b44700524d87c2 0x36f66de88529c03 0x251a927d24b1acd 0x5146b35067a0ce)) (q (w 0x1240f4524fa49e 0x132c78e8e0910a6 0x382611581491836 0x415a65fc149197d) (w 0x4441dd8f1d184a 0x2f5a928c23708de 0x476a5ebcbdf1ffe 0x11cc62a4fff8a6e))))) (q (q (q (q (w 0x44478d905688e7 0x31562c383631e3a 0x3aea576c20915d9 0x31544a350578eba) (w 0xffc0f74c55846a 0xecc8ca51db8172 0x4240c391db1386 0x6f405189c28213)) (q (w 0xe845fc5195a3b6 0x44fe004913e97f3 0x34c06782c10161 0xb0600791a08163) (w 0xd3a8d0c5f72401 0x1d4c51586f70cca 0x418c2e782c08ccb 0x4c16045cf8bbe))) (q (q (w 0x418e11e91b48583 0x3cea422c5bb1089 0x189457b4f3b8266 0x14cc45c51b58da2) (w 0x21164ac88448a67 0x26aa45cc00f227d 0x18622c7c58f0af6 0x24a45218ebb0d6a)) (q (w 0x17a416049ab8ee6 0xe3456f513f8baa 0x17442f182c0a4a7 0x366c89c8a4b24ab) (w 0x1f7c8808658a273 0x57a880c2470dba 0x8cc60747a98f52 0x57c07591f4a4af)))) (q (q (q (w 0x3ec1018c92a4b3 0x425c4fd525b8b76 0x28543e8509781f6 0x47d40af4a15a146) (w 0x9368e5824ca4bb 0xb028e5c5210ca9 0x418c329869b0c1e 0x40ae8158e508d37)) (q (w 0x1d9c3ab900b0eb1 0x4722805c6150b02 0x45fc664895323d6 0x13945ff50638c2a) (w 0x2ed472887530942 0x47ae384897097ff 0x19d47cd525f92ca 0x4592931ca0924c3))) (q (q (w 0x19d483d52658cea 0x14f40a6856ea0f7 0xe9c3fa883aa4cf 0x20ee33a8c368feb) (w 0x2bd261bc3e315bd 0x1c4449e4af587b2 0x251a4a0c6751282 0xd744a343bb8776)) (q (w 0x19d485c920086bb 0x183c5da52698b02 0x7d4585526b8cea 0x445c923526d8716) (w 0x13ac57b526fa4aa 0x2f2a57bc625143e 0x524707527188c6 0x15f408991189c1f)))))) (q (q (q (q (q (w 0x2b32939c5e52233 0xc8c74352758226 0x15e45424e878476 0x5345bf4a858bca) (w 0x2dfe11283fb0c52 0x155a93bc11d2421 0x31d293cc1130bca 0x1c1c4a14c758226)) (q (w 0x1bd42ac49419282 0x24f64a0893ca4f7 0x250603480f702b9 0x10d265fc471197d) (w 0x3a3a21cc439228a 0x35d404a4e8f88e2 0x473c908514581a6 0xb562d082d4a4fb))) (q (q (w 0x324a2d0cb3d128d 0x171c6494b3d8b76 0x47e08f8946a4ff 0x476273ec7671cf9) (w 0x39b43aa52818c26 0x47d45cd4e6d8d9e 0x1fce1cd87f29737 0x47d62f2845d0ab9)) (q (w 0x4444a352838226 0x7cc0d481f08223 0x14043508b1e8353 0x435e11490d6a50b) (w 0x47ce254861f23e5 0x251a5b0c50316c1 0xafc0f4432d865a 0x1d1c20842bf835e)))) (q (q (q (w 0x221c43b888b1036 0x389671282c08e8f 0xac21adc35b128d 0x76a158c20d01e6) (w 0x19543b989c70ec2 0x8c430b8b110fbe 0x44420edc19b221a 0x76c59342318a42)) (q (w 0x12e427f849083b7 0x375c3b789528973 0x4b400b879a89ff 0x56c0b081a7026e) (w 0x206c3e287cb22aa 0x7441524017841a 0x103486782f906f6 0x206c5ad8017179a))) (q (q (w 0x8343e581a50f8a 0xf144a340178742 0x9a6134894683a3 0x251a130c261128d) (w 0xd244a3436386c6 0xd361a689468693 0x251a1e2ca19128d 0xeb44a3434b8696)) (q (w 0xee61dc8946875b 0x251a08cc119128d 0xd444a3434f869e 0x46e08d894686a3) (w 0x251a082c105128d 0x4544a3410d821a 0xd161a28946822b 0x251a090c121128d))))) (q (q (q (q (w 0xd7c4a3435986b2 0x996132894686bf 0x251a19fc33f128d 0xd0c4a343418682) (w 0xcae19589468687 0x251a133c267128d 0x9bc4a3426b84d6 0xdc6198837084df)) (q (w 0xdba1b6c33106d9 0xcc4138436f8662 0xd1e1a3894684e3 0x251a1e4c3c9128d) (w 0x2a744a3446f88de 0xece1d989468fbf 0x251a197c331065d 0x30b44a34a19984a))) (q (q (w 0xe161c28946953b 0x251a593cb69128d 0x30ac4a34afd95fa 0x300e601894696d3) (w 0x251a5e1cbc3128d 0x30d44a34c25985e 0x30b664e89469857 0x251a617cc65128d)) (q (w 0x22944a34aa7954e 0x30d667d8946914b 0x251a52aca55128d 0x337c4a34c6599ae) (w 0x2fc65f88946993b 0x251a55fcabf128d 0x2a644a346ed8dda 0x335e70989469533)))) (q (q (q (w 0x251a66fce27128d 0x398c4a34cfb9bf2 0x339e67389469bf3 0x251a54aca95128d) (w 0x34144a340e581ca 0x384e76d89469a0b 0x251a51fca3f128d 0x30844a34a97952e)) (q (w 0x389e71589469843 0x251a652cca5128d 0x5a44a34e2b9d16 0x398e78e894682d3) (w 0x251a745cf1b128d 0x35544a346678cce 0x3b6e7b189469aab 0x251a78dc3311ec9))) (q (q (w 0xcc44634a8f951e 0x270e4e18946918f 0x251a15cc2b9128d 0x40044a34f1d9eea) (w 0x223644689469ec7 0x251a7b2d003128d 0x30744a34f75a0b2 0x371e6e38946983b)) (q (w 0x251a63dcc7b128d 0xcc41e848cd919a 0x400689a894687a3 0x42d264bcc97128d) (w 0x36544a350038662 0x3a8675089469b2b 0x251a82cc3312279 0x47744a34fed9fda))))))) (q (q (q (q (q (q (w 0xf3e19883cea16b 0xb12867d1a7128d 0x1b244a342c58662 0x357e6af89468d93) (w 0x254239ac735128d 0x46944a349518662 0xce1988032a223 0x48ba1e3c3c7128d)) (q (w 0x44cc4a351358662 0x44f69148946a267 0x251a091c3310245 0x1d244a3509fa13e) (w 0x46968f189468e93 0x251a0dcc1b9128d 0xf544a34d479a8e 0x3b4e769894687ab))) (q (q (w 0x251a3cfc79f128d 0x43c44a341bb8376 0xcc61988ba4a1e3 0x251a5d2cde5128d) (w 0x48d44a34b5996b2 0x445688a89469bcb 0x251a623cc47128d 0x38244a343bd877a)) (q (w 0x469e92889469c13 0x251a5ebcbd7128d 0x46544a341098212 0x19963328946a32b) (w 0x251a64dcc9b128d 0x39f44a34b139626 0x39f600e854a928f 0x47764e38675137d)))) (q (q (q (w 0x486a8f1c58323e5 0xcb41a741e783ce 0x291c1c180d1058e 0x43fc05d8f350832) (w 0x10c46868a82858f 0xa5c60b848e8707 0x34360879012982f 0x43e279ac2570679)) (q (w 0x1794160501383ee 0x19a2914c5d32437 0x1c444b04f399e72 0x34da917c675139e) (w 0x276c70c89ab213a 0x1e063c089290e1a 0x44ac52c83d115f9 0xdf4798849b0cc2))) (q (q (w 0x13ac28690630c2a 0x1d842bf901d22fe 0x28bc66482eb1b36 0x1dc754899e86fb) (w 0x24a613d896c8cc3 0x1a1c4d5c92d1e41 0x1c9c19586fe9a6f 0x2b465688c229d53)) (q (w 0x270a286c50d2345 0x24025f3c3b317ce 0x169c0ca501d847e 0x14347998bb4a0c7) (w 0x377630a86571bba 0x412460a90770cb1 0x45ea639cc730afe 0xbba83bc5770a6a))))) (q (q (q (q (w 0xab41e9919b084a 0x13d4284905087a7 0x36c7208878884b 0x185429a8f7f18c6) (w 0x26d243cc57720b6 0xe448dc4c6399d2 0x11dc73d90348723 0x39ee3148f8c99d3)) (q (w 0x19fc78882890eb5 0x15b437a85730da2 0x476c1d9428988ee 0x3e241254f8da32a) (w 0x24b44da46a38d46 0x12c6e54f8993ae 0x267c23c90358936 0x282c563810d147e))) (q (q (w 0x26d42bc8a790982 0x28322a9c55313ae 0x154c64790518e1a 0x24047c4855393ae) (w 0x169426088929f13 0x170c5138ebea32b 0x443e6fa910e944f 0x466e29a85791941)) (q (w 0x26e25d4c1171751 0x42c25151a39ba2 0x478451e51b99bea 0x37442eb85cb0026) (w 0x126c798913a947b 0x184c29a8457159e 0x366c160850d1a12 0x37442eb85cb0afe)))) (q (q (q (w 0x17746844a3d947a 0x89c77b513b8b9a 0x1d4c20f875a9def 0x3da488880aea3c3) (w 0x30ac11b82410772 0x21c22d8fed007a 0x2be1ad826f1db6 0x1d4a22dc2411809)) (q (w 0x26fa615c7250c3e 0xd3a76dc6750e22 0x48ec26386f70072 0x1de45468c290d06) (w 0x475c88b4f699ab6 0x14d42bb8f2b1c42 0x49463838956a46b 0x160c33a86170661))) (q (q (w 0x223e30a888e8663 0x3b32943c70112e1 0x1c244f84ecd83fa 0x22ec63e8caea513) (w 0x479c0e34caf8552 0x4a2e15483bf23cf 0x295a7efc2571fbd 0x295e30a8dd70982)) (q (w 0x4a3608781030945 0x1a92405c80b10d1 0x90421846a5897a 0xc3c2194869861a) (w 0xf04605430f8eda 0x275a1e0c7790872 0x43541db4439a45e 0x1c7c39d873d227e)))))) (q (q (q (q (q (w 0xc1c10e8fda9817 0x4a3e0fe8a269fb7 0x2fa27d3c5f71f4d 0x289456580cb033e) (w 0x218442b87b314be 0x166c3208b5f00de 0x3a125f4c3050a12 0x455c8b452918d82)) (q (w 0x45a610a8e8d05e6 0xd2a949c8fd0871 0x1a943975295865a 0xa8e4408a250546) (w 0x9b433482cd0079 0x1a963438f28807b 0x854568472f8a6a 0x17c626085f0a52f))) (q (q (w 0x180c536ca6d1761 0xe9c0a1891703fa 0xe9c94b52998b86 0x2ca65948bb8a52f) (w 0x40c25dcc6771e1d 0xe9c3d04f0f85ee 0x447e2da911ea063 0x1ba294dc71112d9)) (q (w 0x355e36086011aae 0x22ec4808213060a 0x250c4f28a0513e2 0x320c160529d8872) (w 0x115c3ee85d71d6e 0x3a5c429807b22a2 0x3ade2c8872f08b2 0xc2641c5111905)))) (q (q (q (w 0x17c294fc49b00aa 0x15cc24d92550b4a 0x16440a584791d1e 0x19dc8618e8f80f6) (w 0x116474b88531d6e 0x1cbc63a91510b22 0x3c8c94750c388ae 0x27944808a0b122e)) (q (w 0x29ba5dac687176a 0x245c81881fd0c06 0x29be4f289011416 0x3c8e4ab871112f9) (w 0x7ac5da871914dd 0x5b621c80e702da 0x113c6da878d1769 0x16942d3816d0d0e))) (q (q (w 0x15492a852f0582 0x2b3c54e84e100b2 0x3adc74786770b5e 0x164422c8e9710a6) (w 0x13d4861845718ea 0x5b639791510982 0x260c12091fb14dd 0x282c2d392972532)) (q (w 0x495429782c1232a 0x279426084f50b5e 0x14be4a18901140a 0xa2e14582ad2199) (w 0xe2c1cc8cc31305 0x1f2c43b8f0f012e 0x3564430885b0d3e 0xc144fc86030c7a))))) (q (q (q (q (w 0xa2c02e40978426 0x283404b89170286 0x452427388bb253a 0x12a426a851109c6) (w 0x27c448089430a5e 0x5b434389e5140a 0x39c54e895909ea 0x1ec33b85af159e)) (q (w 0x3adc74790c30872 0x164422c8e9710a6 0x115c3978c7522a2 0x14247b040978d16) (w 0x4a7c81888bb10ae 0x1ec2d780e70456 0x22ec120929e8287 0x260c0a18a6f0a12))) (q (q (w 0x250c92a8a0b252e 0x11d44f28a051202 0x1a2c04b849b0d0e 0x3adc74790c30872) (w 0x2a7474b885300f6 0x39c22c8c7508ae 0x45442d78591159e 0x235a04bc6830e5e)) (q (w 0x1c0c4ee41438e06 0xa2e381896482db 0x116646b87111191 0x14be29c85371171) (w 0x258229bc71113b9 0x1db46b545918e0a 0x1cbe33989f08e33 0x187416090bd0f0d)))) (q (q (q (w 0x176c2868f0d21da 0x22ec48b85890fba 0x85c10089e51202 0x1a0c4c1821b041a) (w 0x18760fa809711be 0x1e1e50686772511 0x7d42ed88b99436 0x27943ee850d0b12)) (q (w 0x39dc3c347dd8c3a 0x245c30e89e50b12 0x237c3ee890103ee 0x42c73847dd812e) (w 0x2a7603b8c8294df 0x3aac27486610935 0x13a628880bb188a 0x15548d68d990a5d))) (q (q (w 0x366c53784e92452 0x22ec30e81f508ae 0x240410189170432 0x25c46f87dd041e) (w 0x13a42bc89fe89d3 0x42c4d544e992da 0x14be041807710a6 0x3a4230ec49914dd)) (q (w 0x24b44eb81351a1e 0x16bc274809711be 0x3a8a3eec5db13ca 0x1f74073811d142a) (w 0x16bc2ed89e50c3a 0x25c46f8683140a 0x421a30ec8bb00be 0x162445c47dd8a12)))))))) (q (q (q (q (q (q (q (w 0x281407387dd13ca 0x37444eb88bb0d06 0x25c46f852f0c3a 0x26ae24c855c9173) (w 0x14bc22b861d1172 0x1f744eb461d922e 0x187624b861c8fbb 0x6a417583fb0db5)) (q (w 0x14246a641a989e6 0x6a42fb861b13ca 0x237c3418a050cee 0x30407384e9012e) (w 0x42c08e899f08ea 0x4744cf804b092e 0x14bc45d805f0216 0x180444d41a98c3a))) (q (q (w 0xf5c1fd8509141a 0x13cc0f889e50d7e 0x25b244dca051ea6 0x18fc43087c5225e) (w 0x17dc30d89e50a12 0x11d40258ea31136 0x281400580030182 0x1f14729896c88eb)) (q (w 0x226e284863f10c2 0x28142fb861b13ca 0x13a404b88df0d06 0x24b44eb88bb00be) (w 0x2834300889a8c37 0x17c2748683140a 0x237c49689d71176 0x1a2c0484601812e)))) (q (q (q (w 0x2cc5d64091812e 0x237c3e287b30192 0x16bc34f8f389137 0x218443e87d10dd6) (w 0xb44a183051136 0x18041fd80910112 0x186c7a989e50a12 0x1a0c502845708ea)) (q (w 0x17c274809711be 0x275c30e852f1176 0x22624b81a9125a 0x22491484571355) (w 0x1bac62c90a28123 0x22ca0d4c3050a12 0x1a7c0d489e51436 0x125c24c89f10066))) (q (q (w 0x39c46f84570cee 0x22ec502899f00fa 0x333408e8ea30a5e 0x47c34180892452) (w 0x44d2019c0970122 0x115c01982c10932 0x4744cf811f012e 0x2249148ccd0122)) (q (w 0x1f8c49482968067 0x27c44f290a30f82 0xcc37c865b1756 0x39c08e8ea3060a) (w 0x2249148ccd0122 0x1a0c502852f1176 0xce02f809711be 0x250c3308b291175))))) (q (q (q (q (w 0xe6c24b868b092a 0x176c2f389e51416 0x1f653789830b5e 0x126403e8dd11e51) (w 0xf5c6248a0c80fb 0x14248698d571b72 0x27c433083031176 0x19dc24b84951286)) (q (w 0x179c4f2878d0d16 0x157493d85af0bb6 0x24b44eb849914de 0x115c4c1807d023e) (w 0x1f62748683140a 0x275c09a86031a95 0x13a404b88df125a 0x2814284891700be))) (q (q (w 0x279411d88bb0d06 0x1f40198225047e 0x6dc6e887dc8113 0x245c45d808901ce) (w 0x8fc112823b13ca 0x1a0c502807d0066 0x1baa019c09711be 0x2b1c505407d90ce)) (q (w 0x15cc23883f10113 0x275c2bc84830aa6 0x115c6af80db12da 0xcc480809711be) (w 0x275c49685791ba2 0x3e244b64091a0aa 0xac04888531e62 0x275c4968dd10af2)))) (q (q (q (w 0x25c46f848320aa 0x33d40ac40918066 0xc144b6813b04f6 0x19dc03b89f11176) (w 0x39c0158ea310a6 0x13a404b88df140a 0x28f44eb868300be 0x4d669b809113ca)) (q (w 0x6de837876f0cad 0x3cc02f84e90cbd 0x282c1d3809711be 0xcc48085391d3e) (w 0x162422b81351abe 0x15b2019c09113ca 0x14d42bc811f1f12 0x41cc4eb892d1ba2))) (q (q (w 0x25b446f848300b2 0x4344294059812e 0x27c2048c92d147e 0x2444ff41358cee) (w 0x29ea02cc96d00b2 0x15e4048811f1f12 0x41cc4eb892d1ba2 0x25c46f848300b2)) (q (w 0x28f4794405992da 0x16602c847593ca 0x16404b808911bd 0x2e9c09c408988ea) (w 0x125607b80eb0f2a 0x12545d887c3025d 0x13542fc85ff093e 0x2c244ce89f9250a)))))) (q (q (q (q (q (w 0x466c4eb868b1286 0x237c04489012452 0x1a0c50284e9012e 0x16bc02c8a0b08ea) (w 0x4bc09c91628113 0x2ec7558424825f 0x245c2fb88bb1972 0x3a4431d87d10c82)) (q (w 0x2ec5a188ba884b 0x413c0f681ef0252 0x10fa24ac22507f6 0x125448b85610e1e) (w 0x127c2fc88370302 0x267409c812f104a 0x4be42484d513f2 0x120c097868b1285))) (q (q (w 0x215443087c500b2 0x11d48cd89d7084a 0x25c46f84e90066 0x30c46cd8683140a) (w 0x275c2128857144a 0x240491485e52336 0x2241cd83a71306 0x13a404b88df1b36)) (q (w 0x11d43418a050066 0x1e1c2d780591416 0x37445dc89d68113 0x31640ac40898112) (w 0x1ac18281290dd2 0x250c45d85730d82 0x13d428884e313e2 0x283424d86770d16)))) (q (q (q (w 0x39c1f8919b08e2 0x115c4968dd10af2 0x25c46f8683140a 0x3c84044803309d2) (w 0x1ae2c48faa8067 0x4be05d802b0061 0x1e7209cc76b1c05 0x9a41a740418082)) (q (w 0x9ac1a7415983a2 0x104c15a8d7c84d3 0x17946b442b58736 0x1096312911687e3) (w 0x179c1e1823b21f9 0x11c60948d18887f 0x193a23acaf724dd 0x171c90144958a1a))) (q (q (w 0xf9e1f386c6892f 0x126604e811b038d 0x5d2271c5032321 0x3272274c0730296) (w 0xb8c338452f84de 0x2fbc8cc84808a73 0x14646f645538b02 0x146637a856d0c9e)) (q (w 0x154e33a84a90aa5 0x58200bc0171df1 0x9bc1a7456198b2 0x17e652f8b228b13) (w 0x17bc01a84c722d5 0x18067c985488bff 0xb5626b839b05a9 0x1abc5568e6d076d))))) (q (q (q (q (w 0x39c1a7451b8a36 0x1d840d584948c07 0x2b020d5c57f0c2a 0x106417482c10a2a) (w 0x269c64b87210d6a 0x1dec7a88a950e86 0xba66ad82471b36 0x1adc1358c770e79)) (q (w 0x10dc6ad8d9b148e 0x2aaa24acd5b18ce 0x1b44160461b8bba 0x6ac664837d0bba) (w 0x1c1c3438a0c86fb 0x15fc063868306fa 0x187635281530ef6 0x14943668abd1d65))) (q (q (w 0x15fc30a80c706fa 0x298a1bec77b006e 0xda42ca465f91fa 0x23f432f82450b2e) (w 0xdf6241862f06fa 0xdf447180371689 0x422c949437d8c3a 0xdf6386837c8b2b)) (q (w 0x24f2002c0050cc5 0x19d486c436586ca 0x7660ec85488b2f 0x24bc895870d13e9) (w 0x414230ec77b0cea 0x1c4430e89352256 0x2c6a30ec7070ef6 0x3ff2197cabb065e)))) (q (q (q (w 0x4a4a32fc8930cea 0x183444946618e26 0x18541fa8a9e8cc7 0x231c46846a58ef6) (w 0x243c6c646c79eaa 0x1a9482885dd0ef6 0x366c3bd85dd076a 0x1c8484d9050876b)) (q (w 0xed4160860d0aa6 0xed66cd861d06fa 0xb72347c68f20a1 0xb1400180050902) (w 0x1ad432c84bf18f2 0xd9c16085dd1266 0x1a3c33a8581230e 0xed430e837d0ef6))) (q (q (w 0x461c92b82c0858b 0x414216ec77b0b02 0x187416e83679932 0x41343a142c5858a) (w 0x1c1c16242dd8bba 0x23f43c089d6858b 0xb1616283b5a116 0xb142cac0370b29)) (q (w 0x24340fb910c858b 0xba230ecc9914fe 0x3d74391819923fa 0x2a543a18df91c56) (w 0x27b488688f51162 0x356c3bd890d03ee 0x574073815f03ea 0x23444d4893d00e2))))))) (q (q (q (q (q (q (w 0x271449288b085d3 0x1a7c12a84f50a2a 0x1d0c64e86552072 0x3846ad82dd1062) (w 0x196c36d468f8ef6 0x2b9418681ef1782 0x451427984190646 0xb1c0a785690aca)) (q (w 0x22c488082310176 0x1a3c2f0910d226e 0x185c07082dd1062 0x39c553861d05d2) (w 0x1c40af815d03ea 0x26a4493877b127a 0x356c36489c711a2 0x7d412387a885d3))) (q (q (w 0x336446882e91ec6 0x2e6436489c70b2a 0x1192174c37d058a 0x249c7b4849504de) (w 0x8cc6ad861705ba 0x23441748133121a 0xdf41628b990b2a 0x2fd4458430d8ef6)) (q (w 0xfcc0cb4419938a 0x43fc1638bbd03d6 0x10640ed82310176 0x1f9c4168877061a) (w 0x1c5c4458889110e 0x3d8c16e893d1062 0x8cc39a861701c2 0xba40948133121a)))) (q (q (q (w 0x249c5cc86c9138e 0xdf43bd88d11352 0x3862ca82c51ab6 0x11020cbc6b50581) (w 0x15dc0ee90b51b8a 0x366c3308f2b1efe 0x3842ec8a950dea 0x3861628d5b0ef6)) (q (w 0x1bd43098bed0a31 0x356c3bd8e2483b7 0xdf454a81db058a 0x76e3bd80c7058a) (w 0x1b2430987072125 0x3d7a0eec1db058a 0x2400984af02a2 0x93c1a74013801e))) (q (q (w 0x8c6253812504a6 0x30a439b89bb0ad9 0x14f46ad834b0856 0x36c2b7424f865a) (w 0x144c162853d049e 0x17740ee80131822 0xdf42ca80c703b6 0x396c61440db8ef6)) (q (w 0xb146ad80db0462 0x4c2f080e10a82 0x31c0ed85dd03ba 0x36e1be85950ef6) (w 0x8c61ac826506a1 0x148e48c671fc1 0x4c28980db000e 0x31c2ca837d03ba))))) (q (q (q (q (w 0x160ed85dd0ef6 0x3264608870d1405 0x1dec06380050466 0x27c2002c1db0bba) (w 0x34f4139827b1e22 0x281445d820b060a 0x4a438388df1202 0x138449e857315f2)) (q (w 0x8cc86d8f6309ca 0xdf42ca82c50d92 0xb0436e86130bc2 0x76c2ee80c7000a) (w 0x40f46f840058ef6 0x4e46f8901122e 0x1b2407085950e0e 0x76c2f085af058a))) (q (q (w 0x19348004005800a 0x14162877b1ec6 0x5745c28bd481b7 0x15d40da812904f6) (w 0x195427284e10ce2 0xb045028613060a 0x43a435a86f5167e 0x1f7c7159053194a)) (q (w 0x356c3bd85e11f76 0x165446f8071126a 0xdf416286c9136a 0x60a0edc0db127a) (w 0x19545e984e509c2 0x325c3098305167e 0x1adc35a82c1140a 0x1d0c8748e9b0e42)))) (q (q (q (w 0x24f46ad877b152a 0xdf44da893501b6 0x237c0ed89010416 0x60e16286c90b2a) (w 0x19a41378ca90025 0x1bcc37a87370aea 0x1afc27940138b5e 0xc1406486e70166)) (q (w 0x1cf4502869f0a0e 0x26d403880131852 0x22ec46f89010416 0x281412a923a8027) (w 0x123c4f885071a46 0x111c009846708f6 0x190c32490930a8e 0x20ac43b81830b5e))) (q (q (w 0x1f0452f87af0fc6 0x240410581610f7a 0x146ad877b03b6 0x24f44da88df00e2) (w 0x38406d86c91176 0x4e1be82c50b2a 0x1344166852f0159 0x40f48d285e11f76)) (q (w 0x1b243bd801301ce 0x4e162859501c2 0x4c3268a5520a1 0x1616286c9000a) (w 0x12846c380bd055d 0x9ac54887488027 0x1bcc3918ae50026 0x245a009cd5b0e7a)))))) (q (q (q (q (q (w 0x2b649a8a471be2 0x374092812f0325 0x32a416340bd8952 0x9bc67b81f7122e) (w 0xe2405e834f04aa 0x10d41788ae50656 0x1cdc35b80ad086e 0x1784480903d0026)) (q (w 0x184c28a86550b5e 0x15046ad877b0952 0x237c038893501c2 0x91c49e89b50b2a) (w 0xb1436480db000a 0x1c840cb400586fa 0x148498a950e86 0xb143648d5b0ef6))) (q (q (w 0x1cfa002c3b50e0e 0x4e38f90a71e36 0x157c4da859b14f5 0x1e6c80a40ad8296) (w 0x47493e40bd80ce 0x33405b819881b7 0xe6c61140e18386 0x49646588dd11c2)) (q (w 0x9c415e82a901c1 0x71c0e180dd094a 0x129429640dd814a 0x1a342b9412f8952) (w 0x6662bf8faa8307 0x76e75892172415 0x124424480190081 0x1062de88c08033)))) (q (q (q (w 0x1e420eec70711bd 0x41c209bc12d026e 0x257a105d09b1fae 0x39e4481424f9a9e) (w 0x2e4c4af4253a24e 0x27142de88fe857b 0xb1e8578980858b 0x24f2166c47722d9)) (q (w 0x12a42f6426784ce 0x42843e042dd8942 0x2db45e981610cda 0xba610d830300e2) (w 0x392186c0b9203d 0x11041dd83ad20c6 0xe1454b8ea119ce 0x4641ad857d1c1e))) (q (q (w 0x52c6dd817a86fb 0xed62be811906b6 0x258a1f9c7691c25 0xfcc4f284198e0e) (w 0x2f0a215d12513d2 0x9bc7f644418dee 0x10ac9494465822a 0x1dbc5f887568857)) (q (w 0x1b2415544918c2a 0x1c0168d470922 0x10ac122858302fe 0x1e949835b022a) (w 0xd6c1228e6310a5 0x41494a44918b06 0x1c2488418892b 0x10a473144a5a526))))) (q (q (q (q (w 0x27942c38e13188e 0x1c248886d094a 0x27a2003d29306b6 0x133466144918e12) (w 0x126a252cd5b14aa 0x172254c4c90986 0x105c3aa82e705da 0xd240b58cef0852)) (q (w 0x1bf4006835b1da6 0xbb66a3875485cf 0x4382257c6fb0695 0x5f479886150d92) (w 0xd6c12285830296 0x5f479886151e4e 0x52c21582450b06 0x1e949835b000e))) (q (q (w 0x10ae1ad879f06f9 0x268a268c6fd0695 0x18dc23381450a7a 0x20b42818a1310a6) (w 0xd6c8d3451394ca 0x4441dd8fec8a5f 0x24c22d92868acb 0x84c58545699242)) (q (w 0x449c47585958a0a 0x15941c58385114e 0xb450c802f00fe 0x144c44b461d86b6) (w 0x4144b5909f0716 0xdf44268569049e 0x1ca41ad895d0c3a 0x338c0f8451380be)))) (q (q (q (w 0x241c380811116b2 0x7d4109820711d6 0x25ac35f83051b72 0xd6c32d86730ce2) (w 0x93c453828b0a0a 0x134024804f12ba 0x340a583b500e6 0x144e394893d0a26)) (q (w 0x21c4268a730515 0x4a4c383851300f6 0x30fc2b94513800e 0x414545884d08f2) (w 0x16140bd80e7022a 0x18761dc91148ad3 0x52c4268115015d 0x170c0fe8569028a))) (q (q (w 0x132c23788eb120e 0x144c383835b0b0a 0xa2a057d293000e 0x46473245698e0e) (w 0x41408a884c8c87 0x23ac0fe8ce28c93 0x2d4c31d87070e02 0x39c94985f70c86)) (q (w 0x1c0888119224e 0x1d6c1788a448c87 0x25ac58983f50862 0x21dc60286f50dfa) (w 0x11fc421816f0aea 0x15a47938ee71ace 0x4a4c1ad800d0296 0x39c44a838b022a))))))))) (q (q (q (q (q (q (q (q (w 0x1c0888119224e 0x36383864912ba 0x2dc620841d03e1 0x190c0068e648c93) (w 0x257a006c0af0232 0xef44b84643876a 0x105c6a389070eae 0x419c1be803b1b82)) (q (w 0xe141ad81530c86 0x2a042d281f50afa 0x11bc265817f1a02 0x257c54b857d0a6a) (w 0x1c1c394862f06b6 0xef65b785328077 0x105e4ae850312d5 0x9bc15c8d4713a5))) (q (q (w 0x21344b2861d07ea 0x5fc0a2814b0ace 0x40141ad815302ea 0xc1403780ca8573) (w 0x25ac47588a7033e 0x2c2c4308b530f66 0x7d411b82410c82 0x25742dd84170572)) (q (w 0xec38189650ce6 0x3e0201dc93d0e0e 0xec94340cb8456 0x144c057800d0e0e) (w 0x1922006c0072526 0x2634157403b8482 0x15f41da9066815f 0x82a0cfc35b0232)))) (q (q (q (w 0x3c9c52a871f094a 0x6e46ad891d033e 0x18bc949835b001a 0x41c474a400d800e) (w 0x3f5c0b182dd0582 0xec47b28a55094a 0x366c0b4835b111a 0x5d406f924a82c7)) (q (w 0xa7419587270712 0x9841fa84311506 0xeec11b85650462 0x37e6cd835b0222) (w 0x33bc2138f1f0eb5 0x8c41fa8d470ace 0x187413280851e02 0xd6c0a2814b10a6))) (q (q (w 0x214a105cd9b1e3a 0x5d403c8085114a 0x64a105c35b0416 0xe0a118c6290c3e) (w 0x1bf458942659b36 0xa7c02d8575053b 0x39cc3a7841d04c2 0xd1c213828284c3)) (q (w 0x1e4130826519de 0x45408288530296 0x366c1ad8f1d0416 0x1c1c2a4895e820b) (w 0x215c130ca5f0417 0x335a132c3bd0c82 0xef413280e724da 0x414120868b03ea))))) (q (q (q (q (w 0x58c0dc80df224e 0x15a206fc62f02d2 0x3494980df0cfa 0x4382006cf27000e) (w 0x2a6206fc00d0d12 0x267a01dc35b0076 0x4162c289371cc6 0xdf20b1c00d21c1)) (q (w 0x165445d4169876a 0x32e2e180cb00fe 0x26d42cd8a930ae1 0x9964cf814b126a) (w 0xa0e0a2814b133d 0x9047318e8b1b79 0x2cda14fc58706b6 0xae612984ab191a))) (q (q (w 0x7a472b832901c5 0x2c4c15c8a471c12 0x3cc437e853b0bee 0x5f407380491492) (w 0x398c429814b1b7e 0x5a41ad91a71b36 0xd1e19583888653 0x337c0bd86fd1491)) (q (w 0xdf62c3867506b6 0x1541778b13055d 0x1b6470586fd068e 0x390475c8e5b0ae6) (w 0xae42fb8e431d02 0x469c71486751b36 0x8ac0b4829f06b6 0x39c20f842f0b0e)))) (q (q (q (w 0x311c429814b06fa 0xca470984290efe 0x1dfc33a8e290b0e 0x2d8a0b4c29f1c26) (w 0x1a64250862d0902 0x300c37d83410cd2 0x383c23284290376 0xc08a861d1b82)) (q (w 0x38a4709877f02d2 0x37c0b186750b0e 0x1c317929306b6 0x15c02482ee81bf) (w 0x109c214874b02fa 0x58e1f9812680af 0x5fc21484410ea9 0x1b4c1dc83f506b6))) (q (q (w 0xfcc49a8cef02c6 0x1a7c2694169822a 0x30142828531163e 0x59445d85ef136a) (w 0x10ac043802f0052 0xe2c317816900fe 0x356c0dc85c3126a 0x18a448b81fd191e)) (q (w 0xc1f983bb1202 0x10a401682ec805f 0x4540178c1b02f6 0x1b4c1dc83f506b6) (w 0xfcc49a8cef02c6 0x15c37a8754805f 0xbc14184a31aa2 0x187c647819501ca)))))) (q (q (q (q (q (w 0xeb41dd835b0c52 0x58c36983b907ea 0xbe1f9893519de 0x1d6437b84291805) (w 0x1b4c017924f0eb6 0xfd4677835b02c6 0xbe1f989350772 0x170c58580cb2085)) (q (w 0x24041ad81150a06 0x22ea02bc3f3140a 0x7f410989171886 0x15c1418b0b03ea) (w 0xe2c68f8a050a06 0x24d41dc83f519de 0xfcc1dd89010b86 0x34b202bcd5b0372))) (q (q (w 0x18a448b81fd0bee 0x2404017859b00ae 0xe2c6ad83bb0372 0x4a4c06f83f3000e) (w 0xd6c24a402f801a 0xfd418782ae80af 0x12bc2b1826b1d52 0x30140b7835b1fda)) (q (w 0x347a065c3f3126a 0x5bc7f680cb04d6 0x32e1f98935180a 0x84c48b803b1175) (w 0x153c01dc5f703fa 0x39c49a862f14c2 0x2da2072c1111202 0xec320416394be)))) (q (q (q (w 0x140c49a862f09c6 0x215a01dc901140a 0x44401d816582c6 0x11941ad8495133e) (w 0x84c5f44169938e 0x323c2d481c082df 0x5d402785750c52 0x22ec0b78901046e)) (q (w 0xcac1fa82af10d2 0xd2c135893d0dfa 0x24d40b48fed19ae 0x267c1418a050b0a) (w 0x32c232835b092a 0xfcc0cf89c70b36 0x1c00680df2526 0x386464840cb805e))) (q (q (w 0x101406581b914a2 0xbc1f989350e8a 0x32e949800d01be 0x16bc2dd8a550371) (w 0x359430e924e82d3 0x324416e8c8f07ea 0x294452a84a50dda 0x1d141ad84050372)) (q (w 0x14bc0cf83f3126a 0x30945fb80e482df 0x140c13586b906a2 0x28140cf89c70906) (w 0x125430e899f0506 0xa7413240e586b6 0x5a40cacc8f01ca 0x1874003819f138e))))) (q (q (q (q (w 0x37c1f9893507ea 0xbc24a800d2526 0x39444941bb86b6 0x6ec072ce43015a) (w 0x1874141899f206e 0x5a4065893507ea 0x37c1f9819f138e 0x12549498007001a)) (q (w 0x267a0ddc35b005e 0xd6c24a861d01ca 0x18741419037032a 0x67c4e381690196) (w 0x4a4c00680df07e6 0xd6c0178495000e 0xc1400e829281cb 0x27c449e844d04f6))) (q (q (w 0x1e6433b868b103e 0x28942a683950752 0x215c16887e714be 0x39c56a82af10c2) (w 0x5ec45d834704aa 0x113c54986f505ce 0x26d4132810500f6 0x24044b6893513f2)) (q (w 0x8c42fb862f02de 0x32c297835b092a 0xbc0cf89c702d2 0x3464784b1000e) (w 0x52c00180df07e6 0x1bf4904401da526 0x58c0bd834b00be 0x120c281803b10ae)))) (q (q (q (w 0x28141ad814b003a 0x3940dd862f02de 0x2404314891703fa 0x271c0b480cb0a5e) (w 0xfcc003802f033e 0x76006929301be 0x323c00e84650945 0x3406f83f3126a)) (q (w 0xd6c01784952526 0xec0b2817a803b 0x15cc0568f311526 0xd6c24a801d133e) (w 0x1194141852f126a 0x5a4065862f02de 0x1c017819f138e 0x4a4c00680df07e6))) (q (q (w 0xfcc02b899e803b 0x1bbc3a8403b88ca 0x1bd46478d430952 0x9940568a930a1e) (w 0x2c3b68935136a 0x15e0a590370006 0x15cc2fb81650c71 0xc3c34e8d42815b)) (q (w 0xd6c1a1826b07ea 0x52c81b81930eda 0x32c01d800b0a5e 0xbc0cf89c702d2) (w 0x74602822b000e 0x4a4c06f83f3126a 0x111c35540e5801a 0x365449e806f0916))))))) (q (q (q (q (q (q (w 0x119c23e805b1126 0x52c49a8505015a 0x1bf402b405b81ce 0x394612805b04ca) (w 0x18bc0b7835b02d6 0xc22d88bb03ea 0x14bc0a590370326 0x5a4065803b0016)) (q (w 0x1c017819f138e 0x24d400e8c050456 0x3494980df07e6 0x13c2688570803b) (w 0x52c00e805782f6 0x271c0b480cb0076 0x37c1f9802f033e 0xd6c9498007001a))) (q (q (w 0x360a58056800f 0x18e4430881b1c8d 0x87448b801d8a0a 0x22ec73d85f7136a) (w 0x13c798807b1466 0x72017c96d00e6 0x25b449d89830602 0x2c8200ec91703ea)) (q (w 0x8d4480403b8742 0x7d400e803b1176 0x25b44c1891707c2 0x7434189b4803b) (w 0x342b98e7b0bee 0x260c0a5802f02ee 0x7423f90e4803b 0x25b437a8eef0372)))) (q (q (q (w 0x8d471d88ba803b 0xec43089011036 0x6e2027c1f51c6e 0xf8402740579efa) (w 0x28e42fb8917009f 0x5dc02b801d0ade 0x52c0038983005e 0x10e4006896d1276)) (q (w 0x2345498e5e803b 0x140c28489b51176 0x2064532863d09ea 0x323c48b82091c8e) (w 0x2c6cd85f70c52 0x2814181896d0006 0x3449d80071306 0x493c872400b8872))) (q (q (w 0xc6cd801d0016 0x15ba005c43912da 0x7629a8e2f191e 0x1854017cd6721c9) (w 0x25b40a580031b36 0x52c001802e80b7 0xbc35a8c8e805f 0x16ec0dc871f0e82)) (q (w 0x16c4f2800b0b5e 0x366c4b6801d138e 0x391a005c4390296 0x2814181850314d2) (w 0x3a2445d401d8412 0x391c71d82f11466 0xec43089011036 0x15c2dd804f1c6e))))) (q (q (q (q (w 0x25b410483e1003a 0x245c64785f71306 0x33ec49e401d8c52 0x19cc093401d803a) (w 0x3d3480b8410805f 0x33ec43b893d0606 0x1904430885b1036 0x17aa01dca050a06)) (q (w 0x2f9c0c591230982 0x40646f78f8d0146 0x240445d80732182 0xec0fa8215043a) (w 0x366c39485bb0f1a 0x271c00e814b1306 0x31441a7403b93ca 0x17405186fd18be))) (q (q (w 0x11f486a900d0aea 0x1cc05b889303e2 0x22ec70d8b111c4e 0x82410e8901122e) (w 0x260c6cd81f5042a 0x3252027c71f0296 0x24f40f8830307ae 0x3eca02bce27016e)) (q (w 0x434c84885b10b72 0x1ec443d405b9fb6 0x2cc35f80c91d0a 0x16c1eb81f10eb6) (w 0x140c3a2893d00de 0xd7c819405b860e 0x256402b88bb00b6 0x140c0a589f91306)))) (q (q (q (w 0x6e4027871f140a 0x271c00e802f0076 0x160c4f2859b0afa 0x245c00384390016) (w 0x21dc5fa893c80af 0x216c3f38cfb15de 0x16f4320886110b2 0x88411489011176)) (q (w 0x2814281891700ae 0xbc01d81b9009e 0x166c2be89c7003a 0x10e4005858313ca) (w 0xc0c64a4057800e 0x15c1f08cfb127a 0xec0dc871f009e 0x25b40178a050a06))) (q (q (w 0x166c4f289c7003a 0x10e400585830afa 0x270a005c0071306 0x765f28c211b86) (w 0xd2a01dd055000d 0x30e4219404f8dee 0x25aa02bc3f5055e 0x1124453405b8e0e)) (q (w 0x477203dc963120e 0x1a2449e40ad8e12 0x5fc01688528193 0x41e400340cb9b7e) (w 0x7e445a40078076 0xee255891111f2 0x259206fc67520f9 0x289456540e58e12)))))) (q (q (q (q (q (w 0x58e3888906820b 0x367a03cc0791279 0x1c24482416586d2 0x289a0b5c8fb02d3) (w 0x5948d9416f8c12 0x41e421c85870cea 0x139c06241658e2a 0xa9c18b896901aa)) (q (w 0x3d6a0bdc07f0482 0x36ca0c9c5df0a3e 0x6562c38675028a 0x26da0b2cf4502c9) (w 0x3b6c4af419f812e 0x70604b895c8377 0x1cca0fccae30cbd 0x25b2109c3a70b86))) (q (q (w 0x213478581650516 0x59487242319802 0x8c43838f0b0462 0x99608d834e8463) (w 0xa2e38f86290ea5 0x104c1ee82fb0fe1 0xa761798f83081a 0x3542d384c10011)) (q (w 0x10b40e381bd237a 0xb3a004c09d0846 0xfd421b429f8632 0x160c27f42b98eda) (w 0x104c5c68cb685a3 0x474c8f342dd8436 0xaa615481d10146 0x1622173d13d038d)))) (q (q (q (w 0x7ec46142ed8236 0x489c46042ef841a 0x80446a42ef85de 0x239217dcae71222) (w 0x2352187c2150412 0x81218bd0952076 0x86c45a42059d5a 0x87446a4319913e)) (q (w 0x80446f4217842e 0x1c2448d4329922e 0xd0e93288e28683 0x836480820d11bd) (w 0x244a1a3c70911f5 0x1ddc30d43418682 0x1f2435f90ca86b7 0x18ec2fb85fd0eb6))) (q (q (w 0x13ec2808a6510ee 0x1c5c8fb8889110e 0x1c7c4b3895906bf 0x1d7c4b1896b0b5e) (w 0x29643a0896d0ec2 0xda61c5871f1a72 0xdf630f86250581 0x21dc37286bf0eb6)) (q (w 0x1c7c35a8717110e 0xf844b584070b22 0xe0e34f83d711ce 0x3e0c3e48b011aed) (w 0xda21c4c209072e 0xf6c1f284070706 0x164451789630412 0xda647383e107ae))))) (q (q (q (q (w 0xe0e394824f1b1d 0x17dc5b182ed1b59 0x2994247863708ce 0x1c438b8889105a) (w 0xbb61dd8679127a 0x3ec38b82611101 0x2584281892105da 0x44744ab895f0e0a)) (q (w 0x80c4838729049e 0x9861c1820f11d6 0x3264483820323ed 0x2594130896f1e4e) (w 0x140c88e89570e06 0x3ed2130c70512c2 0x1f1453288771536 0x1a7c4458889110e))) (q (q (w 0x290410d87171b46 0x25647e983c912ae 0x140c31786e112ce 0x24f2176c96d0e0a) (w 0x19e434f89571fe6 0x196c22386691496 0x21dc5a8854b04aa 0x220444387a714be)) (q (w 0xbb407d87171116 0x1c043818f2712ca 0x93c4b685031242 0xaf42dd85b90b62) (w 0x54c2cf82610b5e 0x257c4b684830c5e 0x3340518a4684c3 0x1cc05b8fd503e2)))) (q (q (q (w 0x24841e18b71109a 0x2902176c2c9046a 0x33415783110586 0x160c0d78189131a) (w 0x36d454381f1035a 0x213403980b709d2 0xb2411a836f1b92 0xe0e0a482ed1242)) (q (w 0x2a1c0f881ad1319 0x100c02a923900e6 0x15cc2b78af30886 0x52411a858720ae) (w 0x11f47f140558592 0x1cc78a8ff905c6 0x213415680b9014a 0x44424c9025038e))) (q (q (w 0xbb402a83830792 0x2c4411a89210592 0x1cc4c640558292 0x70c0df83b7251a) (w 0xbb6052823503ca 0x3741c1cc770e81 0xc4908111057e 0x12fc26180b7019a)) (q (w 0x1cc05282352246 0xf242c3836e81bb 0x3740e284e91546 0x3340f48189211e) (w 0x52411a8073016e 0x189c7fc82ed014a 0xdba066c9211622 0x1fc2c383c9061a)))))))) (q (q (q (q (q (q (q (w 0x8d46e48af316e2 0x61c42640dd8292 0x4a3481281bf01ba 0x29411a8921019a) (w 0x33658886271ff2 0x4a340c4817101c1 0x7140e184310206 0xbb406683c3169e)) (q (w 0x24843138ff9014a 0x2ba066cb11046a 0x7c46588189035a 0x2ebc0668055150e) (w 0x1cc0a382351242 0x2946f640af816e 0xa14811830d1dea 0x2c440668a5b00aa))) (q (q (w 0x409405b8073046a 0x2be5d78921015e 0x43c04e830d2049 0xb2402a884d0116) (w 0x24840578baf019a 0x17547fc4055846a 0x1dac734408b8bd2 0x3cc00a855a815f)) (q (w 0x1a4449e401581ce 0x3760a49182819b 0x236a028c05103cd 0x19d483040e1800e) (w 0x51e30a86188207 0x49aa0b8c585197d 0x189c72241ad8ece 0x79e10b8318838b)))) (q (q (q (w 0x2e0a0f4c6750f1d 0x8d46e442178456 0xafe1118d98850b 0x2032176c76b18d5) (w 0x16644a3430d823a 0xea62918e868633 0xa22035c5db00d5 0x1fc68642898c4a)) (q (w 0xec62bf8ddc875b 0x1c621dac58314ad 0x19d472843b987f2 0xf7600388c8877b) (w 0x49a21f9c58d1de1 0x366c9274403947a 0x105e34b886e880f 0x37aa20ec58519d1))) (q (q (w 0xc0bd441f8402 0x108e3b08c7a82f7 0x2e7a213c6951695 0x89475544298446) (w 0x31e06391008857 0x422216c23d0d35 0x19d480340118022 0x10be34a86a28213)) (q (w 0x48e2219c3f51bcd 0x88c7c64441846a 0x11261118be68887 0xf4a226cd9b1815) (w 0x86c5c743d3854e 0x116e1118c12889f 0x365a07cc0f91cf9 0xc0484c4465874e))))) (q (q (q (q (w 0x2c9c1c0804e88df 0xdac49e43818dee 0xc4e189893c86d7 0x24f218ac3151279) (w 0xc7449e43098612 0xc7e18f893c863b 0x24f2245c6851279 0x1a2c49e44958cf2)) (q (w 0x12a633e893c8947 0x24f2257c67f1279 0xc8449e435986b2 0xc2e185893c8643) (w 0x24f2047c08f1279 0x20449e4085810a 0x1d603a893c8103 0xa32131c2631279))) (q (q (w 0xa3c58b428d851e 0x9c614782708997 0xdca192c28f0649 0xa3c1934373851e) (w 0x13461478692864f 0x252049c28f0125 0xa3c1b84095851e 0xdb6147836c86e3)) (q (w 0x2fd2147c28f06dd 0x954301436f8dc2 0x139e2d98c1e89a7 0xcf2274c6291a31) (w 0x2c1219ec8911606 0xcf6512833d04aa 0x313a171c2e30995 0x2612190c321047a)))) (q (q (q (w 0x5a27fca0b1106 0x46c0ac40178742 0x1b4c08441598dee 0x744823450f87fe) (w 0x46c0ef900d03c2 0x78661d8a1c83bf 0x144e4fc867513d5 0x12cc0358fa91369)) (q (w 0x41fc3e489c7096e 0x25f2035c99d13f2 0x12ce33a88d702ca 0x2832297c303165d) (w 0xf9c23388931e26 0x1fac24484d51f6e 0x3e4c51d8aef106a 0x3fcc032887110ea))) (q (q (w 0x1aa450285030a5e 0x29413883830d3e 0x71c14180350146 0x11bc45d823516e2) (w 0x297c64089f912b2 0x16e42d790891202 0x42da01ac0e7138e 0x27945028a410a06)) (q (w 0x1dc45464383880a 0x5dc147808e87cf 0x184c331452f82f2 0x14ce35a8a408a63) (w 0x4a02021c0430169 0x14d48c640b58b02 0x35402480d08a97 0x1d641c387568093)))))) (q (q (q (q (q (w 0x152c2c58f28870f 0x2522a5c5d708ba 0x1e4118454d8056 0x153e073918a8463) (w 0x6322add1cf1be9 0x466c2ad8d790ba6 0x158e006909e831b 0x5b22b2c1131ffd)) (q (w 0x14d42b289e11c62 0x38bc4de88d5139a 0x23544e681130a6a 0x48a42ab4565937a) (w 0xf8456f45679c62 0xef48e487528b13 0x258a2c6c6290292 0x164633a89dd0e22))) (q (q (w 0x474906459593ca 0x1c41818d608b33 0x169675291388b37 0x34042319237206d) (w 0x44844bd85a51796 0x11d22d2c5351e16 0x118c1c244758a6a 0x169e6d88dca88c7)) (q (w 0x41622e9c5f10935 0xd746cf45df9bc6 0x17be23391a08bd3 0x8c2277c4ef2259) (w 0x8c6001853506ca 0x169a301c3031ab9 0x2fc42945a78a6a 0x7b40f881870312)))) (q (q (q (w 0x186618482ae817f 0x127a04fc09f02f5 0x3ddc3508fe916fa 0x138627089ba82f7) (w 0x39b20b6c67302d9 0x26439d8afd0982 0x3aea260c71f0d5e 0x3d5a2eac61f0baa)) (q (w 0x1794670461b87ae 0x65c51b461da22e 0x481462d92550c3e 0x36bc7028852832f) (w 0xb02313c53d14b6 0x23c22e6c5dd0b9a 0xc9437845dd8c26 0x3aea192c6df0d62))) (q (q (w 0x366c8da862d8b9a 0x254c31346398c2a 0x33242e684f115ee 0x6ac89d857f0c2a) (w 0x490474941ab9b36 0xfec04f44f18c2a 0xb0429691970866 0x160c6eb83b5080e)) (q (w 0x27e30a8d9b05a2 0x1ae4136846118ed 0x1b5c1c091e08867 0x49042758d552172) (w 0x14d42bb917309e2 0x106c3ac43818c2a 0x1d6427584f088c3 0x185429a857722e6))))) (q (q (q (q (w 0x38048cb82c08b9b 0xb448f182c08c4f 0x28ac76b42d1876a 0x172c3078654876b) (w 0x147c35986f08b97 0x190e84282c08c1f 0x303c6fb8c110581 0x190a119c5770466)) (q (w 0x190e2bb8c111bc2 0x304460a81930581 0xc541674193848a 0x214a131c2630146) (w 0x232203cc079010a 0x258c4ae896b04c2 0x3d244d840858e2a 0xc56873849e84c3))) (q (q (w 0x192607785430031 0x1e747a7801b1321 0xace1598fc28037 0x6e2d8801b1e0d) (w 0x15b2326cc770ea5 0x1d6437a8e5b1afe 0x22c02a46638eae 0x22e47588a7120e)) (q (w 0x18ae31590d10581 0x232233cc95113f9 0x111c58a467d8436 0x1a1627b8fca8cff) (w 0x1d848b790ab028d 0x139432a41478e3e 0x1d848bf8cc90bc2 0x1c444af46558c2a)))) (q (q (q (w 0x1a2e35782c08d13 0x1846392853b0c21 0x10c418983091385 0x198a184c3fb044a) (w 0x1862346c3fb0c52 0x1d5c21b87270626 0x18666cd8eae886f 0x3172040c08110a5)) (q (w 0x1a3e2d985bf0e56 0x42344418369049d 0x229c03d8907060e 0x258c0fa82350442) (w 0x146c160469192d6 0x1c7c3af86cd0baa 0x40dc94682c08a37 0x5c412f81490a5e))) (q (q (w 0x35da0b8c5851b36 0xc54209425f89f6 0x42ec1f283db0712 0x206c776825f1046) (w 0x299464489591116 0x1d840d543899112 0x98e35b82628357 0x3e2c26c92070dd5)) (q (w 0x175638f8abe8a5f 0x23820a2c14510a5 0xb02349c9190406 0x1c7c9028f792156) (w 0xb0234bcd9b0ec6 0x1d8c9028f790132 0x1a6e6ad86999b36 0xc261dd83590611))))))) (q (q (q (q (w 0x28c0528e730c55 0x4cc8c746a18476 0xb3c261852a8d47 0xb3e05180d52376) (w 0x18e2295c4950ad1 0x1c1c4ae46398ec2 0x1aae8c089628d4b 0x17b2358c51f0581)) (q (w 0x292c04c861f227e 0x46d46cd8da718b6 0x30ac16040998ec6 0x1306366875f0982) (w 0x18b2236c86b08d9 0x18b2359c6150ec2 0x18b630a876120da 0xf146a388e91385))) (q (q (w 0x9f613e90c48d73 0x1c5a36bcf93066d 0x5c21c4c2090712 0x5c648388eb0442) (w 0x1b660e482fb0fd9 0x239236dcd9b18b5 0x3b9a34bcc990d2e 0x223c8bf46dd81ce)) (q (w 0x6c412446e78ec2 0x3740f5853d088a 0x154142847b0176 0xf5c84688a70116) (w 0x25747a686bf0212 0x241c0b886910292 0xc0c1c488eb19c6 0x1c544ab828f1c0e)))) (q (q (q (w 0x206c2b48d9b0e8a 0x2224532888b0f4e 0x14ac38b888710ee 0x15a404c896312ce) (w 0x255c1cd873080ab 0x25bc38b8881144a 0xb0422a807a82e3 0x35e414484071cf6)) (q (w 0xa6203dc4770b0a 0x18043e4806505ee 0x256434285fd106a 0xa4416c84168713) (w 0x87a16ccf4d09be 0xe2416c82f7060a 0x47dc39883930666 0x387c271820b05fa))) (q (w 0x1d1403d895d0a06 0x297c44587e70cd6 0x22245328881144a 0x54c38b888710ee) (w 0x10144b78ab312ce 0x1544b1824f02e2 0xb8c52b0ad2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555024665588318212),(2,139103321989175),(3,12953264180),(4,5213057168912366278167256118657157),(5,5172628524015820398903995317010484),(6,534855083670893083243362443316),(7,119860593524871),(8,631416521322206814367086944308),(9,42540468506036443022952400717771669557),(10,626462042926857258339456458773),(11,20937876514619370264251867280196182036),(12,1012734087004457316413960527890),(13,3657476037803109027561572628811873437356277766),(14,42374030941390697243467870422810296372),(15,1315075283132653581),(17,1333091880732368901),(18,12101392913610580230149),(23,16644972664),(24,66800826099900788803485832),(25,136353737678968),(26,94314214332760797225207500172811777401047186584387552472313446165302854582293),(27,1139534415212847257),(28,954875284611965077),(29,1008893188419747873),(30,8338811121961370976389),(32,5756068751473296187416),(33,9961593105865477586959),(36,7674638256168252833927),(39,1130506872912248884),(40,113262516691087),(41,113260906021007),(42,2843689418449362105947818782556340825170034741),(43,5192928283519848188376467065110690),(44,1117009819066105908),(45,16107118704),(51,10330415394599735599109),(53,16472635357616457992596468010892033133694844990179634992979993),(58,79723788034088),(60,84122438541352),(61,479159946452838283434331968280205560873014),(62,61147003104698635621975339866022871084),(64,657605269384118312),(66,72543814273095854728355894),(68,1135043459835043960),(69,76472158838264095450562576),(71,110511187370024),(72,968391031362994228),(73,7379346223155702169641),(74,7379382251952721133609),(75,14295834777),(76,77078356093388580575674561),(79,5192928280498935758538626259493017),(84,68009641239055924328562821),(85,41210530509533317509903960959219826808),(86,116556756353108),(87,77077913344507014826090704),(88,515044717463179285298995593348),(90,9187564039927376830671),(94,3568500369119495685656052648375407914512433158),(95,4503165401215386987793049950797956),(97,4503205020737253030085446568378502),(99,633901772974213054942915207252),(100,2039848),(101,65288783404191010264350866),(102,16174882856),(109,968391031698727045),(110,9408807866973765755033),(111,136904231084128),(112,869264005636980760),(113,116010960257179),(114,15436079158),(116,168797668190788820784223236571619326476292),(120,435579043268545366038795617218795504050182),(124,1531270604227944453),(128,8228216236355917185054),(129,1157562001888428096),(130,1878069770600284189),(132,631421964366411451708906930366),(134,117107988783156),(136,86321931657268),(138,84122639835188),(140,117108257234996),(141,86321663090740),(143,117108525670452),(144,117107988668468),(145,702645114753835061),(146,6490995067490967778500007690502168),(147,16644882552),(151,1080984321119551632),(154,136352931709030),(155,14351864157159685283844),(156,1148550411231813822),(161,126454038732824),(162,968358042658717828),(163,9408979012003527106646),(171,6653175108602654943965477024768021),(172,1130498624762978356),(177,10604044318),(178,16711688345),(180,139648446554140),(181,139653413044252),(182,132506184523872),(183,314474552489378214395135647773),(184,2843671721107785660758679637928292358159777845),(189,28135300469020532069232304747031250388287192449030),(193,37389040616189916651943943983011700886),(194,1139547610023633080),(198,631415616694129672019758039197),(200,138555177050236),(201,633898146196754211055391187097),(202,1121514518138265747),(203,77380661434342776573010082),(204,68010268698601747129802897),(207,1135024214354395208),(212,34156139337704900969791505),(213,9408979012007084236953),(214,1148554810285105371),(218,1139537164662710374),(219,5172628535200708790346518279487608),(220,138548733771828),(221,16711843924),(224,117108256604214),(226,972895730904850567),(232,103915459944500),(236,227806659595640129534912806932),(237,3925101313739088668212658934113614508121653279),(238,136349642842136),(239,631407152220891777286089515060),(240,3579051189256885346329),(243,1008889889078911009),(244,9187478466036428816584),(252,557138912105542943020329926758),(258,1008893187613794337),(262,9150287705672744706081),(264,11806479192864413949969),(265,14020088505352818434077),(267,9408807865324162769049),(280,65289927318514504312086568),(281,77380144799407923139190943),(292,6789117975588439728263),(293,1315111018065862660),(294,381133200089176659812239535760146604113924),(295,1135023660840230966),(296,2031743),(297,1135023664799686749),(302,1315075283132653572),(303,12987016787981033013279),(304,1657456617690325089),(305,9334899273145271853096),(306,6936777502618954014772),(307,11073388584),(308,846774598091571252),(309,11611185204),(311,11074052148),(312,774709854475821097),(318,10920936402533069692935),(319,1459212463857246212),(320,10847144912193109417990),(321,9150553418602596302968),(322,6789108968389319204997),(324,9408879927867479810249),(325,9445881522748464488607),(326,126455045472297),(327,1116998273119723561),(333,101716705206406),(334,1012731670886960647221872500768),(335,72846488364282292471103628),(337,113954688291375992583708725),(338,311992928758686608703401328670),(340,428375616455404435738861903924),(341,2081016),(343,102266259734690),(344,96725429056282854917644313),(345,1657386790648520749),(346,114859759342582636816474144),(348,631422264937465707556729274528),(350,954848889419833398),(351,7564070381167729320071),(352,14631420108),(354,8855392004271011274845),(355,623994323171292798251346698293),(356,8191345248066774179987),(357,262466260059102798556430442500),(358,9408879932815282159817),(359,326708294684930341953505692676495208751240),(360,77077507516134643362963609),(361,1657386790648406055),(362,63144820480370397701593152072028954656),(364,33617838340421239993549114615797878563251146792996),(365,9445602261634188107936),(366,240182432915918712263783161878),(367,515045321926098099812703469702),(368,633902377326338797979305238685),(369,105014568730665),(371,66497856775238580838645812),(372,279805582297348167637781389332),(374,9408924968811891384480),(375,711654513232584737),(377,11806488200064071442464),(381,1008893188150665249),(382,13577366650331427348521),(388,77076142173315623119388712),(389,97318524297256),(390,8043753310768690602117),(391,711654509541597217),(392,1085469776657268881),(393,106114751766568),(394,2292174755704676234238833057022001),(395,1008892088639037473),(396,1148554809277882420),(397,77379554463061318959358109),(398,106114751537192),(399,132504104607784),(400,72846082373759442560811048),(402,23386858736340463184978859726896522857180858286121),(403,8855301943827497320489),(404,9150296712871999447073),(405,12550823988),(406,12013690932),(407,9335070438522575577141),(408,38386022452822518765463580648129372213),(410,1387177408263987241),(414,8458527444099114428100972563103797),(415,103916265431092),(416,139653413060638),(417,139654688079896),(418,103916265185332),(419,126454307217436),(420,846777896962129972),(421,846777896961998900),(422,828760198978109492),(423,846774597487591476),(424,846777896022474804),(425,1072075116632156291904443719688),(428,106115287646248),(429,1139543211977056444),(430,136902151184436),(431,1563332541249466283313271382550591442707612697994547429407),(432,9445746397715736666272),(433,136901614051380),(434,106115288473640),(435,76473708644065888665796663),(436,76473413072751969153032223),(437,136901614051368),(438,864792843481686057),(439,911223011752837728389030027281),(440,1116994422614433833),(441,1116998273120534569),(446,140202699579596),(448,348491517534917977625129043579508591181876),(449,500937685973619976815002565263085600776233),(450,968391031027605556),(451,77380661335267431517880482),(456,15089999660526313381934),(458,1711436584052023325),(468,8892253987565024190600),(470,7231862353554964619397),(472,9445881507353758081184),(473,851275997957562420),(474,633902377916778744420364763286),(475,1139514621251829917),(476,1148555360107765935),(477,106115556941876),(478,77380661420850671200747726),(480,76473450290564717329252511),(482,828757449729155124),(483,1139508573870653492),(484,139100905775156),(486,18135842793220184280825864),(487,5111711971772292256281481385705525),(488,5192928280498898716417394667126837),(489,5172638442649035714316601402818702),(490,9335020892328060756020),(494,106106496385048),(499,9335137989766125912128),(503,240188780772654411993527296020),(504,64382863906313925882445969),(505,9335065929424986906758),(506,1148524020670759074),(512,105565935476894),(513,77380439947316950917095584),(515,8523395679932774555780),(516,534850851397385166723711402130),(517,11806479192865823432752),(519,67797767502730360792979213779187810336),(523,38085258954455229361668140),(524,15033376864),(526,8523364150336397279385),(527,11806208971389683359769),(529,9408979012003527122996),(530,9408843900169972523205),(531,33853944744784538091667500),(532,66498779238544156535169158),(533,549703714644382320567417708686),(534,77380661308244735986737297),(535,309519165997400627436425879556),(537,138002468020357),(539,5192928275057367460082360132042792),(540,14362280022),(542,2292140091871939281655592816713753),(543,9335011874131072393349),(544,4381522934052627903213456376086673),(545,5172564143275981133106339327909940),(546,950348591616016516),(548,5172559195142712139902418035023924),(550,9445881522748329812125),(551,29318849481633906582274068),(554,7969916788280344584325),(556,15436283928),(557,32071479521656860587651390155357560972),(560,77380661366792629110907041),(561,968391028141760564),(562,4612100396326914007069),(566,2555858464789129588783943663501358),(567,240182433026621697452956360721),(568,999917329072046103),(569,9408879922918737567889),(570,633902378470289150823752196309),(576,1035941177416278150),(578,89463204195910830438817830),(581,1974312),(582,279796513287508077533527703569),(584,139653009956960),(585,106390084249001693230407705),(586,1892392),(587,1711436583582310429),(588,66497856775238581174181940),(591,15053020595190753755202),(593,1646632),(594,1148557006959288372),(595,932334193106534532),(596,16175128616),(597,711654512695975969),(598,631419243840446821342454792354),(599,15503794216),(601,136896043286552),(604,114860054490514206059208712),(608,77078356138432273430364212),(613,95668719894569),(615,9298226489421435977940),(616,1117024664419893289),(617,846774589970489365),(620,1657386792527716400),(623,1657386791655301168),(624,9445818463005751959728),(625,106390084321065885277790281),(627,12987070831177366765599),(628,9408807868623033196694),(630,126457260597391),(631,9445818463006825767088),(632,631418941572179510276503748808),(639,76171477085541500147073056),(646,123709689569481),(647,631421964108125508378056581279),(649,8053940326),(651,8892371093253319286929),(652,42540387319448252842171766540045312200),(653,77078356138419628107120797),(660,77380144799411771899355281),(661,991272),(663,4237642504136405632161615868210908651648827436),(664,9150598493086072537208),(665,626472622134664608764942352572),(667,126458870366263),(668,8781690634857772212399),(671,9408852893621573304462),(674,462804790350056340991316879557594156417028),(677,123709622493389),(678,7379382258549992243241),(679,1013428127954141205),(681,1121520016971981000),(685,7969952819826344042629),(688,1661845856363642888),(689,65289927205919565825605684),(690,5172569111356562890287161360941080),(691,631419243471588515907886096532),(692,1884281),(708,19647258425753687946420244),(710,5192928283521914457916397912842393),(711,1121515618521759816),(712,16711942240),(714,15033368672),(715,136899398656024),(716,75263823593770421912314005),(717,2292167322926026110192649513467929),(720,1013428127953821748),(721,1878052727834763290),(722,42373828156925064511845639179637358656),(723,69521204589672051367919750),(724,1004404982089474194),(725,67103352950413652806238343),(740,2515281262251981731506388558430236),(741,77380661308244186030014624),(742,633902377621630835392587038910),(743,123709890871453),(745,41875225674211459761850737610986848392),(746,9445881522747591598132),(750,77380144799410672119767247),(751,4462664967283387007182228157538357),(756,1148554808674230324),(759,1121514519010205767),(760,9298167940976811319452),(762,2891897),(764,1878051627853062169),(767,5111721884058794651221616871342228),(769,279805581116707001826910928918),(773,2555846082063747991168796903096350),(775,77380144857960215316136109),(776,9408852907918982635677),(780,9408852905718483189919),(781,77380144655277887897870399),(782,65894390228328969214861460),(784,1004420928699408543),(787,9445881510652964077758),(789,631414407325475580490993082518),(790,9408979015306290323618),(796,1148557008704381143),(801,9445818456958974992544),(802,309501634506863773921598185480),(803,180757986115227590320183255062),(804,8296317644669966025715525330837525),(806,77380661366800327638548644),(810,631425893449107672498221351069),(815,981897982155620454),(816,1753143),(817,633902377621617325143594959038),(818,5192928279894140766804487936573492),(819,1153060607123234868),(823,131405062922374),(828,1711506409751666741),(830,684600474036781089),(831,1878109354898235477),(834,12986944727638216351775),(836,14227923028),(837,1139543212782469326),(838,633902377621590302995068231839),(839,500916415587222887709215670744273933254700),(841,9297870665461944557601),(843,631425893449107666999185752092),(844,77078356133924275756736700),(845,77078356133924275756736564),(846,1148555905367113890),(848,5172546821484606239793667619528825),(849,84628386424210550335725593),(850,13422764104),(851,1639378441399271468),(853,67705454271614328515248181),(856,1085491219885859022),(857,9408979012007084277922),(860,347126400220886065695536116505062239412276),(862,7674552683927042113669),(867,954848893110493205),(868,1121520016703365172),(870,1148557009375387855),(875,119997251173943606910558214),(876,29233155155864110894540176063082547909818365239321),(877,140204712902849),(878,1531305795311640661),(879,1144045712428351662),(883,631425893449107672498288910496),(910,1148557009912266936),(919,136355616063590),(931,933445177185341538358023028768),(946,1157562001888608368),(969,1769950938648330244),(970,1787965337157812228),(971,563000535318700052),(972,1751958533056086060),(973,1823994134176776196),(974,1842008532686258180),(976,229252201357332),(977,563009333223923732),(978,3514653),(979,3547445),(981,3350797),(982,3350799),(986,12987079838376621506589),(988,212945636025492529259076435972),(991,3449113),(993,3514649),(994,3547417),(995,13023815693936053395461),(996,262470492037476332793191841836),(997,3547421),(998,3383583),(999,3547423),(1000,12987016787981905371153),(1002,3252517),(1004,262474118335261271873208705030),(1008,1589797059492626440),(1009,3481897),(1011,3547433),(1012,14352044320389790793794),(1013,1783483730447679532),(1015,14905446628856040898589),(1017,1265580219130355732),(1018,563000534513197081),(1021,2150190453584585897409895756611588),(1022,29319845709414272392757277),(1026,3547447),(1028,307041168527758110209454997532),(1029,2990397),(1031,9408843892472384053320),(1032,11474167580812160262173),(1037,3547457),(1038,1787975236655292420),(1040,122416283436329225825755142),(1041,14942340130748496445506),(1044,1481746407060275248),(1045,3481929),(1046,3514697),(1049,1148538315798208669),(1050,14610298737421724516418),(1052,1148541614467260563),(1053,136903425777748),(1055,229254349103124),(1056,4612068860133533540381),(1058,2535581006945450569919611258986521),(1061,314470925933356883129001181216),(1063,1121515609998917656),(1064,1148548761762881695),(1065,9798992004),(1070,4612122911576070422557),(1071,684627416702812184),(1074,20771337609743357579739415999789916185),(1075,37480722203628425615786028),(1083,3481969),(1084,9408979012007084335266),(1087,309514328670750137590145556488),(1089,544971293066657824),(1090,7268526131177983385617),(1095,77380661308242536896782496),(1097,1117012568181407864),(1102,3136239255646682480669),(1104,725166961448943632),(1110,20106723552424035064771149813984206852),(1111,900799093062967305),(1113,139654620708967),(1118,279803768724182830155590606880),(1122,633902378469951348412146450456),(1126,631425893781113018884086317108),(1129,139654621610104),(1140,9408965504507206557855),(1150,1753209),(1167,15089819494550180372486),(1169,900806791725064255),(1173,1148557009912447198),(1174,118211795820692),(1176,633902377068084380947371524255),(1177,77380587521266241387331744),(1179,7933005276386017091719),(1180,5192925790412392166615818428465168),(1183,17047683126),(1184,10330505473188882989061),(1186,72845455256526777952116878),(1188,9150296695275450998807),(1189,9187491968584946090036),(1190,6491002499061430173371440797311001),(1191,76473782525628771802038429),(1192,1711473419906539573),(1193,9445881502405955821775),(1194,126456723087424),(1196,67),(1197,1445681871416770596),(1220,106389641527147772022104089),(1222,7047444454062500708488),(1223,16912449657),(1224,12101573072442572177416),(1226,3579051193653321211912),(1227,77380661294731187990306971),(1228,29319845686892426971840520),(1231,1116972980930379896),(1235,5192923322692747408753945948192913),(1249,77075441242078467832651828),(1256,3394583733124747919368),(1260,12987070831176628543513),(1270,10330361345906179227665),(1275,202326246514736),(1277,84627943648308485461057558),(1279,136353804124215),(1287,8523395679382079217814),(1288,11806208974138932191261),(1289,12101573072442572193800),(1290,34155733486817281222803473),(1291,106390084321065883868045337),(1294,1387155418501259289),(1295,9408812373322977894598),(1296,3383607),(1297,1265545583842869270),(1298,3416445),(1300,131401304367238),(1301,1153061708313116883),(1302,27808430126420914249924633),(1303,1148557008301646014),(1304,544759509646406076895413289100),(1306,1139547610023633044),(1308,9408812373322977501337),(1310,123709488275657),(1311,968391031362986036),(1312,626472622134718654160500687036),(1313,1148557009912430812),(1314,13577880060690088665136),(1315,869299742987010207),(1318,9150310206077084893214),(1319,3121473),(1320,1157494381789249600),(1321,1148557009912299708),(1322,1148557007965921332),(1326,9445881521097653362847),(1327,3416405),(1330,3514721),(1331,2892097),(1333,2629941),(1334,240188780772685947637688696852),(1336,229251731456020),(1338,4612100396326712680473),(1339,1013428127752511641),(1340,1139528917520589001),(1342,77378373727300121617735825),(1346,7933059331129169125523),(1348,61151627840759840220177419432091844640),(1350,1153060609002799292),(1351,77077913330979720786182196),(1353,7933005284632488460420),(1355,990910129816936500),(1357,7140101458947501073167453675315225),(1358,7969925795479465107591),(1360,1441256888481480736),(1362,1139528917520195737),(1364,3416373),(1367,2213847997219260776468),(1368,3394583751268568899604),(1369,68725181423645),(1370,7969952819276588228755),(1371,9297843613625530097688),(1372,1013428126947205273),(1377,544758907139085310978716827701),(1378,563000534983155732),(1379,563003283292266521),(1380,4612100382582011887636),(1382,7969952819276588228756),(1384,34154552751087973879250964),(1385,139652338729015),(1387,12986944728737727979552),(1388,8302025743298309906577),(1389,1121498015665127448),(1390,1139529467276443853),(1391,2398355985748044546068),(1392,65289410679057909577621637),(1394,869296994543485073),(1395,711652310518341665),(1396,10201587736),(1397,1153058408301273140),(1398,4685909887870908629023),(1399,3449161),(1400,2892105),(1402,14352044306644888641580),(1404,900803498021822473),(1405,14647012062339038109700),(1406,1139514621251829812),(1407,3449129),(1408,123314603042287727034376258),(1411,9408839391622005768371),(1412,4612122919274463854624),(1413,4612122918174146920480),(1414,1481734860644581396),(1415,14020088499304699371552),(1416,1139531116677685405),(1420,12987070831177568067609),(1422,1589824000480419869),(1426,12987016787981905764384),(1429,16107167856),(1430,1697925786579247149),(1432,279803768023161519357078847496),(1433,14228119636),(1434,279803768724151291762180300820),(1436,77378373727307818400473245),(1437,1261090910939324424),(1438,309514329408664931586663456788),(1440,77077212197062438848536726),(1443,13422813256),(1444,1950141653927010324),(1446,99136086609449551411879961),(1449,194069977014292),(1450,3579082728199984250900),(1451,12101573072442572193860),(1453,4612194975767178092576),(1454,1135024217307185224),(1455,34156139337732942207516704),(1456,13023910276128049774660),(1457,999917878962077875),(1458,309514328670786163637647212552),(1459,7379400274594278998037),(1461,4381532852077838083537249342062617),(1462,279803768023161519357078741012),(1464,8117414155484079988869),(1465,1139548159443697837),(1466,1265547233580154912),(1467,29319845655362828647956497),(1468,29319845686869884097691656),(1469,864776896871931929),(1471,9408807857625299656851),(1472,5132063720527172475002407752269997),(1475,27808430090378922017603604),(1476,154487558414356),(1477,10330424401798990340103),(1478,2629913),(1480,1153061709319880894),(1482,1013431976379195542),(1483,1080969473349263401),(1485,8052809881137044388154088483864581),(1486,12101424440460393521157),(1488,62870636653085369849487502),(1489,10330505474288394600455),(1490,77378373754327766762922036),(1492,990910679572750469),(1495,1753142),(1496,235299515310100),(1497,1445708812874547232),(1499,4564091872093458728512109260570781),(1501,4868332964281059952614886513688712),(1503,186926976696405),(1504,124258908332187),(1506,68010194893611054185111712),(1507,1661854653530554376),(1508,19647258394216945212899348),(1510,11806479192864883712025),(1511,15033172055),(1512,562996686692261908),(1513,22064667280066536146149396),(1514,10920801280799883444249),(1515,633902376256387097212742672436),(1516,702645110458204181),(1517,1531292598487195668),(1518,102765778919598051369156633),(1519,633902376256405123706014400657),(1520,1153058408905760952),(1521,10330361346456203501573),(1525,1535771458297954312),(1526,8523409190731657134287),(1527,1013430327178879174),(1529,869298643609600157),(1532,562996687027806233),(1533,633893309312739995191453434013),(1534,16710697014),(1535,348491517981192893463843736415967293112476),(1536,7933059319581075726472),(1539,4575283464424686731308),(1540,139654687866952),(1542,77380661380305078804144288),(1547,54504352009753514187713982967000145928),(1548,1040455769877504071),(1549,7969822190145161576581),(1550,9334881253798960111668),(1552,631422264347052794260856381492),(1553,11806425149670160670752),(1554,1022420481855488052),(1555,124257968619629),(1556,1153060609606951100),(1557,1153061708313092311),(1558,9335025395928627650612),(1559,968361341596360756),(1561,12101573059248096878609),(1562,8117535783463230349364),(1563,38385793119740276307656724),(1566,9408852906269715513494),(1573,9408852906269715611798),(1574,1080943079768596521),(1577,8855121781692070961176),(1578,9187446908949172985908),(1579,99136086609449551411879953),(1581,1148557008100139170),(1583,6494006103054195196039),(1584,8855337958878606925848),(1585,693321382779867144933582512148),(1586,869298640253255708),(1587,1139543209829343394),(1588,562996686222499865),(1590,732933046185684404675587416102),(1591,1134992872366907446),(1592,77077913299456171521073309),(1593,633900261816934025358023565432),(1595,138004548583588),(1598,9150454357554480742416),(1599,869296994542600208),(1602,9445881522746920779935),(1603,869299739899117598),(1604,12986944727088862855199),(1605,10330559504839942021139),(1607,9408956492909435781240),(1609,27808430045344575414018068),(1612,1148557007630377119),(1613,8117540287063797243956),(1615,1148557009912176828),(1616,9408812373322977894601),(1617,9150589481488032718968),(1619,19647073881740212246355976),(1620,9150553421901131186296),(1621,1387177410411536413),(1622,9408924951217557463185),(1623,5030515478852723785504544193970192),(1625,12987016787981905797152),(1626,983009019136208714960300400665),(1627,10330505466592283009046),(1628,869283249304879120),(1629,12987070831176964505632),(1630,990910129817329812),(1632,1531292599292960835),(1634,36558131129541748269041708643156959240),(1635,77380661164111953040498845),(1636,1148557009174143191),(1637,1040453574143418569),(1639,208915598762076),(1640,114859759342597481028755488),(1641,1711436584052072507),(1642,10330559509787811454981),(1645,9408979025201223557279),(1646,9298163434072474353694),(1647,9187347846801478811700),(1648,990910129817288852),(1649,1004420922859765790),(1650,12101424440460527869977),(1653,11806479192865621934111),(1654,1333088032240345093),(1656,990910129816248341),(1657,1040449725718405270),(1660,1697901044883308552),(1662,972895723387936791),(1663,972895730300821651),(1664,623989487689483388551901184148),(1665,11806208974137992618001),(1666,828760198508224564),(1667,72845418376549429549342860),(1668,8043748802220925706402),(1669,1711436583582441549),(1671,1589788262325731336),(1672,14905446628855839596585),(1673,29319919527915765965029384),(1674,19647332235236435579551764),(1675,631424382328659081766752018552),(1676,999917329072046230),(1677,279796514173050877211459133460),(1678,9335169515514481582200),(1679,9408924967160811716770),(1680,24181209923189713613799432),(1681,89464311009554755215458329),(1682,927837191354343567),(1683,29319845686869884097708052),(1684,67103352950441140932509842),(1685,9335174015816043831444),(1687,122408425186410819356295234),(1688,18740379517029239962648584),(1689,1121517267924459668),(1690,8228216240753963761694),(1693,14508622630536774728990728),(1694,14508622639543973983731720),(1695,2292152473992968654439164059787272),(1696,8855446076609772716231),(1698,279803767727882993844539785224),(1700,7647018130941633255795549609861128),(1704,8523368657784918950023),(1705,9187437921541865840692),(1706,7859209280796557885492),(1709,139101174472756),(1710,255035295425001063863829135382),(1711,972894630654926900),(1713,1080995317645164735),(1716,66498484090639526938181777),(1718,1148557009375371469),(1719,15053002578593220976646),(1720,186931204554819),(1721,4381532852078428455908801713012761),(1722,7674638256168252850309),(1724,1148538315999994054),(1725,11437274089914821238809),(1728,1153058408234418329),(1729,12987016787982040137801),(1730,12986944728737324933137),(1732,1387177409069359124),(1733,4503229787093308596941964618891398),(1734,1139547610023649464),(1736,9335178533710866424028),(1737,10330613570575056158737),(1741,163),(1742,77078356066364783855329440),(1743,1148554808674230456),(1744,4612122919271846379549),(1745,4464621025928227135520),(1746,1878069769794920477),(1748,65288783381669163501232261),(1749,65288783381671362860032133),(1750,69823657410009289765150852),(1754,7969822189595405721735),(1755,1661881594988331040),(1756,34156213124709237045723168),(1759,7969822190145161560199),(1762,8302007728900404772999),(1763,1139527816062410804),(1765,972895731307823254),(1766,1148557007496159389),(1767,9335174015816044126392),(1768,120960709206217),(1769,477902286077402023408285507729),(1770,9408965514402811355295),(1772,12101573059248096747537),(1773,1139547610023633084),(1775,1531276106215890964),(1777,990910679573217413),(1778,959370085729984564),(1780,10330613566177009647636),(1783,77380661294709194334920854),(1785,77380144799410672321093833),(1789,13577312605486161723409),(1790,1148536116774953113),(1791,4464440867097980248089),(1795,1387155418836803613),(1798,9445872493556225548445),(1800,1148557007965921437),(1801,1153058408234164276),(1802,9445881514501254660255),(1803,9335178530960543547549),(1804,1148557006153965730),(1805,1148557006959247517),(1806,29319661219451688064376857),(1807,1711436585461522509),(1808,972895731106570390),(1809,1121518367436087446),(1814,1148557009912316094),(1815,972894631594926228),(1816,9408879927867479834831),(1817,9408960992110882447510),(1818,1148548761762881691),(1820,12987079838376688607257),(1821,11806353092076256960529),(1822,77077323035185856701276317),(1823,1013428677710028948),(1824,999917878962176135),(1825,8191327264457945718919),(1827,11806353092075787255839),(1828,1121518367436087431),(1829,11363757346092111798297),(1830,8191322758108935348359),(1831,77078208492412194178457757),(1834,1387144422915022868),(1836,38387859393790403114426393),(1837,1130525566757953671),(1838,68010268680581851062206621),(1840,1531347583196438595),(1843,11806208974138932191257),(1845,990910679572783251),(1847,9335178530961348853917),(1849,1148524020670759033),(1850,9408852908469007302810),(1855,68010268680583500598075549),(1857,2695489),(1858,13577312605486631624745),(1861,65288783381669163299807284),(1862,11806353092076257116189),(1868,76473450412173454421926028),(1870,140204713058524),(1875,96718677692073663508422681),(1882,2150158270771006118226982751887364),(1885,9445881522747390787746),(1886,61151141008452736484956076237912571952),(1887,1711436584387518493),(1888,12986944728737324982289),(1889,1878069770264682541),(1890,131957436235919),(1891,1265580220472336404),(1892,38386973855492673059938324),(1893,34155733486834876428845064),(1894,12987079838376688607261),(1895,544953148775776276),(1896,10330469437794794242065),(1898,959350843269759108),(1899,9408852905719624155286),(1900,7464798320405253631385951361572881),(1902,15680061251816947761177),(1903,77379554481079565893968025),(1904,9482770506747238678720),(1905,968389374981496855),(1906,106390084321065883868069917),(1907,1531292599292960788),(1908,12986944727637813633041),(1909,999917328870719511),(1910,12987016787981436035104),(1913,1130524467044843668),(1915,77380144799411770892738717),(1917,4464548950739855573023),(1918,4612122914324513988633),(1919,77380661308244735987212448),(1921,1139534415213011092),(1922,5111721883152247919017174500581509),(1923,123314344747336099095494722),(1924,17047535737),(1925,8523368657784918974599),(1927,13577312601638340780073),(1928,71939609662750368669941926),(1929,1148538315932745878),(1930,4503234731298638596562915014361230),(1931,89471283784231328468238340),(1932,1747425245675167748),(1933,864795044049289269),(1936,16644751480),(1937,15436611648),(1938,2080894),(1939,2080889),(1940,2031830),(1941,1139534415213011140),(1942,1148555359034024095),(1943,37782510914157413711216669),(1944,999917878961578119),(1945,1040455223679312073),(1946,11363464594522804396052),(1947,36574175444404036694450207),(1949,10330469445491778330632),(1950,9408979012007554154658),(1951,977398225181523992),(1952,16710942774),(1953,9150292209824074612856),(1954,2039935),(1955,127),(1956,1657456611449118793),(1957,131956831289399),(1958,13577312605487772540976),(1959,262470492295739760873408970758),(1964,77078356012306740623409176),(1967,4503229787095005882048728666259588),(1971,8744770122914773704864),(1973,990909029500002437),(1974,8523395679382683246727),(1975,7969822190145161552008),(1976,10330316306611035054088),(1977,93695551328666361425813529),(1978,55617007907890002828402740),(1979,309519165997544756919495245870),(1980,9445881515601102069975),(1981,12101951365465422241817),(1982,140204713058492),(1983,1139534415213011077),(1985,15089914069593136472110),(1986,4612122914324849532953),(1987,8194885793540530675556662273974297),(1991,10920801280799883427865),(1992,4665489063924366819391797042790548),(1993,14647097636781151133702),(1994,1072075721021279122924192833544),(1995,29318738769638769777909768),(1996,65289853441461269392728214),(1997,131956831412336),(1998,69823768085953089964859545),(1999,314467902216666120478404116488),(2000,279803768724151286813908172808),(2001,117108525670534),(2002,1000352269719158943043914375200),(2003,552150577366989016877402161181),(2004,12101424440460393652249),(2005,68010268698602296885616785),(2006,2150098843603716459575852614696964),(2007,1639378441399312428),(2008,136902620020791),(2012,2576128492272046993798201755557932),(2014,990910679572783237),(2015,7859218300090709098629),(2016,12544200348022356475909),(2018,8781690634858912858247),(2019,1585388571379499040),(2020,1035942826683719814),(2022,10920981420936351916049),(2023,10330316308810393894920),(2024,16711745608),(2026,477898356109135971996419629198),(2028,1657456611448856617),(2030,11363487112520941248532),(2031,10920963413135516311560),(2033,59847953106111429574983815),(2034,14610330271413866733609),(2035,119688268305299409180672066),(2037,14610298723676822274079),(2039,11363433064927097757716),(2040,68010194893611054184792209),(2041,13577312604387119996969),(2042,14905446628856175190060),(2043,725165861937528862),(2045,1265562078530674713),(2049,7084410015748688412725),(2052,4464296731016297611281),(2053,9408960997608574746814),(2054,1148522919883980959),(2055,76473450380641657678979229),(2056,684593876228808725),(2057,36572699452641923228180500),(2060,77380661294707545067479190),(2061,725163654659670032),(2062,9150598476589773553692),(2064,53199193144132843315757192),(2066,626464157218677831915835392145),(2067,1013398437381013534),(2068,5608377720134768689176),(2069,77380661420845722727334087),(2070,1387177408666705940),(2071,9371648620262064889941),(2072,1878069767647240212),(2074,534855084593338399711531925639),(2075,1148538315999994006),(2078,9150287705672744869909),(2079,8264843990133075779605),(2080,5829873772402676318229),(2082,138553901154391),(2084,9150598491985956544632),(2085,9150598490336890331256),(2088,139654620708919),(2089,9445872497402972487837),(2090,2031703),(2091,9408979025201693687970),(2092,5756068781163868618805),(2093,1148541614467752086),(2094,1878069769794723865),(2095,1884247),(2098,34154847921516098097430545),(2099,534855084593248318369779728436),(2100,9408965499558397722799),(2101,77380587521266242058182813),(2106,42374254087526741196924571758930083988),(2107,8302025744948517314766),(2109,136902083600448),(2110,126458870620256),(2112,2150098845719631791801134525636612),(2113,16644038776),(2114,77380144799408472895103136),(2116,1878047778220187677),(2117,87),(2122,702645111263600673),(2123,309514329408746007925499306006),(2126,1153061709319626942),(2127,846777894948618292),(2130,62569327476838052316414088),(2132,126454038454296),(2133,1153060609606656157),(2134,1121466133787828278),(2135,623994323171112632275012427829),(2136,240188780329932567419241570324),(2137,77380439947315850935247001),(2141,1000352269977598010409617891360),(2142,1139523419156750481),(2143,279803768797938281253037219872),(2147,38385793119740276307787796),(2148,74959046177398833338679416),(2151,65289853518024663893180468),(2155,65287861012938631364616325),(2156,126454038192152),(2158,8486204891529061244949),(2159,72846562295392469364818062),(2160,17047683192),(2161,8486204919017993052181),(2162,136354877866039),(2165,8486186877130551762965),(2167,12987503185538090344480),(2168,138546787024920),(2169,29319845655362830996938769),(2170,279803768797938268057018507284),(2171,544953148775759880),(2172,4464440851152645595156),(2173,9408965504507206820030),(2177,1139534964834541732),(2178,14647012049144898576388),(2179,15975119076206586167301),(2180,38385793119739175319576596),(2181,1000352270494138392211066683424),(2183,5030582340612753309935096401281144),(2184,1062973770631782452),(2185,10367579129515149434912),(2187,119861063303365),(2188,66498963827611773672071321),(2189,75566055071188231870718099),(2191,2150175606465101724096830399414301),(2192,8265100695865148883040),(2196,1139531116745236676),(2200,9150485859658302169097),(2201,959348643239198744),(2206,86321663098932),(2207,139103053660317),(2208,1261089810957910024),(2209,67102725648525156399890567),(2211,77380661308242536427020448),(2213,8486204919017993150497),(2214,12986944719391476154397),(2215,139653412798519),(2217,4464621008333759127584),(2218,1000352269977598010409483690016),(2219,11806208965891655467037),(2220,11806425149670160539665),(2221,10201538584),(2222,67102725648525156399825031),(2223,1000352269977598010409147957277),(2224,77078356012306741026078748),(2225,15089733919008555704326),(2226,126454038781976),(2227,8117540287063797244057),(2228,3568292112821534100119627774984186879459794973),(2230,9408852905719624179910),(2232,1072075721021279122924192866312),(2233,1013431976379195590),(2234,9408979025201223631001),(2235,1261090910469521416),(2236,72846082666534654589804701),(2237,8117549295912521187534),(2238,10330559516384881221654),(2242,1711436583985127484),(2243,1139547610023682263),(2244,14942245541958624911366),(2249,138555176222816),(2252,1013430327178879111),(2253,1148536116775346377),(2254,84628386289094863456772113),(2255,9371905340287721914396),(2257,9371936899574268936264),(2260,11806208974137992667153),(2261,9371959419221404950654),(2263,12987070831176427577376),(2264,240188780329932554224498057238),(2265,17047535742),(2267,29319845686868234830249992),(2268,4462664967283202742408972254486662),(2269,7637744768020833730696),(2270,62569032400989367489888392),(2271,986407080079646870),(2272,279807697917532493240246542368),(2273,9408979012007419895970),(2274,96718677764131257546350633),(2275,17046683751),(2276,1076479072627450006),(2277,77379554490089513793355921),(2278,7647018130941633255795550213898265),(2280,477901681466873220910678278303),(2282,995397782834733202),(2283,1013430327178879126),(2284,75264524615086170844102863),(2285,77077212143019243320066193),(2286,116556286443604),(2287,626464763231352861892646871202),(2290,8523364151436311257238),(2292,1013431426018943109),(2293,17046495286),(2294,2576106207839370768051042945015828),(2295,77380144655275689210273949),(2296,381133865048022566926482073413704879431705),(2297,9408875425917187055816),(2298,972894631258988692),(2299,544988887400448032),(2300,999917329072046233),(2303,9445881521099935301838),(2304,1121518367436087494),(2310,75263823593770421912248452),(2311,544988887534764064),(2312,990910129816895621),(2313,544759509646406076895413239941),(2314,9187478468785342161058),(2315,12986944720490987782175),(2316,9408979020803647176866),(2317,995415378712182941),(2318,66498779337617298539855896),(2319,11806488200064608370720),(2320,8301958157964865118341),(2321,279794096136858633875023380488),(2322,96718234826097956214792221),(2324,121510330744989),(2325,9298276022415904407605),(2326,279807697917532493240246599711),(2327,16711860310),(2328,15385147559110341468186),(2329,9150598491986426708088),(2330,1139534415213011094),(2331,8265109703064537825376),(2334,66497856833787026402918545),(2335,139654688473160),(2336,9408852906269715611783),(2337,126457259556919),(2338,8302039254097997709509),(2339,1121517267924459716),(2340,77077544369090391585316996),(2342,5829855710173934837784),(2344,12885893184),(2345,2398355985198288732180),(2346,139103053717710),(2348,8052809881137044388154088483897365),(2349,37782510914143669815861273),(2350,983009018693486852242999001106),(2351,17047535670),(2352,136905304825968),(2353,139654688800880),(2355,999917878961758355),(2360,972895731307413637),(2361,65894390228328969214861465),(2362,7969952819276588228761),(2363,990910129816969349),(2364,7969952822025635733657),(2367,309510701524297859935246688276),(2369,972894631258988697),(2373,477897147109524877472645136524),(2376,111225861386503994410016809),(2381,16643981415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257427a84530839 0x187c27186370582 0x93c0b885f70c4a 0x15a44b1805512de) (w 0x15638b888914ca 0x218c7428faf0dc9 0x8d46b441718d7e 0x194235848e8417)) (q (w 0x1c1c02a421f89f2 0x3c4c23f885280ab 0xb0439282c12236 0x107633b80848713) (w 0x1b6202ac56900aa 0x3d3a229c3031fba 0x11ae6728dff09f2 0x15602d870700a9))) (q (q (w 0x1dbc12283b1013d 0x23ac6d588a6813f 0x308c8d481f5051e 0x1c5c559888b1036) (w 0x263c1cd85830e2a 0x180633b895c848b 0x1c1c4ab82450a55 0xa3c7ce8906848b)) (q (w 0x101c04f82450e0e 0x366c38a86390b06 0x14ac02a86150ad2 0x15431c8568848b) (w 0x233a376c98f0d23 0x13542e78199043e 0x227c29786d71eee 0xf6c7f5820105de)))) (q (q (q (w 0x46a44ac918507ca 0x20b443b840b1846 0x2cb440d87a7144a 0x222c4408889110e) (w 0xe6c18181c90e2e 0x220451289508333 0x185420287170332 0x1bb4122852b00aa)) (q (w 0x119c16d84ac8333 0x11ac1df8bf3075e 0x734453923117be 0x7fc09581310396) (w 0x180432d90f913f6 0x255c475876f047e 0x1c5446483712022 0x220455989671b36))) (q (q (w 0x2224416888b0f8a 0x1542b4852b0e2e 0x1c1c0cc86ed048a 0x72e348896e8333) (w 0x222c3d38a1d1191 0x255a16dc39b0e2e 0xb6c1b889070c32 0x14ac02a87150396)) (q (w 0x16c3838199048a 0xda4208405591fa 0x222c40d820922a6 0xf1a0ccc3030e2e) (w 0x44423d80dd0dfa 0x424475808b201a 0x3d3454486bf042a 0x283c57e895d0a06))))) (q (q (q (q (w 0x241c67181490a1e 0x1d144b18ed90332 0x299438f80071b36 0xc0c44388771112) (w 0x1c1c02a852b0e2e 0x22e02a81b90ad2 0xf5c57a81710eb5 0x5c6181841122ae)) (q (w 0xa246bc84550581 0x66623b8585080e 0x154003808b24a1 0x1a9c40583aa8117) (w 0x1ba437284b50576 0xf5c1bb875b0d7e 0x72e1818c230822 0x91631d85af0a65))) (q (q (w 0x3f347c784d90a15 0xacc15b82bb107a 0x235448886d9196a 0x1f9c3e283031326) (w 0xbec611888710ee 0xaee38b888b1036 0x3bb412f8c8923e1 0x39321b4c20305b7)) (q (w 0x221d7c8531526 0xf941af40098106 0x206c20883d706ee 0x2d9a041c7171116) (w 0x20c3058ddf0cee 0x16bc89f863b1ae2 0x1b44372869f0e82 0x42428184fb0d7e)))) (q (q (q (w 0x10441c583d71512 0x157c3a28c231dda 0xc0c20285690116 0x220452f888b1036) (w 0x299444388771fb2 0x1c7c29587171112 0xafc23982c08107 0xf1492488530b3e)) (q (w 0x143c6178b111386 0xbec18b81e706e6 0x1c54202808303cf 0x22c02a852b1b36) (w 0x26492840838ad2 0x912041c5690106 0x454c444838b14ca 0x91638a82fb0e2e))) (q (q (w 0x80c33b8da312e9 0x129412290291212 0x20c2fb862906fa 0x22c02a852b0e8a) (w 0x40fc2a440838ad2 0x1a7c3a085af227e 0x42435f86d10dca 0x21dc4408a5f0e3e)) (q (w 0x308c1c58405110e 0x206c181841107ae 0xaea122c7171116 0x277c314837d0962) (w 0xaec0f382448577 0x14ac6cd8715080a 0x20c02a85690116 0x22c04c897a8117)))))) (q (q (q (q (q (w 0x20e4c785690106 0x22e64483e51eed 0xb5c14884d31bbd 0x1c1c045860b054a) (w 0x135c3ab86f70e5a 0x47dc1c583d70bee 0x2c3c61184110c76 0xc0c2af874516b6)) (q (w 0x299444587e71036 0x333c52f8cc11112 0x1c5c4408a2519a6 0x1a8462f408b8b76) (w 0x53c03b80b700ba 0x331c00488531526 0x110c0c48ae51ba6 0x229c36e83bb185e))) (q (q (w 0x321c48388eb010a 0x1d14101820f0432 0x23240fa80551b36 0x40410188ca8013) (w 0x25d40cc88a880bb 0x22c8fb85030a12 0x15438a80070f1a 0x20c2dd87290a56)) (q (w 0x1c1c46480778ad2 0x15145c5841c810b 0x3354667854901da 0x14043e28a5f144a) (w 0x222c440850309f6 0x2144ac871723ee 0x20c2dd852b00ee 0x133432640778ad2)))) (q (q (q (w 0x112435f82550bd6 0x140c17e8f4d05b2 0x2574287818b09c6 0x241c088867f0886) (w 0x334c47588a700f6 0xc0c10a8209043a 0x16ec3948d9b0e8a 0x255c51280070cd6)) (q (w 0x299443b8707000e 0x220444488870fce 0x1c3c687171116 0x1ca429580550e2a) (w 0x1ee03b85690106 0x297c33e800912ad 0x1dc03d87171102 0x483a004c7070106))) (q (q (w 0x82467140778b76 0x1dc383800712ae 0x338a03bc5f70e8a 0x17d431d88c90406) (w 0x2403b85bb0bee 0x1c1c3a280550106 0xebc2cf8e408013 0x106203bcd9b10a6)) (q (w 0x25416f40098012 0x6e4316856880f7 0x31bc91288ea8107 0x47543688e34810b) (w 0x185417381bd23d2 0xb02045c09d0006 0x62637a872517da 0xecc369898d0eb5))))) (q (q (q (q (w 0x185403f809d0116 0x48840c481151072 0xdbc300408b8b06 0x221c3f3882d10ee) (w 0x1c5438b888b1112 0x22c45385690a56 0x101c0e480551b36 0x242c186150ad2)) (q (w 0x204c51284968117 0x21639488eb010a 0x20c04282390115 0x24295800712ae) (w 0x33e2042cd9b00aa 0x229c02f87170a0e 0x1024220817712ba 0x1fc453408b8222))) (q (q (w 0x16ac0bb821110a6 0x2f4444580e71036 0x22c63788eb0e2e 0x29dc116814908ce) (w 0x1ca404289071572 0x14ac6cd89570106 0x160c41c80070c2a 0x1b9a041c0550012)) (q (w 0x23a406140858c5a 0x20e38380828117 0x10441bb82b70ff5 0x2f547c78cd51916) (w 0x27cc4db820109fe 0x1f1440d871521e2 0x101438b888b0fce 0xe7c7f540c38606)))) (q (q (q (w 0x80465a8c230822 0x30c0a181998606 0x222c3e2881b12ce 0x74413441bd8e2e) (w 0x8460de895483cf 0x14ac38a857f09a1 0x223c16042458012 0x255c3b7826986c2)) (q (w 0x1544ac91f3037a 0x195404186150a56 0x45b20dec2450012 0x185437a8725176e) (w 0x206c43b81ca856f 0x80438b888b110e 0x72e29590f1130a 0x60e30a90370305))) (q (q (w 0x27b44558e611f55 0x1f1452f81430332 0x1c5c44588811036 0x255409489670c2a) (w 0x1dbc15b81cb0306 0x195412281bd0762 0x185429580551b36 0x60e0cd80830012)) (q (w 0x48f20dec1991191 0x1d5c2a48e730b5e 0x3b5c45386f5132e 0x44f487c847f03fe) (w 0xeec3b7861501ce 0xe2426281c68397 0x91630a85cf1c7a 0x1854368847b0769))))))) (q (q (q (q (q (q (w 0x2a424c852c856f 0xadc2e782451c7a 0x72430a895d0396 0xe1a054c3bb0ede) (w 0x450415441cb9ce6 0x4a44ae88a700e2 0x2a409489ed0396 0x6f44ab876f1192)) (q (w 0x206c3e28a5f12de 0x256438b888b1102 0x259c04186150a56 0x240c1862d0392) (w 0xb02054cd9b00aa 0x15fc72e8f330512 0x18540c180a90397 0x253406140a98012))) (q (q (w 0x222c40d89590606 0x3d480940c38e2e 0x30c0c1c8ed12ea 0x2402a852b0286) (w 0x6640c140c38106 0x25644b380c30286 0x1c5c44587c51036 0x404a061c52b0106)) (q (w 0x23244ae88eb17b2 0x60e05480830a56 0x206c5fc88ef0331 0x2f7438b888b0f8a) (w 0x1c5c4408a5f12de 0xec4042876f0286 0x14ac6cd81830afe 0x2a44b380830012)))) (q (q (q (w 0x50e1c59152810b 0x1114016802b069e 0xbbc263849b0096 0x143416089570ca2) (w 0x1dbc5b18c3d0a7a 0x11dc1668f330512 0x2140c1857f0762 0x1546cd81c90152)) (q (w 0x20c00486150a56 0x2dc1d982e68057 0x18ac0f880a50172 0x3f14429402d8c2a) (w 0xb4806874d078a 0x1ae4429402d985e 0x30bc094814f2282 0x173c23d8572810b))) (q (q (w 0xb630a802d0c96 0xadc2e791cb0581 0xdbc4538085005a 0x3e3c13982550cb6) (w 0x255c1b9830317aa 0x1f9c3e286150e2a 0x21dc444882d1116 0x1542b48717110e)) (q (w 0xac48386111b36 0x232429580710012 0x37ec63f402d8106 0x1d6439382f10d7e) (w 0xeec6438f2d198e 0x241c4ae802d0ede 0xac30a80550e8a 0x2438b888710ee))))) (q (q (q (q (w 0x15a400486150396 0x2f645ed896e8057 0x15a46cd862d11d6 0x1c5c4408a5f0056) (w 0xae38380090106 0x6f2016d13d213d 0x230411388c307c2 0xf5c51788e10742)) (q (w 0x232c1818c230822 0x206c4ac81f511b2 0x21638b888b0f8a 0x502054c7610ba9) (w 0x60e4ac855f0422 0xd4c13d841112f9 0x1e4c3db80a90306 0x57c0b080d7008a))) (q (q (w 0x8f46368b9715f2 0x33543f3881b12b2 0x222c3e281f5010a 0xc0c13e40a98e2e) (w 0x3b407a87b911da 0x1c487c815f21c6 0x1f1466a87e712b2 0x30c4ae87171116)) (q (w 0x7d42af80a90e0e 0x24041802b010a 0x1f62054c52b00aa 0xa040a084110542) (w 0x114335855f12ae 0x4cc20890268187 0x1f6c3db80c306a6 0x35c02291890f26)))) (q (q (q (w 0x2be44fb815f02c2 0x206c11e8c6d172e 0x1f140fa8cd50fce 0x255c6378c22808b) (w 0x1c1c38b888b1036 0x214054862d008a 0x256401581f51b36 0x1c5c44388771116)) (q (w 0x11629580090106 0x1bac1698027085d 0xe5414b82991866 0x314c44f8c610b8e) (w 0x2be446780e11182 0x2a638388ea810b 0x2be4042816101ea 0x21dc022823f048e))) (q (q (w 0x1f143f38a25105a 0x222c4408889110e 0x2402a87450e2e 0xac0fa80830a56) (w 0x2433b85688013 0x435a004c70712d6 0xeec016402b8292 0x1c140048960805b)) (q (w 0x8c7e040098e0e 0x1b94685846c8047 0x1161818ff309b2 0x13e424784dd1d09) (w 0x46bc0ed405580e2 0x1e7420788348107 0x3b3c03080eb0f2a 0x222c3e2806702be)))))) (q (q (q (q (q (w 0x222453284e704be 0x16fc65940858e2e 0x139c75a80848187 0x222c3e2806704be) (w 0x1c5c4448a650186 0x244af40858406 0x33248e486b28013 0x35e24e86a68187)) (q (w 0x1a62004c7070011 0x1fc16740e18132 0x2b94157885304da 0x2e45a08b7f17e6) (w 0x5241fd81f1016e 0x1f4c78b40f58456 0x4de676813702aa 0x110a0a0c303083d))) (q (q (w 0x255a0aac6230316 0x2bd478c418387ba 0x1ab4051829e8317 0x6f60328f4e8333) (w 0x240e5c6730ad1 0x8ae1c987308423 0x3df426086cf15f9 0x46240968de8848b)) (q (w 0x76a123c9590f36 0x46bc75a426d87b6 0x222c3e28cb7242e 0x2224532820309ce) (w 0x80c4458071220e 0x1ce4006906684fb 0x362be8a970232 0x119c2438b3b1a31)))) (q (q (q (w 0x1d603a80808503 0x14d453c837d23bd 0xb02040c5791b36 0x35b436692190ba2) (w 0x414080248513 0x15040af90f71a92 0x222c3e282110a6a 0xe02000c889105a)) (q (w 0x2eea012cd9b0ede 0x2b1c47542818476 0x4574240429f92c6 0x7f487742a189da) (w 0x1d8c4838ebb11d6 0x258c4b78c991b9a 0x49546f142a99b36 0x14d42be84071c62))) (q (q (w 0xaee22f8ef2856f 0x342215fc2b50105 0x156c0c68a93156a 0xb366cd919b0af2) (w 0xafa14fc29f1191 0xf9440d8a2514ca 0x222c440888907b6 0xe6c10487171df6)) (q (w 0x259c4ae8957120e 0x86c61142bf92b2 0xb3e4b589570736 0x101c16bc11724e1) (w 0x15a4108857d05b3 0x255c10d91cc85cf 0x232415483538a06 0x299429a896b12ba))))) (q (q (q (q (w 0x1c5c38382a99112 0x14ac1088ccb05ce 0x3bca1afc4190ad2 0x2fcc47491db0366) (w 0x229c08e809d08b6 0x2dfc223821910a6 0x3ea48e68f6d044a 0x140c1678907190e)) (q (w 0x2574464829f010a 0x256429a874512d6 0x206c1af871506e2 0x984444882d1116) (w 0xb9c38b888710ee 0x8442b48ccb0a56 0x21620c87071b36 0x21208ec2e722b5))) (q (q (w 0x50c54440858396 0x140c1818dc7062e 0xadc46e83732052 0x2143a290f10e3e) (w 0x21dc4448a650422 0x1c542958717110e 0x2e2c07880008287 0x1f1440d821b21f2)) (q (w 0x14ac03887171116 0x371c5bd91cc8003 0x44c089850a06 0x50c0a983730552) (w 0x84429a8f490ad2 0x221c43b8959010a 0x3c638a852b0e2e 0x27f44c2800112dd)))) (q (q (q (w 0x844078828921e2 0x3c66cd8959010a 0x15bc4d781291ab9 0xadc5528923061e) (w 0x257429a8dfd0afa 0x366c14489b30606 0x206c43b81708287 0x86c445888711e6)) (q (w 0xdcc46787171b8e 0x1c7c14489b30286 0x26c44ae89b712ea 0x14ac108871501e2) (w 0x35d2078cd9b010a 0x263a0a1c34f160e 0x3c66cd80f118b6 0xa7e2bc8e410121))) (q (q (w 0x214108853501e2 0x111c5ab805a81e3 0x8448fc838508ce 0x456c38b8889105a) (w 0x25aa02dc6a5010a 0x6cc84f42a986a6 0x47c484814f0886 0x2dec1018575186a)) (q (w 0x473423388a9088e 0x140c5a6836f1322 0x1c415480011302 0xdcc4ac82110a6a) (w 0x20b444587e702a6 0x1c5c44388771112 0x1a946cd87150a56 0x1c5c443887704c2)))))))) (q (q (q (q (q (q (q (w 0x50a000c08500b6 0x214c05d826f0856 0x47c0a7814d2452 0x30d44838c870776) (w 0x7d410188eb0aea 0x276423388a7088e 0x2d341b78991239a 0x1d1438a896b0a06)) (q (w 0x1f9c03882110a6a 0x2224532882d1116 0x14ac38b888710ee 0x3c402d87071b36) (w 0x72c35280850002 0x16e29a829e8003 0x220c20883e50721 0x485c24f88231a22))) (q (q (w 0x222c40d84e719d6 0x1c5c4448a65235e 0x84402d800081e3 0x4cc7e74001810a) (w 0x6000841880b7 0x222c3e2854f02b9 0x37fc03884470e2e 0x416c094852b023a)) (q (w 0x844000917308ce 0x4766cd8878810b 0x451e80850d49 0x7f47ac40018422) (w 0x50e56e8210810b 0x53e6cd8763032d 0x230c4658f3711b9 0x445c67041cb91aa)))) (q (q (q (w 0x1c1c15f8962853f 0x3e6418681448553 0xad40ed41458afa 0xf6c40d8a2514ca) (w 0x222c440888907ca 0x76e1cd87171df6 0x76e0ed8da111d9 0x14d42be81191c5d)) (q (w 0x23fc0738e548233 0x26042d78aa50aae 0x14d46d1863b140e 0x222c3d380010bee) (w 0x15f438b888914ca 0x2a9447642b58422 0xade10481fd130a 0x40466e8aa5061d))) (q (q (w 0x8443a282b5056e 0x260215ac0010c52 0x25646d1891501e2 0x1c5c443887704c2) (w 0x4a0c47640f18906 0xc3a15bc20903fa 0x3c415b81012506 0x8443a2857d056a)) (q (w 0x187c16086290bee 0xad629580010c4a 0x541c584c91c2d 0x260445688ff0e3e) (w 0x19c0798a07122a 0x256410890f91b46 0x21dc130888b0f8a 0x562418717110e))))) (q (q (q (q (w 0x5202ec21b00b9 0xad40e5805d01e2 0x17dc10885350e8a 0x187c16086290c2a) (w 0x5629580010c4a 0x39c50385e3053d 0x17487c8da301e2 0x1d1400a81190396)) (q (w 0x18a430a85f70422 0x4312861f0582 0x53c50340158a56 0x42fb82111b46) (w 0x48a488c40f1802a 0x53c66e81fd1206 0x72e312861f0e8a 0x72c47080851185))) (q (q (w 0x4314821101e2 0x446447f4085802a 0x18ec6d088dd0b5e 0x187c2fb82111b46) (w 0x222453280010c4a 0x459a078c0850e2e 0x431285352452 0x45ea0e5c2110afa)) (q (w 0x23fc28186370b5e 0x170c6c18914856b 0x72c15a42b783fa 0x189410885350afa) (w 0x21407882b70c3e 0x18a438b888914ca 0xcda042c0010bee 0x40b428182fd0d1e)))) (q (q (q (w 0x216042915a81e3 0x3cc5038dcd11fd 0xad610890f91b46 0x83c10191610d25) (w 0xad60a98211056a 0xe2c0e18bc10b51 0x3c4489865b067a 0x14d414f81570216)) (q (w 0x32e431b84470a06 0x368c4c880a52452 0x245445188e50a06 0x361415a827d158e) (w 0x21dc130808500e2 0x221c3d3882d14ca 0x256444588811112 0x18a42fb82110e2e))) (q (q (w 0x4312861f0582 0x21600a852b0906 0x3c608f83bb07e1 0x214085c11922b5) (w 0x4312861f0582 0x1a4c6d141578422 0x16bc14f41c3940e 0x9f687c863b01ce)) (q (w 0x187c31285f70422 0x1c5c4448a650002 0x30d215ac52b02ae 0xad410188e52452) (w 0x222453281c31632 0x12940ab8717222e 0x84400a80850232 0x187c16086290bee)))))) (q (q (q (q (q (w 0x263a00ac0010c4a 0x189430f82c11ada 0x21600a82110002 0x16bc258911903b5) (w 0x17dc4448a650c76 0x1c5c4408a250cf2 0x187c16080151ada 0x55e10880010c4a)) (q (w 0x70e1cd8d111105 0x70c48481571195 0x1fa441188630546 0x1b8425886290cf2) (w 0x187c16080151ada 0x28944ac82110c4a 0x16cc31f84f71102 0x1c5c4448a650c76))) (q (q (w 0x21400085f70a56 0x15f48b380a882af 0x16bc6d082110a6a 0x1c5c4448a650c76) (w 0xee2054c0010bee 0x31404a854d0576 0x29404ac0d10092 0x227c19183a90476)) (q (w 0x16bc0ab80a91182 0x18ec6d084f50a0a 0x18a42fb82110c7e 0x4312861f0582) (w 0x222453280150906 0x2a6042852b0e2e 0x28c41538d251289 0x2942f28113079e)))) (q (q (q (w 0x82445488ed0a46 0x7d41608ec103fa 0x404939830e81a3 0x34616085f701a2) (w 0x34606882fb1195 0x23ac388867311f5 0x13dc213410183fa 0x67419a86370b46)) (q (w 0x23942e190310426 0x14d42be92790202 0x12c431485f70422 0x4312861f0582) (w 0x289444587a70dc2 0x1c5c4448a651102 0x252080c0150a56 0xc8c1d480a50bca))) (q (q (w 0x7f444f88c10a46 0x34408088c31d82 0x299404280a903ea 0x17dc3a287171112) (w 0x14ac24186290c2a 0x187c16080151ada 0x256410880010c4a 0x189430f82c10216)) (q (w 0x484a042c2110002 0x1794024807b0a9a 0x148c19183a9014a 0x80c02e88a311ca) (w 0x54c16081f5041e 0x22245328d8504fa 0x1d1400a80850e2e 0x187c31285f70422))))) (q (q (q (q (w 0x14ac24180010c52 0x279c55288f8802b 0x278a03dc39b0732 0x25ec03d8c2302da) (w 0x46438b888b1036 0x844312861f0582 0x430a80150a56 0xc4276857080f7)) (q (w 0x90491b85a500e6 0x45c08991210be2 0xdbc7178555116a 0x53c0b689e3222e) (w 0x120c29a8715080a 0x20b444587e70afa 0x1c5c44388771112 0x844312861f0582))) (q (q (w 0x430a80150a56 0x7ec2b288f88063 0x15f4018897b00f6 0x8442a0855f11aa) (w 0x18a430a80151222 0x187447c40318002 0x84487c80e701e6 0xc4312861f0582)) (q (w 0x430a80150a56 0x216099896280f7 0x18a448880e702ba 0x179414f861500e2) (w 0x84403d81f711f2 0x2444312861f0582 0x1c5c44587c50c52 0x185400a852b0062)))) (q (q (q (w 0x1874160407b8002 0x2444042815e812b 0x222c3e280710c52 0x5429580310e2e) (w 0x22d2042c0010c2a 0x7fc4bd88f901e2 0x2140fa820103ee 0x54488803100f6)) (q (w 0xb0431486150422 0x5600086250c3e 0xc64708a79119d 0x84429a8143136d) (w 0x4312861f0582 0x72c8ad407b802a 0x15f4257807a810b 0x187c16082110062))) (q (q (w 0x1ee00a80010c4a 0x15a403d86290551 0x15a425780010c2a 0x2a634188ce80f7) (w 0x3efc7b5856b0ba5 0xc40a7819e81a3 0x189430f82c10422 0x1a92078c0150002)) (q (w 0x3444294101802a 0x404228808f1802 0x15f41188365028a 0x187c16086150422) (w 0x456c39480010c4a 0x26da03dc07b01e2 0xb0429a809715ba 0x5400086250c3e))))))) (q (q (q (q (q (q (w 0x23ca068c2110afa 0xb042fb92831b42 0x5400086250c3e 0x344078c2110afa) (w 0x204a068c211012e 0x21409288c1020a 0x232c1cd88cf14f2 0x5403d80d10062)) (q (w 0x4312861f0582 0x5405440318422 0x67a018c0d10062 0x844018814f002a) (w 0xc404b80f08063 0x2422018d15b0422 0x1ee18788ed03fa 0x34d40fe927911e5))) (q (q (w 0x15f400a85350e8a 0x4312861f0582 0x28476a40858422 0x11e42b582df02ee) (w 0x12ac046851d0936 0x15f4042845124ea 0x187c16086290422 0x2160fa80010c4a)) (q (w 0x372c24d804b10a5 0x14741668a85061a 0x15e4228889f1182 0x230c467820703fa) (w 0x18a41088031010a 0x4312861f0582 0x17c481a4031802a 0x155408f91331526)))) (q (q (q (w 0x29e42288e2f1abe 0x4644678579147e 0x185410885350062 0x4312861f0582) (w 0x15a2018cd9b002a 0x39c767812919e6 0x299431d85af0aba 0xc42fb87171112)) (q (w 0x187c16084510af2 0x40410880010c4a 0x46e428e9034810b 0x11442f282cd159a) (w 0x34d447288a30af2 0x1d1410782190406 0x189430f82c10c52 0x84401880851b36))) (q (q (w 0x185420c80150002 0x5678480018002 0x2342018d02f1395 0x44b840418082) (w 0x2362819290810b 0x1814319829d1e0d 0x18d414e849e8143 0x123a054c5fb09fa)) (q (w 0x2322068c489037a 0x3c64b6897122ea 0x20643df8a651535 0x42ac1be4101902a) (w 0x415c3ae81058e3e 0x1efc07c81608217 0x204c40a910514be 0x20d418a90bb089e))))) (q (q (q (q (w 0x3ec10d92531046 0x2aa412d833a81f3 0x104c5e48813220a 0x20d418a87c91f06) (w 0x86c07d84fb1602 0x28c80680be824b 0x3d2a0a1cd9b013a 0x1c348a741458cea)) (q (w 0x28320abd25f029f 0x25b42d7870d1d3a 0x5de5118de882db 0x25aa085cd9b0215) (w 0x323a0cec9ef0e22 0x67e6cd92191ada 0x6f68988eeb1a41 0x6f20e1c19f20a1))) (q (q (w 0x328c449851708f6 0x33120dec9b51622 0x26d445d91310a0a 0x76e0cf88b28397) (w 0x27c20e1c1c312d9 0x25b40fdc711092a 0x415c35a837c840f 0x366c4e582139486)) (q (w 0x28243b281048463 0x4166cd92150e52 0x9062818b610c7d 0x119c4308b491b95) (w 0x90628182410c7e 0xa0c81b8e21222d 0x96e29a85551bc6 0x14d40838f0b10a5)))) (q (q (q (w 0x415c30f868a820f 0x9f66cd86cd1486 0xdf400986bb2005 0x290c82b8a530eba) (w 0x4e13e8d9b0cea 0x41640918dd10b4d 0xa76064820684fb 0x237c14fc1132439)) (q (w 0xaa692c8d148547 0xaa40958b9b2209 0x1efc5329217106a 0xe6c75388151032) (w 0x2b34449412b8436 0x345c650818d221e 0xaa66cd85350af2 0x93a15ad1f30849))) (q (q (w 0xaee8ee82b78e22 0x11c16980eb02f5 0x2f540b086eb09be 0x2bfc3df88771426) (w 0x205440b8aa915de 0x488c61190bf1026 0x1c41cd83030a06 0x19c840417b8436)) (q (w 0x13dc30387c52362 0x86c13687c910c2 0x19e09583db07ca 0x4392136c25710fd) (w 0xbc50242bf8ce6 0x26d44fc899d02f6 0x22429a855f0546 0xa8e39489c71202)))))) (q (q (q (q (q (w 0x95c03386811335 0x86c03890f516ca 0xb3415a89b8859b 0xe6c7a3858912ce) (w 0x17dc2bd821b0cea 0x1c43f98160856b 0x34cc07382b51216 0x366c10d9215248e)) (q (w 0x1c41368066856b 0x27044c589a9121a 0x18849234067856a 0x42ba136cd9b242a) (w 0x262c4d4817b0d02 0x54c39485bb1382 0x19c2d785b304da 0x170c2df85b30546))) (q (q (w 0x1a1c2d7829d0b76 0x16ec2e185b30546 0x238a033c5af053a 0xdf47a3817ba33e) (w 0x48549238d3308ba 0xa8c03382bb1b36 0x1ca42dd85c30b66 0x2182033c29d0b5e)) (q (w 0x43d431f826d9f2a 0x26d4181850300e2 0x86c0cf8081140a 0x282c2fb90e10103) (w 0xa8e14e85af00ce 0x86c85f86731409 0x3a6450242b5936a 0xfc4073855121ea)))) (q (q (q (w 0x3ea215dc223014a 0x172425b84bd1052 0x18c42fe86070606 0x16bc90c8081140a) (w 0x282c4ce89f9053a 0x332c4da854100ce 0xb366cd89f10546 0xb3e181850315d9)) (q (w 0x22ea166c2cd21c1 0x4094670869f110a 0x28142878fa3129e 0x18bc20292190e3e) (w 0x14d47b68ccb136a 0x45c441742d39b36 0x140c67084471f52 0x86c5028fa30606))) (q (q (w 0xe2c15d42df80e2 0xb0406d82b51b5a 0xb7c10d81cb0a2e 0x26d429a8f6d1622) (w 0x6f206dcd9b1996 0x18142e484b1096e 0xb7c06d85fb0c62 0x245c7b682d3141a)) (q (w 0xa8c66589b5059a 0x27e414e85af13e2 0x14d42a0821b133a 0x36e48080671416) (w 0x2f640d87c50179 0x16bc2fb80811165 0x36c14e80671416 0x33844178f7a837b))))) (q (q (q (q (w 0xc0c17480e71f2a 0x48640408a050c62 0x19c505821b0b5e 0x2066cd829d00e2) (w 0x72e18185031095 0x26d40de80811165 0x2812040c03301b6 0x1f0c33988191846)) (q (w 0x86c4da807102c2 0x33ca06dc0f30732 0x36c65e85790bbe 0x36e0cd853502a6) (w 0x26d417481db1409 0x3cc06d89f10066 0x282c14e85af0102 0xe2c1c1408180ce))) (q (q (w 0x20643398a051846 0x318c3e087c310ee 0x3ec10d862f136a 0x2044e389f10cee) (w 0x16bc14e80671416 0x36e6cd851a8103 0x219a040d29b0101 0x3fbc3758e850d86)) (q (w 0x204c40b8aa910ee 0xe6418185031846 0x70c50241bd842a 0xcc4da899d037a) (w 0x27c45058aa51202 0x39c08385c10b6a 0x3cfc90e8de31202 0x157c4e38535154a)))) (q (q (q (w 0x19c505829d0b5e 0x215a0e1c08111be 0xe5c1c68333006a 0x150485f863f0716) (w 0x70c2a189b50a06 0x282c14e808111be 0x18a4287403580ce 0x924142885283b7)) (q (w 0x2940df828f030e 0x14e2052c149046a 0xb2478a847b0daa 0x2e40528ca31126) (w 0x2c440a49025055a 0x3e52052cd9b0cb6 0x192448f882f00ca 0x82401a86071e0e))) (q (q (w 0x11bc45d80a5122e 0x10142d780e70a86 0x19c505899d13f2 0x16f4480808111be) (w 0x140c14e81c30606 0xe0a01aca05136a 0x18fc1c5885b10ee 0x2814281862f217e)) (q (w 0x21dc7ee807c837f 0xc0c40988171552 0x10441f28f8280fb 0x181c783807d1846) (w 0x27e42d78209037e 0xc0c2dc85b1133a 0xa8e5058a050a06 0x2d041db8b73055d))))))))) (q (q (q (q (q (q (q (q (w 0xad66cd871f0a1e 0x2834050860500f9 0x10142d785f7056a 0x282c4ce89f90c5e) (w 0x16f448085b90b62 0x18a415a407d940a 0x3f8c14390530f16 0x2947a1847f00e6)) (q (w 0x1f40df821d1176 0xa8c48b82210292 0x16bc4da8503006a 0x282c14e862f080a) (w 0x240404088df00ce 0x366c50281c30b7a 0x9c201ac9f1026a 0x5b4505407d8796))) (q (q (w 0xd694d803500ce 0x4c040cf4713e9 0x39c85888d7154a 0x101490a8d330bee) (w 0x2866cd85030cea 0x16f447d810b0101 0x26bc0508081a3ba 0x19c4f9829d0b5e)) (q (w 0x28601a867513de 0x16bc0508dd10101 0xd433a806713e6 0x272a040c0350d02) (w 0x34cc59980a18216 0x2ccc01840a581ce 0x34cc4e480a50026 0x19c20285af01ce)))) (q (q (q (w 0x37444db40a5806a 0x34cc08988e105d2 0x468a0b6ca071392 0x414085817b05d2) (w 0x1c240cd80a11a66 0x2d72050c5af02da 0x491c2e085b5037a 0x268450389c91206)) (q (w 0x26e2082c0a10b5e 0x16d492381bd08ae 0xc44d28a090b82 0x4c38485af120a) (w 0x16bc05280a1020a 0xd4033829d080a 0x150415b40678102 0x16bc08591c68143))) (q (q (w 0x492050c7090142 0x13ec07c83e507b6 0x94c0098168814b 0x19c2a085bd0142) (w 0x20401a84050b5e 0x9f201ac0350d02 0x14d42bd8d331bc6 0x6d44ee40678cea)) (q (w 0x1df46f985528103 0x491207cc6b10143 0x48542ca81058c26 0xef2092cd9b248e) (w 0x193c28689530a32 0x5a63b381ad0c2a 0x26f42c087091396 0x1a0433a812523ba))))) (q (q (q (q (w 0x5b63b38efe824b 0x49601a85af0249 0x20633a87090101 0x16bc040810b13d1) (w 0x5ee1e582628103 0xdb2040c0350101 0x31da0dacd8d080a 0x42ac25f893300fa)) (q (w 0x3b7c16092210d6a 0x36340da82392166 0x16043b9906b230e 0x1f62d780810192) (w 0x2067688b8d1a05 0xb020dac0350b21 0x229a0dec5150a42 0x20646490110102))) (q (q (w 0x20438490eb218d 0x1a1c2a981bd189a 0x1604328839b0cea 0x3b744dc40818c2e) (w 0x3624343827b0fee 0x282407d830312e2 0x89c04089f511c6 0x2062c086751c9e)) (q (w 0x235c48980fb2211 0xe6c33a81bf8e12 0x80456841c38102 0x94e07d891b1412) (w 0x5a62c0867502d1 0xe6c0b4825311c5 0x16bc34081c30102 0x49401a807d2326)))) (q (q (q (w 0x16040b64081836a 0x20411c8f452366 0x2060da86750b5e 0xc6c8d9839b037d) (w 0x284160851f015e 0x160433a80b50efa 0x46ac29385528143 0x2aa44099159117e)) (q (w 0x28244718651143a 0xe6c7278617044e 0x25c2057c0a10b02 0x246c07d82010b12) (w 0x3d14057816911c6 0x214a050c39b0142 0x23c57089371ede 0x52c0878852811f))) (q (q (w 0x65403c817d02fe 0x28411c836b011e 0x464c0da85810102 0xd42d7812500fa) (w 0x464c009849080f3 0x16bc4ee88f90b8e 0x183a03ec675080a 0x1c8c15786df0622)) (q (w 0xd6c6c88f1b064a 0x2d416086af0a3e 0x461c3b980130cea 0x476407c40819b36) (w 0x1d9c30a81690c9e 0xdf4248408f8b02 0x491c33a89dd08ba 0x2866cd89bd242a)))))) (q (q (q (q (q (w 0x2be90a8105248d 0x28433a8709137e 0x2bc4e540b59b36 0x366c050808f016a) (w 0x464c2e383468143 0x19d420285af0102 0x431c7a0408180fa 0x23ec86e83030732)) (q (w 0x19d4040870913de 0x1f404786752366 0x1e405080c90b5e 0x214a03cc0350b5e) (w 0x3ef40fc8e6b2332 0x16bc38489f117da 0x27944e385770a6a 0x155a03ec03500f2))) (q (q (w 0x1f450692411f46 0x271c2bb85350b5e 0x1f601a807913ca 0x420a040c45d1b89) (w 0x3bdc16040a180f2 0x2be11382ed0ed6 0x366c05ac55f028d 0x1ac7ef804481f3)) (q (w 0x2b644da807100aa 0x26744fc91591176 0x1f8c2db839b0cd6 0x22643fb88771056) (w 0x47141ef83d90f4e 0x282c7258aa91026 0x49c4b68a0501f2 0x1f42d78611015e)))) (q (q (q (w 0xd44f2861511be 0x81c03c80a1141a 0x2d4506404580f2 0x1e401a89e50142) (w 0x16244b640559b36 0xca402a8a0b0736 0x1f407d8045122e 0x102a022c07911be)) (q (w 0x39bc5058d8914d6 0x7ac1eb80e7035e 0x13b415085ab1cb6 0x281418383311f92) (w 0xb0445d851f1ece 0x2f148eb850d2096 0x185c55c81490ca2 0x366c11c8583080a))) (q (q (w 0x2834384872e80ab 0x438203ec61500d7 0x8e403e86530ed6 0x1854870407d8b06) (w 0x279403e8044815f 0x2d603c85af006a 0x2792082c6f51cdd 0x2be03c8035015e)) (q (w 0x101c7a1828f1b51 0x3eac82591f32332 0x4962c182390ca2 0x21c014812f1461) (w 0x39c4f8817f080e 0xa3c4b68d890e22 0x22ec8d488131552 0x3674505839b024a))))) (q (q (q (q (w 0x10140508a0d1072 0x194405a8055122e 0x1142c18239015e 0x16bc01a807913ca) (w 0x245a022c079040e 0x185430b8a0d2212 0x240446f80f30732 0x2be70389c6810f)) (q (w 0x155a05acd9b1e79 0x30dc4b641478bbe 0x15dc0a3905a82d3 0x5b62e389c70a6a) (w 0x28450680b51416 0xd44f285af010e 0x21e03c80451202 0xa0a05acd9b2385))) (q (q (w 0x171c4e3905b1752 0x28450680b51416 0x11448080870b06 0x16bc01a807913ca) (w 0x41ec3ba8e0c806b 0xd42d7924700ce 0x182410190f4808b 0x21e388895680f3)) (q (w 0x2862768fc9019d 0x22da05ac30b2041 0x1a7c4d381a90e12 0x414c112874307ee) (w 0x1dd433a85af0786 0x1c4447540cf9b36 0x19d47cd80cf11f6 0x6a63868bfc819f)))) (q (q (q (w 0x1e40b1c1631225 0x33c59581a900f3 0x33e07d85bd0cea 0x2b203cc079168d) (w 0x1a04022907b019e 0x1162022c0c9006a 0x37c02280ad8cea 0x188403c8b2a808b)) (q (w 0x485433a85af1ba2 0x16bc69980e7248e 0x1a0433a91651b36 0x1e6064867520fa) (w 0x33e4f985bb137d 0x23420d4c6750e12 0xe9479a41af956e 0x1e40d480de836b))) (q (q (w 0x42c0094045808a 0x19c1624013930e 0x1e62d78a091c22 0x37e9238e0d00cd) (w 0x3e5a085cd9b0425 0x2b944d3893907ae 0x366c1e188bf0476 0x6a410c848c8353)) (q (w 0x9ec4fa41a980e2 0xa9c15689710352 0x42c01889b920a6 0x366c33a85af0d0e) (w 0x1e406f823101f6 0x29442d786810026 0x4e06480350e52 0x238c70880670081))))))) (q (q (q (q (q (q (w 0xd42d780131196 0x491c30f84248027 0x80c1204041a42a 0xdf448d8a091372) (w 0x15ec6e8845d0c42 0x491c22392150bee 0x1a046cd8d3301ce 0xadc06740678b5e)) (q (w 0x238a033c67500ce 0x4c03381af0082 0x16446cd80450b5e 0x9fa020d0830027) (w 0x29440cb4027804e 0x260c0208045941a 0x366c3948013006a 0x1047088a0c80cf))) (q (q (w 0x19c4e385bd1202 0xd44c189e50b5e 0x8ec91e40678026 0x49dc4804079877e) (w 0x282c2dd89c70b86 0x16bc00989e500ce 0x214c8a18d1881bf 0xfec5bf82251952)) (q (w 0x3dc19c41a98c52 0x2aa4013c27f004e 0x250403487bd1a42 0x1ef412e8a70835f) (w 0x458c557815b074a 0x6bc13f8d2100c6 0x80c505899d0266 0x1f5c40f89e5122e)))) (q (q (q (w 0x181c411849f0fd2 0x140c48b899d13f2 0x75a0d7c9e5140a 0x1c942d680b30302) (w 0x135464788930502 0x458c670849f08ba 0x17c03180e7063a 0x364c0af815b1176)) (q (w 0x18fc43087c50f9e 0x24044ce89f9035e 0x4cc10189c70a6a 0x28142818483122e) (w 0x2244da40b393ca 0x16fc2d780b30113 0x6a446f896d0b66 0x24040208a0d01be))) (q (q (w 0x282c2dd89c70b86 0xd44c189e500ce 0x6a2059c48b0026 0x207c01340dfa4ee) (w 0x181c3de87e91552 0x4cc8d88cb71a42 0x245c4b6820300e2 0x26744fc850301be)) (q (w 0x271c0448a05138e 0x16fc01a89830b5e 0x16ec2e189010b66 0x237c059802f1416) (w 0x27940338041141a 0x144b640138026 0x18343099076804f 0x155c7208fa28083))))) (q (q (q (q (w 0x2e72033c5770a6a 0x5b448040898896 0x260c0138a0b0b5e 0x1ba2059c013006a) (w 0xc1428381ff0ac2 0x20ac60b416d80e2 0x5843e081af8fc6 0x141c0b681ff0d7e)) (q (w 0x18620b6c071060a 0x31f45fd41bf86e2 0x30ac0c786d306e2 0x22ec825853b1cea) (w 0x366c30a8e3d0ede 0x196c0df891702da 0x15dc4e380fb024e 0x8fc1d88653136a))) (q (q (w 0x438430a876f0166 0x237c2d78a05040e 0x2ce00980351306 0x155c0a381231ebd) (w 0x48e6cd85351bc6 0x2cc0a3c4a9024d 0x19642e3901c831f 0x28f42bf8525138e)) (q (w 0x1e0c0138a0b0b5e 0x1042bb81228387 0x171c4e385770bba 0x9c50585af1202) (w 0x260c05981c30f06 0x47ba091c013006a 0x34f20ebcd9b06e2 0x1f2413b82f5220a)))) (q (q (q (w 0x22424784691fce 0x2aa441581b5205a 0x7fc63187bd0f82 0x13d445d81d7122e) (w 0x27e42d791790a52 0x237c07d8071133a 0x190c4e385c50b6e 0x282c3c18123047e)) (q (w 0x70c4da818f004e 0x4c01a89830166 0x48c30a88b28247 0x2cc339801313e2) (w 0x23c33a81568167 0x4e00985af0166 0x16f44808e1121c1 0x25b438680448167))) (q (q (w 0x282c01a8983138e 0x2cc50540459b36 0x1142d780351306 0xa0c710404593ca) (w 0x240429a829e8167 0x1142dd85c3138e 0x54c2d7855f13ca 0x41c09340458026)) (q (w 0x171c4e38583022e 0x260c00980371416 0x14d490e8045006a 0x16bc2af85c7138e) (w 0x4c01b8a0b02a6 0x45e02280351306 0x48e2c187830325 0x41420abc2d111a5)))))) (q (q (q (q (q (w 0x25b40918127013e 0x4c02281171202 0x12ca022c0351306 0x21e0b28153010e) (w 0x4e01a8013008a 0xd622580691329 0x2de2022cc7120a1 0x26d445d91310a0a)) (q (w 0xe4c1d287ea80d3 0x466c0c6921a822f 0x48e6cd85790552 0x3bb43208c890149) (w 0x45347dc40a58436 0x21841588e8d0c76 0x1f0c3e28aa91032 0x6361cc821b0f7a))) (q (q (w 0x282c31d85f70511 0x1ef43e2903110c2 0x67a0c7cd9b0026 0xb5432041938bce) (w 0x289440c88610c76 0x67e3de87c30f8a 0x4ac41a81d324b9 0x18ec8d7868509ce)) (q (w 0x271a095c21b033e 0x48c87041c39562 0x74e76489168247 0xcc0ebcb351369) (w 0x4c480820f01e6 0x281410389e511be 0x75c67889988427 0x8c64da850300e2)))) (q (q (q (w 0x1e40f28f6d21c9 0x366c1b88431148e 0x32a405b8fd512da 0x245c45d843f0852) (w 0x8c40fa82030432 0x237c00983c30bce 0x366c103853513ca 0x12e440e8fe480f3)) (q (w 0x1f9c5128aef1f1e 0x215c42c83930666 0x266458580f710c2 0x1c44fc81d7164a) (w 0x29f20f2c9b50a06 0x245c45d823186e2 0x1e140f282030432 0x81c00980791416))) (q (q (w 0x27941098541140a 0x187203ccd9b11be 0x34647898c8f0c4a 0x119c3e28cb70252) (w 0x2c9476580e710c2 0x26d4038801303ae 0xdc40d9843083cb 0x48a405d81ef0856)) (q (w 0x22ec1fd862901be 0x7d41018219122e 0x279446f807903ca 0x366c1098a05040e) (w 0x17e44e340798066 0x26c3e581a281bf 0x15243d580d9108e 0x19040308b010f72))))) (q (q (q (q (w 0x45f40b08eed0f6a 0x37c3de885719aa 0x3ec50a81e10746 0x26744e3870d041e) (w 0x1862af801313f2 0x4c0308b1d1d99 0x1ef41b44061938e 0x26e07d883f163a)) (q (w 0x3663de885705b5 0x283464c809b122d 0x4c5598a0b00c2 0x2794502899d13f2) (w 0x2e848e84061938e 0xdc405d85110856 0xf0c11d88931946 0x22ec85e8d9b1622))) (q (q (w 0x28540eb81d30137 0x281400989c701f6 0x1e4030890113ca 0x37e46f82071306) (w 0x27ec5a68cfd0c6d 0x140c3de882710ae 0x26d42cf81a3907e 0x80c48b809b0367)) (q (w 0x271c07d8a1501be 0x24044f28a050026 0x81c4c1807900c2 0x3ec0d9409b91be) (w 0x237c4e382070026 0x366c11840df93ca 0x245c1018ec88367 0x283404d87850366)))) (q (q (q (w 0x271c07d8a151176 0x24044f28a050026 0x81c4c1807900c2 0xf0c070409b91be) (w 0x214433b8ec48367 0xdc42188dd30856 0x366c31483fb0476 0x80c2fc80d883a7)) (q (w 0xe2c06f81d3122e 0x26c0d98a0b1dfa 0x285445d80611202 0x260c03c89c701f6) (w 0x237c4ce89f90026 0x186502820713ca 0x75c038826d1311 0x1e6181821b136a))) (q (q (w 0x81c50280610066 0x26e00988df13ca 0xc9a06cc3990879 0x7c406980a305d6) (w 0x2ec28884f3214a 0x88c4498ca31a12 0x17c85e8b111b36 0x2e248be81610252)) (q (w 0x285445d8079080a 0x86c06c890101f6 0x282c1038013140a 0x237c04d89c71f0a) (w 0x114a03cc9e500c2 0x218440d87c50f4e 0x3ec03c8917014a 0x2814030809b138e)))))))) (q (q (q (w 0x237c4ce89f90026 0xf02030c20713ca 0x245c4c1822f06e2 0x28345058e39031a) (w 0x1f140c7903110c2 0x1a403881610f7a 0x26744fc8013136a 0x27941078061040e)) (q (w 0xcc6cd88df01e6 0x80c8f640799202 0x403c0c98917141a 0x46bc213409b9b36) (w 0x289443081b50e5a 0x18143de87c51552 0x1c41f781610bf6 0x2ee0098ac4814b))) (q (q (w 0x18403c8c7121c1 0xdc421d40d39b36 0x283468f876d077e 0x294191823b0bee) (w 0x245c101806907de 0x26d404d8a0b01a6 0x279446f899d0026 0x1e403086e1040e)) (q (w 0x1a64c180331b36 0x64c27b80a91419 0x20644308a0b0c82 0x5843e187c5033e) (w 0x4c4da807107de 0xcc10d899d13f2 0x81c4f288df00d2 0x34c07900c2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114521721),(2,139103321989175),(3,12953264180),(4,140203840405625),(5,5172628524015820398903995317010484),(6,77682818931132251730288692),(7,119860593524871),(8,631416521322206814367086944308),(9,118205553811509),(10,15436800121),(11,20937876514619370264251867280196182036),(12,1012734087004457316413960527890),(13,3657476037803109027561572628811873437356277766),(14,42374030941390697243467870422810296372),(15,1315075283132653581),(17,841888690619293825156612694021),(18,5172583969359257645684273605705780),(19,1139547060267655288),(21,65289927075298133866061957),(22,869295893689450548),(23,16644972664),(24,9371900838335818244189),(25,136353737678968),(26,3579051196402100281349),(27,1139534415212847257),(28,954875284611965077),(29,1008893188419747873),(30,8338811121961370976389),(32,1013432526470570197),(33,9961593105865477586959),(34,5030634333791433795600751069691959),(36,7674638256168252833927),(39,1130506872912248884),(40,113262516691087),(41,113260906021007),(42,41210631956251816601006778975812853813),(43,5192928283519848188376467065110690),(44,1117009819066105908),(45,10330424396301230874632),(46,552186244368318229646720376857),(48,74962256262186913649066037),(51,8302034753247283683485),(52,614085967264506337570423480340),(53,139654621700216),(58,80274080735272),(59,41210611678793975062071442022304202884),(60,614085967264506339771594768437),(61,864778000343506977),(62,614091105568206141053098729592),(64,68010047315153765571010695),(65,479138343962291096286975437379767795712031),(66,118205956694070),(67,16711360576),(68,12101446962307156615173),(69,347129557320011837441339113889681342857350),(70,911162256478240731553243602985),(71,1148554809278431447),(72,968391031362994228),(73,7379346223155702169641),(74,8043748807169063231636),(75,14295834777),(76,77078356093388580575674561),(79,77077876478043213882990745),(80,569512871704780454913102643334),(84,3568292112821534112499934936021202642653323305),(85,41210530509533317509903960959219826808),(86,16711352344),(87,93096438650216102452699165),(88,515044717463179285298995593348),(89,614083549412853627751976960120),(90,52896408282395678191190056),(93,7932662967623253139476),(94,589390163151597349977310011418315700977670),(95,4503165401215386987793049950797956),(97,77078356066362584764530838),(99,633901772974213054942915207252),(100,2039848),(101,65288783404191010264350866),(102,16174882856),(103,9298194957618987671645),(104,54500497985454437562986660933270839314),(107,1639378441399296044),(109,9408979020803177259165),(110,9408807866973765755033),(112,631425893449080645402697932988),(113,116010960257179),(114,15436079158),(116,168797668190788820784223236571619326476292),(120,76472491019308599129587736),(122,2843671721107785660755054336393647245722067089),(124,1148557008301645981),(128,794789545334485120562950823961),(129,1157562001888428096),(130,9335115474518312190109),(131,69823436044575705507471492),(132,631421964366411451708906930366),(133,1148557009912299735),(134,117107988783156),(136,86321931657268),(138,84122639835188),(139,14610384314609596538926),(140,968391031631585332),(141,86321663090740),(142,1148557008301646037),(143,117108525670452),(144,117107988668468),(145,74962293115141568198844536),(146,23295447943656903824530911037484311415520061988905),(147,16644882552),(149,3925101313739088707826740191277312349703446546),(151,1080984321119551632),(154,136352931709030),(155,6003756667390728781437967131664405),(156,1148550411231813822),(160,96718234826095207435722777),(161,631416521322206814367288270989),(162,136905304703031),(163,136355616063528),(167,17047535671),(170,631415614701629079690111230004),(171,614087781022179674580810145912),(172,1130498624762978356),(177,15436333086),(178,16711688345),(180,614056647307832725481239871508),(181,139653413044252),(182,4685796201496140673228734061510673),(183,314474552489378214395135647773),(184,33618106124972089155614883517547491786545221074973),(187,240180014953576495066407682068),(189,1139505824017817640),(193,35187996393496),(194,1139547610023633080),(196,77078282306412835560415436),(197,262462935697606835859867607044),(200,138555177050236),(201,631425893744305111775782871160),(202,1121514518138265747),(203,77380661434342776573010082),(204,72844901921765708371566737),(206,16108011632),(207,695760084589329389408634708000),(209,294039690314230025435130198736076844245012),(212,5172628532178283493266767247081592),(213,9408979012007084236953),(214,1148554810285105371),(215,8620613410834464142582690921914376),(219,5172628535200708790346518279487608),(220,138548733771828),(221,16711843924),(222,123709689569425),(223,5172628535200671829279634685861929),(224,117108256604214),(225,614082336981621136289920426004),(226,972895730904850567),(229,2576145825246059586588930526748704),(232,103915459944500),(236,227806659595640129534912806932),(237,631421964108125504529765884063),(238,136349642842136),(239,631407152220891777286089515060),(243,801735851965055028),(244,9187478466036428816584),(252,557138912105542943020329926758),(253,136347495358504),(258,1008893187613794337),(259,16643981352),(261,66498484090637877402304657),(262,9150287705672744706081),(264,17114497145),(267,9408807865324162769049),(271,12101573062546967306247),(277,1711436584052023349),(281,77380144799407923139190943),(290,9408979020803176939572),(291,8215069165220513699564082417418244),(292,6789117975588439728263),(293,1315111018065862660),(294,381133200089176659812239535760146604113924),(295,1135023660840230966),(296,2031743),(301,631424381553900335370895302776),(303,12987016787981033013279),(304,1657456617690325089),(306,6936777502618954014772),(307,11073388584),(308,633902377437149885506078302368),(309,11611185204),(310,874005314735618278940332957704),(311,11074052148),(321,9150553418602596302968),(322,6789108968389319204997),(325,9445881522748464488607),(326,126455045472297),(327,1116998273119723561),(333,101716705206406),(338,311992928758686608703401328670),(341,2081016),(343,102266259734690),(345,1657386790648520749),(346,2843689418449504105100989838118677271163412630),(348,631422264937465707556729274528),(350,954848889419833398),(351,136355616063543),(352,14631420108),(355,623994323171292798251346698293),(357,262466260059102798556430442500),(359,38387564173814435047350303),(363,972895731307454597),(364,8523395679932775047321),(366,240182432915918712263783161878),(368,633902377326338797979305238685),(369,105014568730665),(372,279805582297348167637781389332),(375,711654513232584737),(377,11806488200064071442464),(381,1008893188150665249),(388,77076142173315623119388712),(392,1085469776657268881),(393,106114751766568),(395,1008892088639037473),(396,1148554809277882420),(399,132504104607784),(400,72846082373759442560811048),(405,12550823988),(406,12013690932),(407,9335070438522575577141),(415,103916265431092),(416,139653413060638),(417,139654688079896),(418,103916265185332),(420,846777896962129972),(421,846777896961998900),(422,828760198978109492),(423,846774597487591476),(424,846777896022474804),(428,106115287646248),(430,136902151184436),(433,136901614051380),(435,76473708644065888665796663),(438,864792843481686057),(439,911223011752837728389030027281),(440,1116994422614433833),(441,1116998273120534569),(446,140202699579596),(452,42373828151974513280492233900371918980),(470,7231862353554964619397),(473,851275997957562420),(475,1139514621251829917),(477,106115556941876),(478,77380661420850671200747726),(482,828757449729155124),(484,139100905775156),(486,18135842793220184280825864),(488,5192928280498898716417394667126837),(489,5172638442649035714316601402818702),(490,9335020892328060756020),(499,9335137989766125912128),(505,9335065929424986906758),(506,1148524020670759074),(512,105565935476894),(513,77380439947316950917095584),(515,8523395679932774555780),(523,38085258954455229361668140),(529,9408979012003527122996),(534,77380661308244735986737297),(537,138002468020357),(539,5192928275057367460082360132042792),(540,14362280022),(544,4381522934052627903213456376086673),(545,5172564143275981133106339327909940),(546,950348591616016516),(550,9445881522748329812125),(556,15436283928),(560,77380661366792629110907041),(561,968391028141760564),(562,4612100396326914007069),(568,999917329072046103),(570,633902378470289150823752196309),(578,89463204195910830438817830),(581,1974312),(585,106390084249001693230407705),(586,1892392),(588,66497856775238581174181940),(591,15053020595190753755202),(593,1646632),(595,932334193106534532),(599,15503794216),(601,136896043286552),(613,95668719894569),(615,9298226489421435977940),(616,1117024664419893289),(624,9445818463005751959728),(625,106390084321065885277790281),(628,9408807868623033196694),(630,126457260597391),(631,9445818463006825767088),(632,631418941572179510276503748808),(649,8053940326),(664,9150598493086072537208),(667,126458870366263),(671,9408852893621573304462),(677,123709622493389),(678,7379382258549992243241),(681,1121520016971981000),(689,65289927205919565825605684),(691,631419243471588515907886096532),(708,19647258425753687946420244),(710,5192928283521914457916397912842393),(711,1121515618521759816),(712,16711942240),(714,15033368672),(715,136899398656024),(716,75263823593770421912314005),(717,2292167322926026110192649513467929),(720,1013428127953821748),(723,69521204589672051367919750),(741,77380661308244186030014624),(742,633902377621630835392587038910),(743,123709890871453),(756,1148554808674230324),(759,1121514519010205767),(767,5111721884058794651221616871342228),(769,279805581116707001826910928918),(780,9408852905718483189919),(781,77380144655277887897870399),(784,1004420928699408543),(787,9445881510652964077758),(789,631414407325475580490993082518),(796,1148557008704381143),(801,9445818456958974992544),(802,309501634506863773921598185480),(803,180757986115227590320183255062),(815,981897982155620454),(816,1753143),(817,633902377621617325143594959038),(818,5192928279894140766804487936573492),(819,1153060607123234868),(823,131405062922374),(830,684600474036781089),(834,12986944727638216351775),(836,14227923028),(838,633902377621590302995068231839),(843,631425893449107666999185752092),(845,77078356133924275756736564),(846,1148555905367113890),(849,84628386424210550335725593),(850,13422764104),(853,67705454271614328515248181),(862,7674552683927042113669),(867,954848893110493205),(868,1121520016703365172),(876,29233155155864110894540176063082547909818365239321),(877,140204712902849),(883,631425893449107672498288910496),(910,1148557009912266936),(931,933445177185341538358023028768),(970,1787965337157812228),(971,563000535318700052),(972,1751958533056086060),(973,1823994134176776196),(976,229252201357332),(977,563009333223923732),(978,3514653),(979,3547445),(982,3350799),(986,12987079838376621506589),(994,3547417),(995,13023815693936053395461),(996,262470492037476332793191841836),(998,3383583),(1000,12987016787981905371153),(1002,3252517),(1008,1589797059492626440),(1009,3481897),(1011,3547433),(1013,1783483730447679532),(1015,14905446628856040898589),(1018,563000534513197081),(1022,29319845709414272392757277),(1026,3547447),(1028,307041168527758110209454997532),(1031,9408843892472384053320),(1032,11474167580812160262173),(1037,3547457),(1040,122416283436329225825755142),(1041,14942340130748496445506),(1045,3481929),(1046,3514697),(1049,1148538315798208669),(1052,1148541614467260563),(1053,136903425777748),(1055,229254349103124),(1056,4612068860133533540381),(1058,2535581006945450569919611258986521),(1063,1121515609998917656),(1065,9798992004),(1070,4612122911576070422557),(1071,684627416702812184),(1074,20771337609743357579739415999789916185),(1083,3481969),(1095,77380661308242536896782496),(1097,1117012568181407864),(1102,3136239255646682480669),(1104,725166961448943632),(1111,900799093062967305),(1113,139654620708967),(1118,279803768724182830155590606880),(1122,633902378469951348412146450456),(1126,631425893781113018884086317108),(1140,9408965504507206557855),(1150,1753209),(1167,15089819494550180372486),(1169,900806791725064255),(1173,1148557009912447198),(1174,118211795820692),(1176,633902377068084380947371524255),(1183,17047683126),(1188,9150296695275450998807),(1189,9187491968584946090036),(1193,9445881502405955821775),(1196,67),(1197,1445681871416770596),(1220,106389641527147772022104089),(1223,16912449657),(1224,12101573072442572177416),(1228,29319845686892426971840520),(1231,1116972980930379896),(1249,77075441242078467832651828),(1256,3394583733124747919368),(1277,84627943648308485461057558),(1279,136353804124215),(1288,11806208974138932191261),(1290,34155733486817281222803473),(1291,106390084321065883868045337),(1295,9408812373322977894598),(1296,3383607),(1298,3416445),(1300,131401304367238),(1301,1153061708313116883),(1302,27808430126420914249924633),(1304,544759509646406076895413289100),(1306,1139547610023633044),(1308,9408812373322977501337),(1310,123709488275657),(1312,626472622134718654160500687036),(1313,1148557009912430812),(1314,13577880060690088665136),(1315,869299742987010207),(1318,9150310206077084893214),(1319,3121473),(1320,1157494381789249600),(1322,1148557007965921332),(1326,9445881521097653362847),(1327,3416405),(1330,3514721),(1331,2892097),(1334,240188780772685947637688696852),(1338,4612100396326712680473),(1340,1139528917520589001),(1348,61151627840759840220177419432091844640),(1350,1153060609002799292),(1351,77077913330979720786182196),(1355,990910129816936500),(1358,7969925795479465107591),(1360,1441256888481480736),(1364,3416373),(1369,68725181423645),(1372,1013428126947205273),(1377,544758907139085310978716827701),(1378,563000534983155732),(1380,4612100382582011887636),(1384,34154552751087973879250964),(1385,139652338729015),(1387,12986944728737727979552),(1389,1121498015665127448),(1391,2398355985748044546068),(1394,869296994543485073),(1395,711652310518341665),(1396,10201587736),(1397,1153058408301273140),(1399,3449161),(1400,2892105),(1405,14647012062339038109700),(1406,1139514621251829812),(1407,3449129),(1412,4612122919274463854624),(1413,4612122918174146920480),(1414,1481734860644581396),(1416,1139531116677685405),(1422,1589824000480419869),(1426,12987016787981905764384),(1432,279803768023161519357078847496),(1436,77378373727307818400473245),(1438,309514329408664931586663456788),(1440,77077212197062438848536726),(1446,99136086609449551411879961),(1449,194069977014292),(1450,3579082728199984250900),(1453,4612194975767178092576),(1455,34156139337732942207516704),(1457,999917878962077875),(1461,4381532852077838083537249342062617),(1462,279803768023161519357078741012),(1464,8117414155484079988869),(1466,1265547233580154912),(1467,29319845655362828647956497),(1468,29319845686869884097691656),(1469,864776896871931929),(1472,5132063720527172475002407752269997),(1475,27808430090378922017603604),(1476,154487558414356),(1477,10330424401798990340103),(1478,2629913),(1480,1153061709319880894),(1482,1013431976379195542),(1483,1080969473349263401),(1488,62870636653085369849487502),(1489,10330505474288394600455),(1490,77378373754327766762922036),(1495,1753142),(1496,235299515310100),(1497,1445708812874547232),(1501,4868332964281059952614886513688712),(1503,186926976696405),(1507,1661854653530554376),(1510,11806479192864883712025),(1511,15033172055),(1513,22064667280066536146149396),(1515,633902376256387097212742672436),(1516,702645110458204181),(1520,1153058408905760952),(1521,10330361346456203501573),(1525,1535771458297954312),(1526,8523409190731657134287),(1527,1013430327178879174),(1529,869298643609600157),(1534,16710697014),(1535,348491517981192893463843736415967293112476),(1539,4575283464424686731308),(1540,139654687866952),(1542,77380661380305078804144288),(1547,54504352009753514187713982967000145928),(1548,1040455769877504071),(1549,7969822190145161576581),(1550,9334881253798960111668),(1552,631422264347052794260856381492),(1553,11806425149670160670752),(1554,1022420481855488052),(1555,124257968619629),(1556,1153060609606951100),(1558,9335025395928627650612),(1559,968361341596360756),(1562,8117535783463230349364),(1573,9408852906269715611798),(1578,9187446908949172985908),(1579,99136086609449551411879953),(1585,693321382779867144933582512148),(1586,869298640253255708),(1587,1139543209829343394),(1588,562996686222499865),(1592,77077913299456171521073309),(1593,633900261816934025358023565432),(1602,9445881522746920779935),(1607,9408956492909435781240),(1609,27808430045344575414018068),(1612,1148557007630377119),(1613,8117540287063797243956),(1615,1148557009912176828),(1619,19647073881740212246355976),(1620,9150553421901131186296),(1621,1387177410411536413),(1622,9408924951217557463185),(1623,5030515478852723785504544193970192),(1627,10330505466592283009046),(1628,869283249304879120),(1629,12987070831176964505632),(1635,77380661164111953040498845),(1640,114859759342597481028755488),(1641,1711436584052072507),(1642,10330559509787811454981),(1645,9408979025201223557279),(1647,9187347846801478811700),(1653,11806479192865621934111),(1663,972895730300821651),(1664,623989487689483388551901184148),(1666,828760198508224564),(1667,72845418376549429549342860),(1671,1589788262325731336),(1673,29319919527915765965029384),(1677,279796514173050877211459133460),(1678,9335169515514481582200),(1679,9408924967160811716770),(1680,24181209923189713613799432),(1681,89464311009554755215458329),(1683,29319845686869884097708052),(1684,67103352950441140932509842),(1685,9335174015816043831444),(1687,122408425186410819356295234),(1688,18740379517029239962648584),(1689,1121517267924459668),(1693,14508622630536774728990728),(1694,14508622639543973983731720),(1695,2292152473992968654439164059787272),(1696,8855446076609772716231),(1698,279803767727882993844539785224),(1700,7647018130941633255795549609861128),(1704,8523368657784918950023),(1705,9187437921541865840692),(1706,7859209280796557885492),(1709,139101174472756),(1713,1080995317645164735),(1719,15053002578593220976646),(1721,4381532852078428455908801713012761),(1722,7674638256168252850309),(1725,11437274089914821238809),(1728,1153058408234418329),(1730,12986944728737324933137),(1733,4503229787093308596941964618891398),(1741,163),(1743,1148554808674230456),(1745,4464621025928227135520),(1746,1878069769794920477),(1750,69823657410009289765150852),(1754,7969822189595405721735),(1755,1661881594988331040),(1756,34156213124709237045723168),(1759,7969822190145161560199),(1762,8302007728900404772999),(1763,1139527816062410804),(1765,972895731307823254),(1767,9335174015816044126392),(1768,120960709206217),(1770,9408965514402811355295),(1772,12101573059248096747537),(1773,1139547610023633084),(1778,959370085729984564),(1783,77380661294709194334920854),(1790,1148536116774953113),(1791,4464440867097980248089),(1795,1387155418836803613),(1801,1153058408234164276),(1802,9445881514501254660255),(1804,1148557006153965730),(1805,1148557006959247517),(1806,29319661219451688064376857),(1807,1711436585461522509),(1808,972895731106570390),(1809,1121518367436087446),(1814,1148557009912316094),(1815,972894631594926228),(1816,9408879927867479834831),(1817,9408960992110882447510),(1820,12987079838376688607257),(1821,11806353092076256960529),(1822,77077323035185856701276317),(1823,1013428677710028948),(1824,999917878962176135),(1825,8191327264457945718919),(1827,11806353092075787255839),(1828,1121518367436087431),(1836,38387859393790403114426393),(1837,1130525566757953671),(1843,11806208974138932191257),(1855,68010268680583500598075549),(1857,2695489),(1861,65288783381669163299807284),(1885,9445881522747390787746),(1886,61151141008452736484956076237912571952),(1887,1711436584387518493),(1889,1878069770264682541),(1890,131957436235919),(1891,1265580220472336404),(1893,34155733486834876428845064),(1895,544953148775776276),(1904,9482770506747238678720),(1905,968389374981496855),(1906,106390084321065883868069917),(1907,1531292599292960788),(1908,12986944727637813633041),(1918,4612122914324513988633),(1921,1139534415213011092),(1922,5111721883152247919017174500581509),(1923,123314344747336099095494722),(1924,17047535737),(1925,8523368657784918974599),(1927,13577312601638340780073),(1928,71939609662750368669941926),(1929,1148538315932745878),(1936,16644751480),(1937,15436611648),(1938,2080894),(1939,2080889),(1940,2031830),(1941,1139534415213011140),(1942,1148555359034024095),(1943,37782510914157413711216669),(1944,999917878961578119),(1949,10330469445491778330632),(1951,977398225181523992),(1953,9150292209824074612856),(1954,2039935),(1955,127),(1958,13577312605487772540976),(1974,8523395679382683246727),(1976,10330316306611035054088),(1977,93695551328666361425813529),(1978,55617007907890002828402740),(1979,309519165997544756919495245870),(1980,9445881515601102069975),(1983,1139534415213011077),(1986,4612122914324849532953),(1987,8194885793540530675556662273974297),(1992,4665489063924366819391797042790548),(1993,14647097636781151133702),(1994,1072075721021279122924192833544),(1998,69823768085953089964859545),(1999,314467902216666120478404116488),(2000,279803768724151286813908172808),(2002,1000352269719158943043914375200),(2003,552150577366989016877402161181),(2004,12101424440460393652249),(2006,2150098843603716459575852614696964),(2008,136902620020791),(2019,1585388571379499040),(2020,1035942826683719814),(2024,16711745608),(2034,14610330271413866733609),(2040,68010194893611054184792209),(2042,14905446628856175190060),(2043,725165861937528862),(2045,1265562078530674713),(2052,4464296731016297611281),(2053,9408960997608574746814),(2054,1148522919883980959),(2060,77380661294707545067479190),(2061,725163654659670032),(2069,77380661420845722727334087),(2078,9150287705672744869909),(2080,5829873772402676318229),(2082,138553901154391),(2084,9150598491985956544632),(2085,9150598490336890331256),(2088,139654620708919),(2090,2031703),(2093,1148541614467752086),(2094,1878069769794723865),(2095,1884247),(2098,34154847921516098097430545),(2100,9408965499558397722799),(2106,42374254087526741196924571758930083988),(2113,16644038776),(2114,77380144799408472895103136),(2116,1878047778220187677),(2117,87),(2122,702645111263600673),(2123,309514329408746007925499306006),(2126,1153061709319626942),(2127,846777894948618292),(2132,126454038454296),(2133,1153060609606656157),(2134,1121466133787828278),(2147,38385793119740276307787796),(2148,74959046177398833338679416),(2151,65289853518024663893180468),(2155,65287861012938631364616325),(2156,126454038192152),(2159,72846562295392469364818062),(2160,17047683192),(2161,8486204919017993052181),(2162,136354877866039),(2168,138546787024920),(2169,29319845655362830996938769),(2172,4464440851152645595156),(2173,9408965504507206820030),(2177,1139534964834541732),(2181,1000352270494138392211066683424),(2184,1062973770631782452),(2185,10367579129515149434912),(2187,119861063303365),(2191,2150175606465101724096830399414301),(2196,1139531116745236676),(2200,9150485859658302169097),(2206,86321663098932),(2207,139103053660317),(2208,1261089810957910024),(2211,77380661308242536427020448),(2213,8486204919017993150497),(2214,12986944719391476154397),(2218,1000352269977598010409483690016),(2221,10201538584),(2223,1000352269977598010409147957277),(2228,3568292112821534100119627774984186879459794973),(2233,1013431976379195590),(2234,9408979025201223631001),(2235,1261090910469521416),(2237,8117549295912521187534),(2238,10330559516384881221654),(2249,138555176222816),(2252,1013430327178879111),(2254,84628386289094863456772113),(2264,240188780329932554224498057238),(2265,17047535742),(2267,29319845686868234830249992),(2269,7637744768020833730696),(2270,62569032400989367489888392),(2271,986407080079646870),(2272,279807697917532493240246542368),(2274,96718677764131257546350633),(2276,1076479072627450006),(2283,1013430327178879126),(2286,116556286443604),(2290,8523364151436311257238),(2293,17046495286),(2297,9408875425917187055816),(2298,972894631258988692),(2303,9445881521099935301838),(2304,1121518367436087494),(2310,75263823593770421912248452),(2312,990910129816895621),(2319,11806488200064608370720),(2320,8301958157964865118341),(2324,121510330744989),(2325,9298276022415904407605),(2326,279807697917532493240246599711),(2327,16711860310),(2329,9150598491986426708088),(2330,1139534415213011094),(2335,139654688473160),(2336,9408852906269715611783),(2337,126457259556919),(2340,77077544369090391585316996),(2342,5829855710173934837784),(2346,139103053717710),(2349,37782510914143669815861273),(2352,136905304825968),(2353,139654688800880),(2355,999917878961758355),(2360,972895731307413637),(2367,309510701524297859935246688276),(2373,477897147109524877472645136524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598598 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25b46cd80451305 0x179c1e183e6808b 0x3eb41f68d308137 0x3b0c430822b0106) (w 0x32dc3de87c5144a 0x1c407580f70266 0x282c4b680838406 0x26d402289170136)) (q (w 0x260c4ce89f90026 0x80c6878e388137 0x2794019809a814b 0x34e0c990e08137) (w 0x226427b881b0151 0xe6c3988b0b1612 0xc4468380948153 0x20cc31481431682))) (q (q (w 0x22ec11180a9141a 0xe6c65b90f30252 0x4c0698a0b033e 0x26d410d899d13f2) (w 0x4c405e40959b36 0x86c71c80a510c2 0x1e6c6758fa4814b 0x32dc43081311036)) (q (w 0x282c0cf839b0256 0x245c0528a0d0326 0x4c4da8071012a 0x48c10d899d13f2) (w 0x39c07b80eb0136 0x279446f807900d2 0x318a034c061040e 0x25607d80799712)))) (q (q (q (w 0x27940098683041e 0x1a44e3820711be 0x114030409b80c2 0x25b2022c09b1202) (w 0x11448b8ffb0d46 0x1a44e389e50026 0x86c04a404591be 0x36c0b48a0c812b)) (q (w 0x3ec009883e814b 0x1fac57d896c8153 0x1ef41798cd522fa 0x28344ce89f91026) (w 0x2941c6839701b6 0x3e145058013012a 0x11405480fb0436 0x1a44e3809b1202))) (q (q (w 0x81c4f288df00c2 0x1384277856c808b 0x2a346148d1d0dea 0x366c1e186a918ce) (w 0x237c07980ba80c3 0x1140138a0b074e 0x3cc1e640699202 0x1040334095874e)) (q (w 0x19e03480450bb6 0x2262258b0d0111 0x26e45d91311ee1 0x3147bc80030711) (w 0x412c29080512092 0x17c06a8caf237a 0x22ec0518b8902ba 0x245c0998c9303fe))))) (q (q (q (q (w 0xfd41fc83fb0626 0x25b4562838b086e 0x3ec87086150ede 0x237c0098067138e) (w 0x1a411f80271416 0x1466cd80451306 0x3ec4b6813303b1 0x6fc48b806991be)) (q (w 0x1140099083141a 0x14403389c7136a 0x366c1fa40519306 0x2966cd82ae80cf) (w 0x2ce2054cd9b148d 0x366c34e40bb9b36 0x3166cd83b6817b 0x2fca069cd9b0765))) (q (q (w 0x366c57e40d59b36 0x36e6cd893081b3 0x111206fcd9b15c9 0x366c25340eb9b36) (w 0x48e6cd8d1e81ef 0x3082095cd9b05c1 0x366c6aa41319b36 0x6366cd8f9c82d3)) (q (w 0x3dd20c7cd9b1385 0x366c21141939b36 0x6ce6cd88cc833f 0x36b20dacd9b1c31) (w 0x366c90641bf9b36 0x75e6cd900c83a7 0x49220eccd9b1d75 0x366c22041e19b36)))) (q (q (q (w 0x7be6cd844283cb 0xae20ffcd9b17ad 0x366c02b42139b36 0x766cd801c80af) (w 0x65a05fcd9b017d 0x366c63841979b36 0x9066cd83088463 0x77a129cd9b0b31)) (q (w 0x366c06141df9b36 0x3d66cd80f48187 0x9120aacd9b02a9 0x31a446f42459b36) (w 0x97602280271416 0x8fc639876f20a1 0x271c4b6825d1202 0x271a12ec045147a))) (q (q (w 0x97402842639566 0x1fd448040519306 0x260c0138a0b0026 0xc8212ec8df008a) (w 0x4cc051815d00be 0x84c7fd89170136 0xe2c3868a0d0462 0x190c4e380fb158a)) (q (w 0x282c009825d047e 0xc7c0228783004e 0x25b446f898300a2 0x240204dc051019a) (w 0x245c0fa823f0c8a 0x282c46f82330c86 0x260c0288783004e 0x18640354027808a)))))) (q (q (q (q (q (w 0x9c4e38069122e 0x144009896d06e2 0x26c03880451306 0x31ca013c9b511be) (w 0x1e0c013825d047e 0x9e022898300a2 0x1c34506811d0385 0x237c07980450026)) (q (w 0x1464b680271202 0x1fac3ea801f1591 0x2f3420682f906f6 0x1e9440981a5034e) (w 0x282c5d887a116b6 0x28144fc801300a2 0xe6446f80f3041a 0x438200fc0271202))) (q (q (w 0x1a6022805181f2 0x29d44e3406b803e 0xe6c0098ac28137 0x176c2bb8535004e) (w 0x282c04dc09b008a 0x9c009801f00d6 0x271a00fc48b11be 0x474870406b80f2)) (q (w 0x4a404a4079808a 0x282c8418a0d20b6 0x834079806b00f2 0x9c02280131202) (w 0x237c4da801f00e2 0x146022805100d7 0x9c46f80130135 0x1460288a0b00d6)))) (q (q (q (w 0xdec01084bb0595 0x1e9420681a5034e 0x2ec418382f91026 0x2d6c44e84651b4a) (w 0x282c1cc89f9140a 0x1ae33d81268043 0x204a03cc7971415 0xe6400f8c232112)) (q (w 0x271c480820d140a 0x9c0228051147a 0x1e4034805100d6 0x14451e89c701f6) (w 0x4c46f8045004e 0x46fc92a917a803f 0x4392013c5351c42 0x3e9c36d40458cd6))) (q (q (w 0x245c0fe8197138e 0x420c5068a511932 0x260c48080130e52 0x279450289b50a06) (w 0x47cc782828280a3 0x54c79f85350b4e 0x41c83a40698abe 0x1254034406b8506)) (q (w 0x2565598a0a80f3 0x46fc19b80e71a01 0x22643d383a70292 0x279450589011d7e) (w 0x7c0a98f3f0a6a 0x7f40b7409b8abe 0x33404d8916819b 0x27944da85031416))))) (q (q (q (q (w 0x282c48082631202 0x39c2fb8a6c8137 0x47cc0348d011c82 0x14d450583a70026) (w 0x7f42af81531e7e 0x279400f8dfd122e 0xb5c03540699202 0x54c79f853500d2)) (q (w 0x2794281855f003e 0x98c04d8a0d136a 0x281448080511416 0x1a660d885280a3) (w 0x144035c677024d 0x190458e89c680a3 0x54c009855f1e7e 0x38c492a409b803e))) (q (q (w 0x7c4e3853504b6 0x14d47858078819b 0x26c3fe89c7019a 0x7c009870d141a) (w 0x140c0288901042a 0x49c4f28a05136a 0x17dc16c407992da 0x20644e38a650c7a)) (q (w 0xc0c209809b0ffa 0x26d4281812700f2 0x854502801f0026 0x279402889010732) (w 0x3b140c081f280f3 0x524314875b034a 0x245c38f83d70f4a 0x8456f8a0d0ff2)))) (q (q (q (w 0x3f43868e070b12 0x7c0098033138e 0x1e44b68399042a 0x8648089e500a2) (w 0x204c04b8aa9015d 0x12bc1cc82151846 0x279402880790042 0x865028901003e)) (q (w 0x101a019c157003d 0x39c16b8e3f0a62 0x160c6558337138e 0x1e9c028c3a7003e) (w 0xe9c01987311132 0x4c4c180371416 0x52c91a4033803e 0x381c50589c707e6))) (q (q (w 0x28444098aa900a2 0xa3c872818d122e 0xe64202801f12da 0x24040108033040e) (w 0x260c01b80948067 0xde51e89c7003e 0x1c2450681ab2455 0x840198a3d003e)) (q (w 0x2ae4508891680a3 0x204c02889f108ee 0x271c00f8e071552 0xcc01b8399147a) (w 0x19cc4b689010042 0x2a421a4021824e 0x3e4429e81e48067 0x215c7ca883e806f))))))) (q (q (q (q (q (q (w 0xc0410e8ee910c2 0x39c01b405180de 0xa144cf40798f2e 0x4f43ca40958492) (w 0x2e040074097827e 0x30406280a5227e 0x3c4c0ed86291682 0x387c3e4400f88fe)) (q (w 0x3d3204dca250456 0x20b443e8c571832 0x2be18287e50fce 0x8ac7d680ef1dcd) (w 0x305a060ca5f144a 0x140c4138873148a 0xa6412b82590182 0x1bc18280af052e))) (q (q (w 0x196c07a88bb00a6 0xfec50581f112da 0x52464c8629042e 0x49c4fc899d0026) (w 0x260c11b8a0513ca 0x7c2be89c70042 0x14e4da820721c2 0x6204cc099024d)) (q (w 0x127c06882f7090a 0x138c34285fd0f92 0x200c3f1882b14ca 0x190200cc5031002) (w 0x1f9453284e3039a 0x1cc47f283330522 0x3eb400c8357012e 0x387c41f80ff01de)))) (q (q (q (w 0x140c5128ec30456 0x1e8c1c98f768033 0x35bc0684097958a 0x9e404b80ef123e) (w 0x17f40e6835704ea 0x215c27186850c82 0x6428187ff104e 0x27e44ce80130abe)) (q (w 0x27944da81270cd6 0x665058207138e 0x87c27185fd0135 0xa543f2882d14ca) (w 0x3eb403287310666 0x152407f80ef1f26 0x297c5128ec30fd6 0x138c0e7864080cb))) (q (q (w 0xfac1f6806510ae 0x27e44ce80130032 0x26d44f28503040e 0x26400cca0b138e) (w 0x4384029891712da 0x7c4c18a050afa 0x1c342b38a0c80a7 0x25b409381130a6a)) (q (w 0x19600f802100a6 0x25e4c1836712d9 0x1bd400190d70115 0x784314821707f6) (w 0x2efc3868a0d1472 0x25b411b801314be 0x49c00f81490042 0x119c62b88ba8117))))) (q (q (q (q (w 0x6fc2b9810f21ae 0x209c42b84e30bee 0x8404b8a0b0116 0x5244c18a05024e) (w 0x264506408b803e 0x22c48b90830032 0x27944da8065138e 0x260c029896d140a)) (q (w 0x6c40f54019840e 0x132c026800f02ea 0x44fc368847b0ce2 0x283431482b503b6) (w 0x196c202828f0e1a 0x5240108221024e 0x1afc0d7400f803e 0x3ba46dc885b009b))) (q (q (w 0xc0c281806f043a 0x3e007896c80a7 0xf5c2478e832389 0x61c06e81ed08ce) (w 0x254314805f0a7a 0x1c341478a0d02ea 0x8411084050a06 0x39c4b6801f0292)) (q (w 0x22ec0078a0b0f2e 0x2794502865b00a6 0x323a007c013024e 0xe5c0848c070962) (w 0xf5c1ed83e50736 0x1afc40d84111846 0x36e45af8a0d10c2 0x245c10482cf0c82)))) (q (q (q (w 0x140c0938013001e 0x281418189e5080a 0x105c43180d6801f 0xf941cd83970f32) (w 0x206c2088c2307b6 0x19046dc8b5f10c2 0x8241818503059e 0x26d4007801880a7)) (q (w 0x4122007c02f040e 0xa40bf401988f6 0x14f42038f431462 0x160c5f686131c86) (w 0xe2c08240298472 0x39c7a190c71aa2 0x488435a828302f2 0xa3c19780291126))) (q (q (w 0xc0c20282390b06 0x842f08055140a 0x196c00f8639141a 0x6455c4029824e) (w 0x49c010801f00aa 0x1cc452791c48033 0x1961cd83e900ab 0x49c4c1809f21c1)) (q (w 0x1942045c01f001e 0xa41034097825e 0xa64b6800f0116 0x11ec3ad82e31e21) (w 0x26630a85830da2 0x41244498125012d 0xc91081890132 0x1945068615080e)))))) (q (q (q (q (q (w 0x245c10380291416 0x281404584050032 0x8e42c181270026 0x6600f8021001e) (w 0xb942654029828e 0x184c72190df1e22 0x1f482486cb08f6 0x3c2c180190052)) (q (w 0x19dc0938021003e 0xc4c019400f824e 0x27ca00cc0bb044a 0x7e8a588fb1e5e) (w 0x19d48d98f45001d 0x9dc5e34021801e 0x151a014cf0f05ee 0x29744bb403397d6))) (q (q (w 0x196101821b121a 0x38b422686b703ad 0x22e064800e80fb 0x2fa04bc14512d5) (w 0x1c44355409b83ae 0x2be34489be813f 0x584101820f0d2d 0x1c405780fb1712)) (q (w 0x19d422c80af8cea 0xc0c13640bb8af6 0x25dc4c480c185d2 0x1c44df89c500ca) (w 0x27bc10d8fa080cb 0x1c44e840c592fa 0x17403e8908819b 0x28b4101821b16f6)))) (q (q (q (w 0x1c7c33a874500ca 0x336c462405d8eba 0x2d5418b8ae700cb 0x2e4203ec5030eba) (w 0x218435f881b1542 0x2e82068c6411b72 0x358c76284e50586 0x3214145844d03ae)) (q (w 0x1b1c06881f515ce 0xc0c028889f00fa 0x237442788cb0a06 0x157c3ae80bb00ba) (w 0x1f633a85810af6 0x37a05dc57b0375 0x4a43148cc71682 0x425c45b8cb91226))) (q (q (w 0x285400f838b24b6 0x27cc4b28503158a 0x36a00fc0fb13de 0x1c4448387690e36) (w 0x7c066820303ea 0x2ec07d86750ed2 0x7e03e867508b2 0x25dc4c4821b0181)) (q (w 0x255a05dc071137e 0x3bf44fd811715f6 0x25cc4bf89851712 0x31417480890052) (w 0x140c03880bb01f6 0x27c4704029858e 0xa446b884f1196 0x15ec2af807d003e))))) (q (q (q (q (w 0x257200fc6750b02 0x3f4203ec9af0e22 0x840458591003e 0x7e00780130b02) (w 0x217a044c7091411 0x499c724825324e2 0x18bc18b8ae70c52 0x2d342f78636813f)) (q (w 0x1f043e2882b10c2 0x9c1a040bb8a06 0x71407b40278cea 0x495431092670183) (w 0x15646958d3311ca 0x4a40ae80e724e2 0x80c10780bb004e 0x14d4281807116d6))) (q (q (w 0x3160d189be804f 0x31438881a312bd 0x20ec4e540c58cea 0x33407d80c4819b) (w 0x11d2013c027018b 0x2bc02e40cd8eba 0x9c8f980cd00bb 0x47cc06640278cea)) (q (w 0x35e33a9263015f 0x35c930805d1411 0x2bc431b4027804e 0x388c23385f7169a) (w 0xd0202ec5031b96 0x17dc7248853029a 0x49c42ac84471a26 0x174094815d01ce)))) (q (q (q (w 0x19d405d8b6b0406 0x35e29a850300e2 0x1c405d917700b9 0x2ee101816280bb) (w 0x4a40a687c5196e 0x38cc23e80f7105e 0x111c88b8fa9143e 0x17407392710ab2)) (q (w 0x19d429a80d723e6 0x2ec5bc405d8a06 0x243205dc50300e2 0x27244e0895f0106) (w 0x1a344ac80bb01f6 0x19d406280290ed2 0x2b404b805d004e 0x7c00780130116))) (q (q (w 0x9c7e8800e804f 0xa60de8656804f 0x74a02ec675029d 0x20e7bf85d90082) (w 0x184c02085d70581 0x22604489ee8083 0x9a2013c0270b29 0x198c5f0836d0836)) (q (w 0x19d48f986150ece 0x7c0458021004e 0x8543fe401f801e 0x17b41e88c9e804f) (w 0x14da04bc75d0cea 0x3b1435e82052382 0x24ac1eb88530d7e 0xdf484e89531c86)))))))) (q (q (q (q (q (q (q (w 0x33404b90ab227e 0x1c7c3ae858d0216 0x161c8f9819502ca 0xdf472440978cea) (w 0xb5c07388531c5e 0xe6c1048589015b 0x19d44ee89f31226 0x1c446fe85350b0e)) (q (w 0x406c0a480368177 0x23ec48980e7116e 0x9c029879721e6 0x27cc4df85030736) (w 0x2ec38889eb13ba 0x19d40ca8587012e 0x8240684037810e 0x16344b189070a06))) (q (q (w 0x14e2c3871f0eba 0x8241cd80ad15a1 0x37f4483896312de 0x25e0ca85870a6a) (w 0x25bc453807911d5 0x22f203cc1491142 0x25bc1cd89070412 0x140c028802700f2)) (q (w 0xdc029809712be 0x19d42c380870606 0x30a013c03712c6 0x15201bc6e702ce) (w 0xdc0c88f230736 0x1d9c3318d8107ae 0x161c33a80270c2a 0x4c010819d02ca)))) (q (q (q (w 0x22c007801f0cea 0x4e007867500fa 0x4a00fc2031679 0x3c340800f0d0e) (w 0x4e7a38970801f 0x860fc854b1125 0x352013c00f1e41 0x3aa01bc7590da6)) (q (w 0x2fa028c07300fe 0x1fc86440538152 0x71c20a803680ab 0x1dbc71e852d098a) (w 0x417c91740378b9e 0x3e0138675001e 0x9e4c3816511c5 0xb02039c1c11191))) (q (q (w 0x48ba03cd129153a 0x19d4822407d8e1e 0x21e533863c80ff 0x10b40de91470b9d) (w 0x1c1c007408b847a 0x36142fb8d48812f 0x2b6380800e8153 0x25e056809712e1)) (q (w 0x25c007800111f9 0x1dec06388a6801f 0x376204bc5770a82 0x25e7958097088e) (w 0x37fc09484671b95 0x3cac073844702ba 0x2b603885771e06 0x2ee3b783fb1c29))))) (q (q (q (q (w 0x2a2061cf6d10a5 0x2582054c2190a0a 0x18341604085810a 0x261c0008978818b) (w 0x299403680a8818f 0x44f4406d9112 0x2b5c41140a9939a 0x3368a687b51a5e)) (q (w 0x33206acdc510a5 0x450440cd842a 0x447b40d793aa 0x8444e540df920a) (w 0x3be1088f2681d7 0xb02079d1d70081 0x1dac60690850b96 0x11ec67f885281eb))) (q (q (w 0x2a5c92a80151e16 0x15f429a84630372 0x256c7234015801e 0x384c1b1800c81ef) (w 0x495400a80b3001e 0x15f429a8a9708c6 0x23f4006c00f0372 0xd8c38e8f24802b)) (q (w 0x10e43858f290b26 0x6e40068015001e 0x568ad800d801e 0xbe406687ef2215) (w 0x18fc333874711d6 0x18bc281867d0f16 0x222c40d896b12b2 0x3c202888914ca)))) (q (q (q (w 0x43422e80d48167 0x3c0c7bf85771e56 0x14d438a80b312c6 0x1c5c38280850002) (w 0x35042ba40b3801e 0x1d409480b10bee 0x214c11780b71b46 0x241c10788a71d9e)) (q (w 0x440c03680e70242 0x30941a88e5911d6 0xd644b18de51b8e 0x2cc4ab80971ab6) (w 0x21438b8889105a 0x259c245895d12d6 0x3429a84a30e0e 0x54133898f0e0a))) (q (q (w 0x1b638a8f29001e 0x71445a803b2011 0x39c08f925500f2 0x374422b80910af2) (w 0x3c51e892d14f2 0x25ac50a88a68077 0x39c2d780790076 0x374422b80910af2)) (q (w 0x3c341892d14f2 0x1b438380730d4a 0x4dc65b403b931e 0x43398f0880e7) (w 0x11c26d80e88003 0x43e465b8da3164a 0x37c1078be3229a 0x2d344c8844707aa)))))) (q (q (q (q (q (w 0x4130870101ae 0x2564038898f0e0a 0x20b444587c50906 0x221c43b888914ca) (w 0x1b401d80150e2e 0x2b40544001801e 0x222c3e280010e02 0x1c1401d80150e2e)) (q (w 0x4952000c06d131e 0x5652a81b5213a 0x281a000c00111f9 0x261410d86811ae6) (w 0x464c00688e10a6a 0x15ec0648687136e 0x433a01dc0011416 0x83c4818c65023e))) (q (q (w 0xd743408a071ae6 0x464c00688e10a6a 0x15ec0648687136e 0xec00780011416) (w 0x11e12290508077 0x49a036c12124e1 0x1d624a80010192 0x3cac0868081133d)) (q (w 0x27947818f7f0aee 0x1a1c33a80ae80f3 0x20e0418f028103 0x237c79f80810685) (w 0xec2af8001001a 0x27c412288b28123 0x3c000803b0ce6 0x68440d9168812f)))) (q (q (q (w 0x17ec6dc887d0b82 0x72c360808d0c0a 0x140c181821b05d2 0x47040268816815b) (w 0x25b4026c3e3243e 0x240405689f10cb6 0x27e43a2878b0cce 0x86c3178071133a)) (q (w 0x281428189830606 0x2b60078059136a 0x2be00783731b8d 0x34fc5988ee31a79) (w 0xc0c10d807104f6 0x27c44b680b18a06 0x3c02c89b50a6a 0x11fc2388d3a8167))) (q (q (w 0x3c1a8909f04aa 0x136c13a911e816f 0x2f4c5bc838f073a 0xc0c10d8d1b16da) (w 0x33628180711a7e 0x35e16e81db1291 0x39c05b838b01b2 0xdcc69f85f7019a)) (q (w 0x2bc48080b312da 0xc0c28180ad141a 0x18bc10d8097140a 0x26744fc803b001a) (w 0x1644da80711306 0x3c04880750002 0xec29a800100f2 0x1a1c91f4079801e))))) (q (q (q (q (w 0x22204bc57b0102 0x30b45bd80971ae6 0x15ec34080810a6a 0x258a044c00f0cea) (w 0x278c03883031f3e 0x27a44bd831713ba 0x2040448083135a 0x15ec3438c2d0d02)) (q (w 0x3404880790cea 0x3c03a803b0a6a 0x1e6000908280eb 0x1e452881971419) (w 0x1d4202803b0002 0x41ae8dce8003 0x6007803b00ea 0x1fc917403b9e52))) (q (q (w 0x1f203ac03b0002 0xd146ed40798002 0x1f60078a35030a 0x48bc33a800d2151) (w 0x48ba03fc03b0002 0x20601d80010e16 0x203c92a86b51485 0xf5c4918e2d213a)) (q (w 0x25d2041c75d0c06 0x23cc1078083002a 0x26e44d9875d0cce 0x324340813b0d0e) (w 0x1a1c4d64015801e 0x1a1c4d7408380fa 0x19d45fe8083002a 0x1e603c803a802b)))) (q (q (q (w 0x38b46ea83fd0365 0x38748d889130bee 0x25948a5813b0192 0x1d7438f85030cce) (w 0x1e44fa89dd13de 0x1fc0408681002a 0x19d4917807500fa 0x3c00680010076)) (q (w 0x323c141856e8003 0x3cfc29a811908c6 0x2834389800f0872 0x360ee870d0e0e) (w 0x56196810d0699 0x281201dc00f00d9 0x20446bd406d8916 0x1e638390e480eb))) (q (q (w 0x3c00a407d892a 0x15dc0798b94802b 0x14e654805280ff 0x132040c707057d) (w 0xc0c10d850300e2 0xe2c06b80d2809b 0x196c0268a0d016e 0xdcc2fb80b113e2)) (q (w 0x101410d83031a7e 0x47c29a807102a6 0x2814281807d001a 0x279402c89b50102) (w 0x3c38389010b42 0x21847e38c34809b 0x57c69087c5088e 0x20e00781330406))))))) (q (q (q (q (q (q (w 0xd3c91486f721f5 0x6a4314826f2422 0x2834041891707f6 0xeec38889f10e1a) (w 0x2814281804d1306 0x47c2d089e50102 0x1644da80711202 0x3c006807d0e0e)) (q (w 0x4a42748916809b 0x119c3e2815f00b6 0x28145928ecb10c2 0x27c43868a0d0ce6) (w 0x410785c30e22 0x1f402c89b500e2 0x1c1c4eb804d001a 0x10841b9405b801e))) (q (q (w 0x348c12a80151bca 0xf5c1ab88010fc6 0x9ec0a980f50272 0xf842cd4015801e) (w 0x1dbc23081b68103 0x28140408983004a 0x13ac48b81f7002a 0x32a40a88fc90942)) (q (w 0x490427891730252 0x1c34506861520b6 0x1f400681530cd6 0x13429a8059136a) (w 0x16c4f285770076 0x36007870713ae 0x155c8cc816917dd 0x27c45f692330042)))) (q (q (q (w 0x16c4f28577001a 0x3c38389d70a6a 0x1c04042400d8e26 0x344b68705001a) (w 0x2bac4a58ee0801b 0x340008729119e 0x39244294015801e 0x860ca811906fa)) (q (w 0x1a1c01d88cf002a 0x2baa00ac00f001a 0x9600788e30f12 0x4932010c00f0041) (w 0x4a44298603185e 0x48a41be8e331c92 0x14d408f8c9b23ea 0x1a1c01088dd0192))) (q (q (w 0x136007800d0076 0x170c2fb80871845 0x340446081d30742 0x232a02cc5350e52) (w 0x16e00785e90042 0x60c02d870d004d 0x3c00686870076 0x16e340800c804f)) (q (w 0x65408c80d50f11 0x1d1402d8ae915d6 0x14d401d80010e52 0x9c202800d0d0e) (w 0x13402c4083801e 0x235446e809f0a06 0x47cc01088c911ae 0x19d40008729004a))))) (q (q (q (q (w 0x5406486870076 0x20c3408027080a 0xf843014015801a 0x235c46e88c305de) (w 0x214c0ca92671192 0x1fc02081291c92 0x1a0400a85530b42 0xec34380c9004e)) (q (w 0x19d42a0884f0872 0x56007800d0e2a 0x326c61780c12451 0x32010c00f0a6a) (w 0x4cc30140259e8a 0x3402013c9231216 0x86314802103a6 0x26cc8f9821b004e))) (q (q (w 0x19d439489b9135a 0x2452013c57b0a6a 0x282465391f30042 0x14d433a821b0162) (w 0x1654038827b0af6 0x8638a8729004e 0x27bc4ee821b1ae5 0x19f46b94027935e)) (q (w 0x844ae896312d6 0x15ec29a8153004e 0xe8403a40218cea 0x1732013c8ff122a) (w 0x2041eb891b0ece 0xbbc33a80270c06 0x3c13d81530b42 0x19941e980bc804f)))) (q (q (q (w 0x1734201902b0802 0x13b42d0857b0ece 0x7a490084eb0cea 0x9c4fa404d801e) (w 0x499c02689b912e2 0x39240e9828d10a6 0x154c03f80410252 0xec012805b0042)) (q (w 0x1ca42bd86870192 0x101400686750002 0x860068015245e 0x27d2012c0c90019) (w 0x1c34388897d0bd2 0x342bd80210cea 0x17a48f54027801e 0x15ec013896512ae))) (q (q (w 0x3c010800d0cea 0x342f48ad2804f 0xcac02b403b801e 0xeec1358cdf009e) (w 0x1da41ae811f1aa6 0x1ca020c00f001a 0x2de443087c50fce 0x23dc10785c31dca)) (q (w 0x140c38689db0082 0x163c2c58071139a 0x25e44ea827b0076 0x940138961139e) (w 0x400a802100b6 0x3c4ac800d0cea 0x6006867520be 0x25b4000800903f5)))))) (q (q (q (q (q (w 0x122c00082ab0012 0xc043f08ee8801b 0x844017401580de 0x3ba010c0010556) (w 0x1c4409a40258002 0xbe012806a804f 0x13ac01e85ff0155 0x28e406e885302e6)) (q (w 0x1bec37e800b0ea6 0x79c0e881930dee 0x88480c8def04d6 0x43148149185e) (w 0xee007811113ae 0x245c1048bb31c8d 0x16ec42e89010076 0x101431790f10f1a))) (q (q (w 0x140c00089c711be 0xee0078a05136a 0x3748f280550141 0x38ec05386fd1176) (w 0x9bc1eb81d7069e 0x386c42982c10c56 0x2c4461782210016 0x275c0a481110792)) (q (w 0x36dc0b8403d801e 0xf448085bd042a 0x27e472389170c52 0x44e3830313ae) (w 0x1c7c39489b50a06 0x16f41e48900807b 0x10600786411512 0x111c32e8ebd09a1)))) (q (q (q (w 0x46ec13783ad0536 0x2540a188530582 0x5240058e1b00aa 0xf245888c2f0c52) (w 0x82448089170222 0x22ec02081f5042a 0x2bfc43b8a6506de 0x205440b881915de)) (q (w 0x283401d871f007a 0xbc4da85032106 0x237c4eb8a050606 0x8401289c712da) (w 0x2e0078001001a 0x9446f80071305 0x2e82a800f0016 0x3600782230039))) (q (q (w 0x422c505804713ad 0x44e385bb003b 0x1a0c5024021801e 0x3fd47c3403b804a) (w 0x2e2c1238cd319a2 0x1f1c40d87c5144a 0xf610d886110ae 0x88c02581430091)) (q (w 0xf140f18a8e8083 0x214c0f78d751a0a 0x88c00880410a9a 0x245c45d8131001a) (w 0x17dc4da88651dd2 0x124c31d803b09ea 0x271c3868a0d007a 0x8410d89f90002))))) (q (q (q (q (w 0x1b40a9840506e6 0x944b68a0512b2 0x281400e800f0016 0x36007802512da) (w 0x16bc2dd83e71415 0x245a008c001138e 0x86410188bb195a 0x22ec1358198803b)) (q (w 0x17dc4da85050246 0x7431d8cbb0d06 0x44e3870d141a 0x28144c183bb0022) (w 0x22ea008c00f1416 0x27c48ce8f730c36 0xeec118867b122e 0x32da010c00f0eda))) (q (q (w 0x8448b89b50266 0x283400e8f290462 0x218440287c504a2 0x2c4b6806d0022) (w 0x281400689830776 0x182008c00f004a 0x3c843bc86830b3e 0x344c180110002)) (q (w 0x281400581530c5e 0x9144eb400d804a 0x46007908b1416 0xec2458ec718c5) (w 0x28141288a0d0022 0x44e3903d041e 0x2c006890102a6 0x99403b400d804a)))) (q (q (q (w 0x30bc00086fb0df2 0x41a41604011801e 0x1c7c58881d7031e 0x18a4029401d801e) (w 0x1eb47834021844a 0x21840ea825f0086 0x5dc3dd87c50f9a 0xf84099821b02b6)) (q (w 0x1bf41968d288077 0xdf401d80e7069e 0x1b842d78a410d6a 0x282c31781530b3e) (w 0xbe41f0813320ca 0x27e44ac81011c8e 0x245c3868a0d1306 0x3401789b512da))) (q (q (w 0x271c84589d70016 0xee00780250002 0x1f146bd87110499 0x21843e380ed100a) (w 0xde401d89891a4e 0x391c17f82f91012 0x245c09981011cce 0x27e400089c712b2)) (q (w 0xbc4da850312da 0x260c10d8267001a 0x282c1e4819b0016 0x7201dc00f004a) (w 0x283435b86b50c52 0x18bc2d7870d1482 0x282c1e4908b13ae 0x274060401d801e))))))))) (q (q (q (q (q (q (q (w 0x29405c80b51776 0xeac208837505e2 0x201c8aa82b31fea 0x2bec3cd817b0446) (w 0x2e8c45d805f025a 0x27e45bb8b7902b6 0x18bc0a9859f0dc2 0x30bc0cd8a0b0a06)) (q (w 0x271c3e3908b13ae 0x1f1440d80010436 0x262442d887710c2 0x1d6a01ec00f136a) (w 0x1dc720866f03be 0x4144314856f16c6 0x39c1a786f70dfa 0xec617801d007a))) (q (q (w 0x1b844b689590792 0x54c006802f0b3e 0x275c505862f0016 0x260c13380012116) (w 0x457a00ec00f004a 0x4b4430879b1036 0x2de4693898900c6 0x240481e85bd006a)) (q (w 0x25644c1821b003a 0x44e3800b02a6 0x26d4281896d13f2 0x760068025005e) (w 0xd66ad80e120a1 0x18bc370896d003a 0x422c4eb8a0b001a 0x7600780250002)))) (q (q (q (w 0xd2c12a80e71a89 0xf245b586fd0692 0x282c281862f0b3e 0x1c4000908b13ae) (w 0xdcc006802f136a 0x260c10d8153003a 0xee007800b004a 0xec480903d0199)) (q (w 0x44e389591306 0xbc4da896d13f2 0x2c0a9801d001a 0x18bc01a401d804a) (w 0x275c00780010dc2 0x25b400e8a0b2116 0x6200ec025001a 0x7c48b82410f0a))) (q (q (w 0x18bc1dd835101ce 0x3c1ac87290dc2 0x285c82e88568033 0x260c13380191202) (w 0x271c4fc89b5108a 0x32da00cc00f0002 0x7e09982032226 0x46c24c8155099d)) (q (w 0x4433484d103c2 0x3c31480010b3e 0x9ac13780208023 0x1c3450680110043) (w 0x285401988bb088e 0x140c37081530c5e 0x8941dd80710e52 0x16ec00c801f122e))))) (q (q (q (q (w 0x27e44da88451306 0x460078001138e 0x2d8c3ad8e410cdd 0x167c1a786f70dfa) (w 0x18a431781530002 0x28341fd8021001e 0x245c00880e70e1a 0xeec2dd8019003e)) (q (w 0x27e44da88451306 0x27fc0078001138e 0x240481e91b68023 0x54c00c80710022) (w 0x271c2dd89b50a06 0x34017801d0002 0x2e005802512da 0x2a006d05f0871))) (q (q (w 0x1a0400540118d0e 0x36fc74588528033 0x760078111046a 0x2c33a80190339) (w 0x438891dc8033 0xbe00580218e2a 0xce08882210195 0x1d7408585af01a1)) (q (w 0x233c4718503006b 0x6c320403b8d0e 0x4fc09e8aef14ca 0x180c36188151032) (w 0xf849168e4701ee 0x6e13d85030606 0xce00780331839 0x22fc1148db500d1)))) (q (q (q (w 0x5240198031002a 0x27d413d801b1236 0x161c8ba8c091402 0xc0c01d8363032a) (w 0x10e438686870192 0x256400090f12116 0xbc00587150cea 0x2a00ac00f0032)) (q (w 0xd54148401b8192 0x297c20880230316 0x215c34a881b0fce 0x140c3208b5f10c2) (w 0x3c2dd8b5b0606 0x4400d86752486 0xbc00c800b002a 0x1ec62a8204802b))) (q (q (w 0x8e00784050c5e 0x654011803302d5 0x19d41b1858722ea 0xbe00782150016) (w 0x1c24471875d00c9 0xbc46b82fb212a 0x18bc878908b0872 0x5400587150cea)) (q (w 0x24a018c00f0022 0x5f460d80511e62 0x1e240a486291472 0x36042c381950046) (w 0x7d420286e10c5e 0x1984011c00f06c6 0x5400c800b0036 0x5601887290022)))))) (q (q (q (q (q (w 0x18a40e28e5b0779 0x19d400a90d88063 0x44406540158016 0x7fa019c00f183a) (w 0x12ca01dc00f0476 0x5600580150e22 0x182415e8ff70065 0x3c485681cb1b72)) (q (w 0x140c0008adb0e2a 0x161c33a896512ba 0x3241818011032a 0x60c00c88c90016) (w 0x158a019c00f002a 0x297c5df8b0b0716 0x43c4127864110ae 0x456d895f0066))) (q (q (w 0x161c008895d0a06 0x5400c88c90016 0xbc0114033801e 0x6400580c90066) (w 0x4400a88c90306 0x1c5433a800d001e 0x422c917400d8016 0x1c3401a89f4802b)) (q (w 0x27cc00a80c90606 0x26fc4d78503108a 0x400887110a26 0x86c00587150cea) (w 0xa92011c019001a 0x289420886d919a6 0x215c362881b0f8a 0x18bc2498db910c2)))) (q (q (q (w 0x16ec5ad830302a6 0x2bbc7d4402f8436 0x2346dc88750a86 0x44af821b215a) (w 0x6c17483030a06 0x34005867512ca 0x8c008895d0032 0x25bc01a80148067)) (q (w 0x444ae85030436 0x6c181800d0016 0x8c01989710032 0x140c00d8033005e) (w 0x259c4b2801112ba 0x2564000802312be 0x3400c800b0cea 0x7d48718b788023))) (q (q (w 0x244c31480db0256 0x167434d80cf003e 0xd7428180711b3e 0x40c4be89af13ea) (w 0x6c343870d0e22 0x19d431780010042 0x54c00c86e10016 0x560078011001a)) (q (w 0x7e005867501ca 0xa4c41087d70495 0x112c33687e714be 0x2d7c6dc886110ae) (w 0xc143e88ecb1332 0xec01f88a70432 0x1da44b28959005a 0x6c5fe80710a06))))) (q (q (q (q (w 0x367c2ce869b049e 0x1a1c006815306ba 0x255c00586750c5e 0x1b8400f89710022) (w 0x400a895f0032 0x2d4c50b401b801e 0x93c00d88eb17b2 0x2ff42ce869b12de)) (q (w 0x7c4b88d9f0d0e 0x544af895706ba 0x1b8400681530022 0x18bc00586750032) (w 0x742005c00f0002 0x3c1a4400d801e 0x5600783c48023 0xd4200cc00f069d))) (q (q (w 0x3c08a401b801e 0x86007832c803f 0x9aa011c00f067d 0x3c137402d801e) (w 0xce00780d2805f 0x341201ac00f185d 0x3c0c7403b801e 0xfe007819e807b)) (q (w 0x4442020c00f0d91 0x3c8784043801e 0x1260078ba4808f 0x442025c00f0631) (w 0x3c1dd404d801e 0x146007913c809f 0x562003c00f000d 0x3bc4f2400f801e)))) (q (q (q (w 0x2c00089dd0cea 0x1c1c4f840538e22 0x15638886810ce6 0x2dc410580c5080d) (w 0x1367f8804d0b06 0x27bc33a80ef1409 0x156000871100aa 0x4402886fd1ed9)) (q (w 0x1a0449f40118036 0x15e3a2805512d6 0x25c4108868112d9 0x402a896b00ae) (w 0x15e8c98a0a80ab 0x279202cc0eb138d 0x8444ed405b8152 0x4cc5c3405f93ae))) (q (q (w 0xfc0ec89170b5e 0x171c00b40618ec2 0x2c4ac806100ae 0x240450689f900aa) (w 0x43868059207a 0x32403e401782a6 0x16e5e7805a80c3 0x9e01280271369)) (q (w 0x8c12185830099 0x194437f852d003a 0x26432f85cf0a76 0x101c00188390312) (w 0x7611c86150b06 0x488402184c31cfd 0x160c203865b003a 0xdfc071401d8c2a))))))) (q (q (q (q (q (w 0xac37e8d8b0032 0x245c51c8149045a 0xbc00e89011082 0x101c0238003003e) (w 0x185402289f10c72 0x9c2418025141a 0x16402a86e10b06 0x2c386805b0002)) (q (w 0x844471400380c2 0x31c4c1401d91be 0x7c001805e803f 0x4386801d000e) (w 0xbc04d40038e26 0x244f24007805a 0x2e3479d401d93d2 0x28c01b401f8282))) (q (q (w 0x1d4c03386d12516 0x6c37b80210eae 0x13c11f876f0032 0x1b8c01c8c268033) (w 0x173c71e84f50a42 0x9cc33886bf0da2 0x22ec510887706ae 0x5b423f87bb0f82)) (q (w 0x6407380512282 0x4cc30a84830dc2 0x1c448b801f1306 0x2f200dc65b0002) (w 0x19c3ac87570da6 0x5b402488ba8043 0x6400d80e707ae 0x439432d8021005a)))) (q (q (q (w 0x1dbc30a8483047e 0x1c448b801f1306 0x28340308003004e 0x1b84386801d004a) (w 0x66000800b00aa 0x40f402b81f724fd 0x260c00c80051202 0x740a98059003e)) (q (w 0x2c02a86e10e1a 0x18401380710002 0x160018025122e 0x23a405f86f70075) (w 0x36019800d07fe 0x1e00680070021 0x5437b88e90079 0x1e0038ca90076))) (q (q (w 0x8437a800f0185 0x1c1b9876f1e5a 0x184113803500f2 0x283430a800302a6) (w 0x1b84386801d004a 0x14000800b00aa 0x28a4654853e800f 0x189c7b680490866)) (q (w 0x3cb437a84d10042 0x29343b780bb07f6 0x18400380171306 0x185400180270906) (w 0x7450680050392 0x402a86e10e1a 0xe330800b004a 0x12c2cb400580ba))))) (q (q (q (q (w 0x1e0018053000a 0x2ffc2f9843310a5 0xfc018926703ae 0x1c4400f8912801b) (w 0x173c457888f044e 0x1d9c2c086750116 0x4604786e1035a 0x243413d81330c8d)) (q (w 0x3ec200ac9a923ba 0x410200bc0030d0e 0xbbc1818bd3194e 0x244a00cc07102a6) (w 0x6413d90e31926 0x19d41778015002e 0x23c2d781530e2a 0x402c1eb80110606))) (q (q (w 0x14c00380050d0e 0x402a80610006 0x1840008011001a 0x1d9c00385810cea) (w 0x23c02a86e1035a 0x14c343900b0c2a 0xa2006c0050006 0x191c6988b9703ea)) (q (w 0x40aa008c0710dc2 0x4a462585730dea 0x25f44ba827b0022 0x1a1c80583d7001a) (w 0x143b381ad0c2a 0x14c2c08041000e 0x19d403080550dc2 0x25b2001c6610006)))) (q (q (q (w 0x4064800581de 0xc00940078006 0x24025896c801b 0x1b8400088c9001a) (w 0x2c001896300aa 0x214343896c8013 0x392006c55f0006 0x36001800d0cee)) (q (w 0x173c62591c91455 0x5840af8bd90252 0xf5c5ba861502a6 0x255c33183030402) (w 0x16040208767011e 0x25c4042861512da 0x2c4b1855f0e12 0x1c402a800112be))) (q (q (w 0x1c001800d12ba 0x17ca003c66b0012 0x260008433001e 0x47fc5ff8227111d) (w 0xc40eb88530012 0x1d9c04792670cc6 0xfc4b685810aa6 0x185c3848971010a)) (q (w 0x43358007120e 0xc4b180550dc2 0x1e006855f0016 0x1c4b286750009) (w 0xc5d780030002 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h28 h44 h59 h64 h91 h114 h116 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2598598 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3577,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z783,Z4160,Z783,Z783⟩,(R Z1600 u91 91),Z2388⟩,⟨⟨Z179,Z3859,Z179,Z179⟩,Z962,Z1814,(R u116 (R u114 Z2684 114) 116)⟩,⟨⟨Z484,Z3958,Z484,Z484⟩,Z1199,Z2025,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z618,Z4075,Z618,Z618⟩,(R u85 Z1482 85),Z2255,Z3309⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,Z804,Z1644,Z2421⟩,⟨⟨Z286,Z3896,Z286,Z286⟩,(R u21 Z1044 21),(R u101 Z1889 101),Z2767⟩,⟨⟨Z505,(R Z3986 u91 91),Z505,Z505⟩,Z1227,Z2052,(R u121 Z3137 121)⟩,⟨⟨Z690,Z4099,Z690,Z690⟩,Z1516,(R u37 Z2278 37),Z3331⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R u1 Z92 1),(R u1 Z92 1)⟩,Z820,(R u101 (R u65 Z1692 65) 101),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z344,Z3918,Z344,Z344⟩,(R u85 Z1105 85),(R u101 Z1933 101),Z2811⟩,⟨⟨Z538,Z4027,Z538,Z538⟩,Z1319,Z2117,(R Z3209 u122 122)⟩,⟨⟨Z720,Z4118,Z720,Z720⟩,Z1541,Z2344,Z3436⟩⟩,⟨⟨⟨Z149,Z3764,Z149,Z149⟩,Z920,(R u114 Z1757 114),(R u116 (R u114 Z2579 114) 116)⟩,⟨⟨(R u65 Z449 65),Z3938,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1159 85),(R u101 Z1985 101),Z2859⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4055 u91 91),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1435,(R (R Z2192 u41 41) u44 44),Z3293⟩,⟨⟨Z762,Z4136,Z762,Z762⟩,Z1559,Z2371,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z787,Z4164,Z787,Z787⟩,(R Z1627 u28 28),Z2392⟩,⟨⟨Z183,Z3863,Z183,Z183⟩,(R Z983 u91 91),(R (R Z1839 u44 44) u52 52),(R u116 (R u114 Z2688 114) 116)⟩,⟨⟨Z491,Z3966,Z491,Z491⟩,Z1213,Z2031,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z647,Z4080,Z647,Z647⟩,Z1496,Z2260,Z3314⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R u65 Z62 65),(R u65 Z62 65)⟩,Z808,Z1648,Z2427⟩,⟨⟨Z291,Z3903,Z291,Z291⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R u114 Z2790 114)⟩,⟨⟨Z512,Z3998,Z512,Z512⟩,Z1231,Z2057,Z3158⟩,⟨⟨Z698,Z4103,Z698,Z698⟩,Z1520,(R u101 Z2317 101),Z3378⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,Z827,Z1723,Z2472⟩,⟨⟨Z378,(R Z3924 u91 91),Z378,Z378⟩,(R u85 Z1110 85),(R u101 Z1937 101),Z2832⟩,⟨⟨Z545,Z4037,Z545,Z545⟩,(R Z1336 u122 122),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z724,Z4122,Z724,Z724⟩,Z1545,Z2354,Z3456⟩⟩,⟨⟨⟨Z156,Z3817,Z156,Z156⟩,Z926,Z1771,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z460,Z3944,Z460,Z460⟩,(R u85 Z1169 85),(R u101 Z1995 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z600,(R Z4060 u91 91),Z600,Z600⟩,Z1439,Z2205,Z3297⟩,⟨⟨Z771,Z4140,Z771,Z771⟩,Z1563,Z2375,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,Z791,(R (R Z1631 u28 28) u64 64),Z2412⟩,⟨⟨Z188,Z3874,Z188,Z188⟩,(R (R Z1011 u28 28) u52 52),(R (R Z1844 u44 44) u52 52),(R u116 Z2692 116)⟩,⟨⟨Z497,Z3972,Z497,Z497⟩,Z1218,Z2044,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R Z665 u69 69),Z4084,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1504,Z2264,Z3318⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R u65 Z66 65),(R u65 Z66 65)⟩,Z812,Z1653,Z2437⟩,⟨⟨(R Z298 u69 69),Z3907,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1077 21),Z1905,Z2794⟩,⟨⟨Z517,Z4008,Z517,Z517⟩,Z1288,Z2062,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z704,Z4108,Z704,Z704⟩,Z1530,Z2330,Z3397⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3752,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 (R u65 Z868 65) 85),Z1749,Z2483⟩,⟨⟨Z403,Z3929,Z403,Z403⟩,Z1129,(R u101 Z1941 101),Z2849⟩,⟨⟨(R Z559 u91 91),Z4044,(R Z559 u91 91),(R Z559 u91 91)⟩,(R Z1340 u122 122),Z2158,Z3257⟩,⟨⟨Z736,Z4127,Z736,Z736⟩,Z1549,Z2361,Z3473⟩⟩,⟨⟨⟨Z161,Z3826,Z161,Z161⟩,Z930,Z1796,(R Z2646 u123 123)⟩,⟨⟨Z470,Z3948,Z470,Z470⟩,Z1182,(R u101 Z2000 101),Z2909⟩,⟨⟨Z605,(R Z4064 u91 91),Z605,Z605⟩,(R Z1444 u91 91),(R Z2220 u123 123),Z3301⟩,⟨⟨Z775,Z4151,Z775,Z775⟩,Z1579,Z2379,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,Z795,Z1637,Z2416⟩,⟨⟨Z262,Z3879,Z262,Z262⟩,(R (R Z1015 u28 28) u52 52),(R u116 Z1864 116),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z501,Z3979,Z501,Z501⟩,Z1223,Z2048,(R u116 Z3096 116)⟩,⟨⟨(R Z670 u69 69),Z4090,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1512,Z2268,Z3323⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R u65 Z70 65),(R u65 Z70 65)⟩,Z816,Z1657,(R Z2457 u44 44)⟩,⟨⟨Z334,Z3914,Z334,Z334⟩,(R u21 Z1083 21),(R u37 Z1911 37),(R u114 Z2798 114)⟩,⟨⟨Z521,Z4016,Z521,Z521⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z2100 121),Z3200⟩,⟨⟨Z713,Z4113,Z713,Z713⟩,Z1537,Z2340,Z3427⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R u65 Z129 65),(R u65 Z129 65)⟩,Z897,Z1753,Z2487⟩,⟨⟨(R u1 Z417 1),Z3934,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1142 21),(R u37 Z1961 37),Z2853⟩,⟨⟨(R Z586 u28 28),(R Z4051 u91 91),(R Z586 u28 28),(R Z586 u28 28)⟩,Z1431,(R Z2167 u122 122),(R Z3262 u123 123)⟩,⟨⟨Z751,Z4131,Z751,Z751⟩,Z1554,Z2367,Z3501⟩⟩,⟨⟨⟨Z175,Z3830,Z175,Z175⟩,Z944,Z1800,(R u116 (R u114 Z2677 114) 116)⟩,⟨⟨Z474,Z3952,Z474,Z474⟩,Z1191,Z2017,(R u121 Z2942 121)⟩,⟨⟨Z614,Z4069,Z614,Z614⟩,(R u21 Z1455 21),Z2251,Z3305⟩,⟨⟨Z779,Z4156,Z779,Z779⟩,Z1588,Z2383,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z784,Z4161,Z784,Z784⟩,(R Z1601 u91 91),Z2389⟩,⟨⟨Z180,Z3860,Z180,Z180⟩,Z968,Z1818,(R u116 (R u114 Z2685 114) 116)⟩,⟨⟨Z486,Z3959,Z486,Z486⟩,Z1200,Z2028,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z621,Z4076,Z621,Z621⟩,(R u85 Z1487 85),Z2256,Z3310⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,Z805,Z1645,Z2424⟩,⟨⟨Z287,Z3897,Z287,Z287⟩,(R u21 Z1046 21),(R u101 Z1890 101),Z2768⟩,⟨⟨Z506,Z3992,Z506,Z506⟩,Z1228,Z2053,(R u121 Z3138 121)⟩,⟨⟨Z693,Z4100,Z693,Z693⟩,Z1517,(R (R Z2299 u41 41) u61 61),Z3333⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,(R u1 Z100 1),(R u1 Z100 1)⟩,Z821,(R u101 (R u65 Z1698 65) 101),Z2462⟩,⟨⟨(R Z349 u69 69),Z3919,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1106 85),(R u101 Z1934 101),Z2812⟩,⟨⟨Z539,Z4031,Z539,Z539⟩,Z1322,Z2135,(R Z3210 u122 122)⟩,⟨⟨Z721,Z4119,Z721,Z721⟩,Z1542,Z2345,Z3437⟩⟩,⟨⟨⟨Z150,Z3810,Z150,Z150⟩,(R u114 Z922 114),(R u114 Z1758 114),(R u116 (R u114 Z2580 114) 116)⟩,⟨⟨(R u65 Z450 65),Z3939,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1166 85),(R u101 Z1986 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z592,(R Z4056 u91 91),Z592,Z592⟩,Z1436,Z2197,Z3294⟩,⟨⟨Z764,Z4137,Z764,Z764⟩,Z1560,Z2372,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3604,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z788,Z4165,Z788,Z788⟩,(R (R Z1628 u28 28) u64 64),Z2408⟩,⟨⟨Z184,Z3864,Z184,Z184⟩,(R Z984 u91 91),(R Z1840 u44 44),(R u116 (R u114 Z2689 114) 116)⟩,⟨⟨Z492,Z3969,Z492,Z492⟩,Z1214,Z2033,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z648,Z4081,Z648,Z648⟩,Z1500,Z2261,Z3315⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R u65 Z63 65),(R u65 Z63 65)⟩,Z809,Z1649,Z2428⟩,⟨⟨Z293,Z3904,Z293,Z293⟩,(R u85 Z1065 85),(R u101 Z1898 101),(R u114 Z2791 114)⟩,⟨⟨Z513,Z4000,Z513,Z513⟩,(R u121 Z1268 121),Z2058,Z3178⟩,⟨⟨Z700,Z4104,Z700,Z700⟩,Z1525,(R u101 Z2320 101),Z3380⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R u1 Z836 1) 21),Z1727,Z2473⟩,⟨⟨Z379,Z3925,Z379,Z379⟩,(R u85 Z1111 85),(R u101 Z1938 101),Z2838⟩,⟨⟨Z547,Z4038,Z547,Z547⟩,(R Z1337 u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3245⟩,⟨⟨Z725,Z4123,Z725,Z725⟩,Z1546,Z2356,Z3458⟩⟩,⟨⟨⟨Z158,Z3820,Z158,Z158⟩,(R u114 Z927 114),Z1772,Z2594⟩,⟨⟨Z462,(R Z3945 u91 91),Z462,Z462⟩,(R u85 Z1170 85),(R u101 Z1996 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z602,(R Z4061 u91 91),Z602,Z602⟩,Z1440,Z2214,Z3298⟩,⟨⟨Z772,Z4148,Z772,Z772⟩,Z1565,Z2376,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,Z792,(R (R Z1632 u28 28) u64 64),Z2413⟩,⟨⟨Z190,Z3875,Z190,Z190⟩,(R Z1012 u52 52),(R u116 Z1847 116),(R u116 Z2698 116)⟩,⟨⟨Z498,Z3974,Z498,Z498⟩,Z1219,Z2045,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R Z666 u69 69),Z4085,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1507,Z2265,Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,Z813,Z1654,Z2439⟩,⟨⟨Z300,Z3908,Z300,Z300⟩,(R u21 Z1078 21),(R u37 Z1907 37),Z2795⟩,⟨⟨Z518,Z4011,Z518,Z518⟩,Z1305,Z2063,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z707,Z4110,Z707,Z707⟩,Z1532,Z2332,Z3399⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R u65 Z873 65) 85),(R u114 Z1750 114),Z2484⟩,⟨⟨Z404,Z3930,Z404,Z404⟩,(R u21 Z1130 21),Z1957,Z2850⟩,⟨⟨Z565,Z4047,Z565,Z565⟩,Z1358,Z2161,(R Z3258 u123 123)⟩,⟨⟨Z743,Z4128,Z743,Z743⟩,Z1550,Z2362,Z3488⟩⟩,⟨⟨⟨Z172,Z3827,Z172,Z172⟩,Z936,Z1797,(R u116 (R u114 Z2674 114) 116)⟩,⟨⟨Z471,Z3949,Z471,Z471⟩,Z1187,Z2009,(R u121 Z2939 121)⟩,⟨⟨Z611,Z4065,Z611,Z611⟩,(R Z1445 u91 91),(R Z2221 u123 123),Z3302⟩,⟨⟨Z776,Z4152,Z776,Z776⟩,Z1582,Z2380,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,Z796,Z1638,Z2417⟩,⟨⟨(R Z270 u5 5),Z3880,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1020,Z1866,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z502,Z3980,Z502,Z502⟩,Z1224,Z2049,(R u116 Z3098 116)⟩,⟨⟨Z671,Z4095,Z671,Z671⟩,Z1513,Z2269,Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,Z817,Z1658,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z335,Z3915,Z335,Z335⟩,(R u21 Z1085 21),(R u37 Z1912 37),Z2799⟩,⟨⟨Z522,Z4017,Z522,Z522⟩,(R (R Z1313 u25 25) u58 58),(R u121 Z2102 121),(R Z3205 u122 122)⟩,⟨⟨Z715,Z4114,Z715,Z715⟩,Z1538,Z2341,Z3432⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,Z900,(R u114 Z1754 114),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u65 Z434 65),Z3935,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1156 85),(R u37 Z1969 37),Z2854⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4052 u91 91),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1432,(R Z2168 u122 122),(R Z3263 u123 123)⟩,⟨⟨Z753,Z4132,Z753,Z753⟩,Z1556,Z2368,Z3505⟩⟩,⟨⟨⟨Z176,Z3831,Z176,Z176⟩,Z945,Z1808,(R u116 Z2679 116)⟩,⟨⟨Z475,Z3954,Z475,Z475⟩,Z1193,Z2019,(R u121 Z2943 121)⟩,⟨⟨Z615,Z4070,Z615,Z615⟩,(R u21 Z1461 21),Z2252,Z3306⟩,⟨⟨Z780,Z4157,Z780,Z780⟩,Z1589,Z2385,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z785,Z4162,Z785,Z785⟩,Z1606,Z2390⟩,⟨⟨Z181,Z3861,Z181,Z181⟩,Z972,Z1822,(R u116 (R u114 Z2686 114) 116)⟩,⟨⟨Z488,Z3960,Z488,Z488⟩,Z1201,Z2029,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z622,Z4077,Z622,Z622⟩,(R u85 Z1490 85),Z2258,Z3311⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,Z806,Z1646,Z2425⟩,⟨⟨Z288,Z3899,Z288,Z288⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R Z2776 u50 50)⟩,⟨⟨Z507,Z3994,Z507,Z507⟩,Z1229,Z2054,(R u121 Z3143 121)⟩,⟨⟨Z694,Z4101,Z694,Z694⟩,Z1518,(R u101 Z2304 101),Z3337⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3713,(R u1 Z102 1),(R u1 Z102 1)⟩,Z822,(R u101 (R u65 Z1703 65) 101),Z2463⟩,⟨⟨(R Z352 u69 69),Z3921,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1107 85),(R u101 Z1935 101),Z2813⟩,⟨⟨Z542,Z4032,Z542,Z542⟩,Z1326,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3211⟩,⟨⟨Z722,Z4120,Z722,Z722⟩,Z1543,Z2346,Z3439⟩⟩,⟨⟨⟨Z151,Z3813,Z151,Z151⟩,Z923,Z1760,(R u116 (R u114 Z2583 114) 116)⟩,⟨⟨Z455,Z3940,Z455,Z455⟩,(R u85 Z1167 85),(R u101 Z1987 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z596,(R Z4058 u91 91),Z596,Z596⟩,Z1437,Z2200,Z3295⟩,⟨⟨Z766,Z4138,Z766,Z766⟩,Z1561,Z2373,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3610,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z789,Z4166,Z789,Z789⟩,(R (R Z1629 u28 28) u64 64),Z2409⟩,⟨⟨Z185,Z3866,Z185,Z185⟩,(R Z986 u91 91),(R (R Z1842 u44 44) u52 52),(R u116 Z2690 116)⟩,⟨⟨Z495,Z3970,Z495,Z495⟩,Z1216,Z2042,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z651,Z4082,Z651,Z651⟩,Z1501,Z2262,Z3316⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3658,(R u65 Z64 65),(R u65 Z64 65)⟩,Z810,Z1650,Z2432⟩,⟨⟨(R Z296 u69 69),Z3905,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1066 85),(R u101 Z1901 101),(R u114 Z2792 114)⟩,⟨⟨Z515,Z4003,Z515,Z515⟩,(R u121 Z1271 121),Z2060,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z702,Z4105,Z702,Z702⟩,Z1527,Z2325,Z3390⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R u1 Z842 1) 21),(R Z1735 u50 50),Z2474⟩,⟨⟨Z400,Z3927,Z400,Z400⟩,(R u85 Z1112 85),(R u101 Z1939 101),Z2840⟩,⟨⟨Z551,Z4039,Z551,Z551⟩,(R Z1338 u122 122),(R (R Z2142 u41 41) u58 58),Z3246⟩,⟨⟨Z731,Z4124,Z731,Z731⟩,Z1547,Z2358,Z3460⟩⟩,⟨⟨⟨Z159,Z3823,Z159,Z159⟩,(R u114 Z928 114),Z1788,Z2613⟩,⟨⟨Z463,Z3946,Z463,Z463⟩,(R u85 Z1171 85),(R u101 Z1997 101),Z2889⟩,⟨⟨Z603,(R Z4062 u91 91),Z603,Z603⟩,(R Z1441 u91 91),(R Z2217 u123 123),Z3299⟩,⟨⟨Z773,Z4149,Z773,Z773⟩,Z1570,Z2377,Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3616,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z793,Z1633,Z2414⟩,⟨⟨Z191,Z3876,Z191,Z191⟩,(R (R Z1013 u28 28) u52 52),(R u116 Z1854 116),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z499,Z3977,Z499,Z499⟩,Z1220,Z2046,Z3052⟩,⟨⟨(R Z668 u69 69),Z4086,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1510,Z2266,Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,Z814,Z1655,Z2444⟩,⟨⟨(R Z323 u5 5),Z3909,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1080 21),(R u37 Z1908 37),(R u114 Z2796 114)⟩,⟨⟨Z519,Z4012,Z519,Z519⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u121 Z2093 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z709,Z4111,Z709,Z709⟩,Z1533,Z2333,Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,Z883,Z1751,Z2485⟩,⟨⟨Z405,Z3931,Z405,Z405⟩,(R u21 Z1131 21),Z1958,Z2851⟩,⟨⟨Z567,Z4049,Z567,Z567⟩,(R u59 Z1359 59),(R Z2164 u122 122),(R Z3259 u123 123)⟩,⟨⟨Z745,Z4129,Z745,Z745⟩,Z1552,Z2365,Z3491⟩⟩,⟨⟨⟨Z173,Z3828,Z173,Z173⟩,Z941,Z1798,(R u116 (R u114 Z2675 114) 116)⟩,⟨⟨Z472,Z3950,Z472,Z472⟩,Z1188,Z2011,(R u121 Z2940 121)⟩,⟨⟨Z612,Z4067,Z612,Z612⟩,Z1447,(R Z2222 u123 123),Z3303⟩,⟨⟨Z777,Z4153,Z777,Z777⟩,Z1583,Z2381,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,Z797,Z1641,Z2418⟩,⟨⟨Z284,Z3881,Z284,Z284⟩,Z1027,(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z503,Z3984,Z503,Z503⟩,Z1225,Z2050,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z672,Z4097,Z672,Z672⟩,Z1514,Z2271,Z3327⟩⟩,⟨⟨⟨Z87,Z3691,Z87,Z87⟩,Z818,(R u37 (R u1 Z1666 1) 37),(R Z2459 u64 64)⟩,⟨⟨Z336,Z3916,Z336,Z336⟩,(R u85 Z1103 85),(R u37 Z1913 37),Z2803⟩,⟨⟨Z524,(R Z4018 u91 91),Z524,Z524⟩,(R (R Z1314 u28 28) u58 58),(R u121 Z2106 121),(R Z3206 u122 122)⟩,⟨⟨Z718,Z4115,Z718,Z718⟩,Z1539,Z2342,Z3433⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,(R Z906 u50 50),(R u114 Z1755 114),(R u116 (R u114 Z2570 114) 116)⟩,⟨⟨(R u65 Z437 65),Z3936,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1157 85),(R u37 Z1970 37),Z2855⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4053 u91 91),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1433,(R Z2169 u122 122),Z3291⟩,⟨⟨Z754,Z4134,Z754,Z754⟩,Z1557,Z2369,Z3508⟩⟩,⟨⟨⟨Z177,Z3832,Z177,Z177⟩,Z946,Z1809,(R u116 Z2680 116)⟩,⟨⟨Z478,Z3956,Z478,Z478⟩,Z1195,Z2022,(R u121 Z2944 121)⟩,⟨⟨Z616,Z4072,Z616,Z616⟩,(R u85 Z1475 85),Z2253,Z3307⟩,⟨⟨Z781,Z4158,Z781,Z781⟩,Z1595,Z2386,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3601,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z786,Z4163,Z786,Z786⟩,Z1608,Z2391⟩,⟨⟨Z182,Z3862,Z182,Z182⟩,Z981,Z1825,(R u116 (R u114 Z2687 114) 116)⟩,⟨⟨Z489,(R Z3965 u91 91),Z489,Z489⟩,Z1202,Z2030,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z645,Z4078,Z645,Z645⟩,(R u85 Z1493 85),Z2259,Z3312⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R u1 Z45 1),(R u1 Z45 1)⟩,Z807,Z1647,Z2426⟩,⟨⟨Z290,(R Z3902 u91 91),Z290,Z290⟩,(R u85 Z1060 85),(R u101 Z1894 101),(R Z2778 u50 50)⟩,⟨⟨Z510,Z3996,Z510,Z510⟩,Z1230,Z2055,(R u121 Z3144 121)⟩,⟨⟨Z697,Z4102,Z697,Z697⟩,Z1519,(R u101 Z2311 101),Z3339⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3715,(R u1 Z103 1),(R u1 Z103 1)⟩,Z823,Z1712,Z2470⟩,⟨⟨Z353,Z3923,Z353,Z353⟩,(R u85 Z1108 85),(R u101 Z1936 101),Z2815⟩,⟨⟨Z543,(R Z4034 u91 91),Z543,Z543⟩,Z1331,(R (R Z2139 u41 41) u44 44),Z3231⟩,⟨⟨Z723,Z4121,Z723,Z723⟩,Z1544,Z2348,Z3454⟩⟩,⟨⟨⟨Z155,Z3816,Z155,Z155⟩,(R u114 Z924 114),Z1765,(R u114 Z2586 114)⟩,⟨⟨Z459,Z3942,Z459,Z459⟩,(R u85 Z1168 85),(R u101 Z1988 101),(R Z2882 u52 52)⟩,⟨⟨Z597,(R Z4059 u91 91),Z597,Z597⟩,Z1438,Z2203,Z3296⟩,⟨⟨Z767,Z4139,Z767,Z767⟩,Z1562,Z2374,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z790,Z4167,Z790,Z790⟩,(R Z1630 u64 64),Z2411⟩,⟨⟨Z187,Z3868,Z187,Z187⟩,Z989,(R (R Z1843 u44 44) u52 52),(R u116 Z2691 116)⟩,⟨⟨Z496,Z3971,Z496,Z496⟩,Z1217,Z2043,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z654,Z4083,Z654,Z654⟩,Z1503,Z2263,Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3660,(R u65 Z65 65),(R u65 Z65 65)⟩,Z811,Z1652,Z2435⟩,⟨⟨(R Z297 u69 69),Z3906,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 (R Z1904 u69 69) 101),Z2793⟩,⟨⟨Z516,Z4004,Z516,Z516⟩,(R Z1282 u91 91),Z2061,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z703,Z4107,Z703,Z703⟩,Z1529,Z2329,Z3395⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3746,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R u65 Z862 65) 85),(R Z1737 u50 50),Z2482⟩,⟨⟨Z401,Z3928,Z401,Z401⟩,Z1128,(R u101 Z1940 101),Z2841⟩,⟨⟨Z556,Z4043,Z556,Z556⟩,(R Z1339 u122 122),(R (R Z2143 u44 44) u58 58),Z3247⟩,⟨⟨Z734,Z4126,Z734,Z734⟩,Z1548,Z2359,Z3467⟩⟩,⟨⟨⟨Z160,Z3825,Z160,Z160⟩,(R u114 Z929 114),Z1791,(R u116 Z2626 116)⟩,⟨⟨Z469,Z3947,Z469,Z469⟩,Z1180,(R u101 Z1998 101),(R u116 Z2892 116)⟩,⟨⟨Z604,(R Z4063 u91 91),Z604,Z604⟩,(R Z1442 u91 91),(R Z2219 u123 123),Z3300⟩,⟨⟨Z774,Z4150,Z774,Z774⟩,Z1572,Z2378,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,Z794,Z1635,Z2415⟩,⟨⟨Z261,Z3878,Z261,Z261⟩,(R (R Z1014 u28 28) u52 52),(R u116 Z1863 116),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z500,Z3978,Z500,Z500⟩,Z1222,Z2047,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4089,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1511,Z2267,Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,(R u65 Z69 65),(R u65 Z69 65)⟩,Z815,Z1656,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z331,Z3911,Z331,Z331⟩,(R u21 Z1081 21),(R u37 Z1910 37),(R u114 Z2797 114)⟩,⟨⟨Z520,Z4014,Z520,Z520⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u121 Z2096 121),Z3192⟩,⟨⟨Z710,Z4112,Z710,Z710⟩,Z1536,Z2335,Z3424⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,Z894,(R u114 Z1752 114),Z2486⟩,⟨⟨(R u1 Z408 1),Z3933,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1140 21),(R u37 Z1960 37),Z2852⟩,⟨⟨Z576,(R Z4050 u91 91),Z576,Z576⟩,(R (R Z1362 u25 25) u28 28),(R Z2166 u122 122),(R Z3260 u123 123)⟩,⟨⟨Z746,Z4130,Z746,Z746⟩,Z1553,Z2366,Z3495⟩⟩,⟨⟨⟨Z174,Z3829,Z174,Z174⟩,Z943,Z1799,(R u116 (R u114 Z2676 114) 116)⟩,⟨⟨Z473,Z3951,Z473,Z473⟩,Z1189,Z2016,(R u121 Z2941 121)⟩,⟨⟨Z613,Z4068,Z613,Z613⟩,(R u21 Z1449 21),Z2250,Z3304⟩,⟨⟨Z778,Z4154,Z778,Z778⟩,Z1587,Z2382,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,Z798,Z1642,Z2420⟩,⟨⟨Z285,Z3895,Z285,Z285⟩,Z1036,(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨Z504,(R Z3985 u91 91),Z504,Z504⟩,Z1226,Z2051,(R u121 Z3132 121)⟩,⟨⟨Z688,Z4098,Z688,Z688⟩,Z1515,Z2275,Z3328⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,Z819,(R u37 (R u1 Z1672 1) 37),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z343,Z3917,Z343,Z343⟩,(R u85 Z1104 85),(R u101 Z1932 101),Z2806⟩,⟨⟨Z529,Z4023,Z529,Z529⟩,Z1315,(R u121 Z2109 121),(R Z3207 u122 122)⟩,⟨⟨Z719,Z4117,Z719,Z719⟩,Z1540,Z2343,Z3434⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,(R Z908 u50 50),Z1756,(R u114 Z2573 114)⟩,⟨⟨(R u65 Z443 65),Z3937,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1158 85),(R u37 Z1972 37),Z2858⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4054 u91 91),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1434,Z2170,Z3292⟩,⟨⟨Z756,Z4135,Z756,Z756⟩,Z1558,Z2370,Z3509⟩⟩,⟨⟨⟨Z178,Z3854,Z178,Z178⟩,Z959,Z1811,(R u116 Z2683 116)⟩,⟨⟨Z479,Z3957,Z479,Z479⟩,Z1197,Z2023,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z617,Z4073,Z617,Z617⟩,(R u85 Z1481 85),Z2254,Z3308⟩,⟨⟨Z782,Z4159,Z782,Z782⟩,Z1599,Z2387,Z3574⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
