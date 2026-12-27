import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16644333688) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 8855446076609906966728) (lf 9445818464107210014896)) (node (node (lf 96216999387271) (lf 1925315) (lf 96216999387271) (lf 96216999387271)) (lf 66524279136297) (lf 68725987057741) (lf 141304359002337)) (node (node (lf 33537050976269) (lf 16912449643) (lf 33537050976269) (lf 33537050976269)) (lf 104466222547104) (lf 1153045214564942032) (lf 3342667)) (node (lf 8412526037914533249156) (lf 1044949476249747652) (lf 132506789388457) (lf 138548129792016))) (node (node (node (lf 11074084997) (lf 15771959336) (lf 11074084997) (lf 11074084997)) (lf 62125695639569) (lf 1531274456747122708) (lf 1040487)) (node (node (lf 10403094675) (lf 131954818023496) (lf 10403094675) (lf 10403094675)) (lf 68723570745373) (lf 139103053717709) (lf 17249018081)) (node (lf 999903581619609742) (lf 46734143692805) (lf 130307497435301) (lf 3424613)) (node (lf 8486322024707362447522) (lf 1679437) (lf 1941739) (lf 10469859356))) (node (node (node (lf 13356032135) (lf 131953475846196) (lf 13356032135) (lf 13356032135)) (lf 12550840499) (lf 14899929298) (lf 17114816731)) (node (node (lf 14295474325) (lf 126458199326806) (lf 14295474325) (lf 14295474325)) (lf 139100905906333) (lf 69825498701903) (lf 3522845)) (node (lf 10805813393) (lf 8412670172895966150788) (lf 1908841) (lf 3473785)) (node (lf 97318121808009) (lf 14966989007) (lf 130307497500845) (lf 15771877406))) (node (node (node (lf 13490069641) (lf 138550679928886) (lf 13490069641) (lf 13490069641)) (lf 99517816152213) (lf 14832853203) (lf 1139548160517701820)) (node (node (lf 10738630792) (lf 15301697636) (lf 10738630792) (lf 10738630792)) (lf 140200551866551) (lf 140202699579551) (lf 3473719)) (node (lf 1351717) (lf 127008023044231) (lf 66528037642313) (lf 9663963152)) (node (lf 1925307) (lf 53331750363153) (lf 140203773255855) (lf 14227767331)))) (node (node (node (node (lf 1597573) (lf 17046986878) (lf 1597573) (lf 1597573)) (lf 11879702671) (lf 8855446076609906933904) (lf 9445818463007429755056)) (node (node (lf 927837190414786694) (lf 16644595832) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819341499) (lf 123709890978005) (lf 17249067257)) (node (node (lf 121506572181645) (lf 136355548954736) (lf 121506572181645) (lf 121506572181645)) (lf 140750240481440) (lf 15504023779) (lf 3473749)) (node (lf 30239321546759) (lf 1044949476249731208) (lf 136905372803273) (lf 10940022812))) (node (node (node (lf 13221601413) (lf 139649252048936) (lf 13221601413) (lf 13221601413)) (lf 16174686383) (lf 121510330785989) (lf 843831)) (node (node (lf 945853788618653843) (lf 117661971955796) (lf 945853788618653843) (lf 945853788618653843)) (lf 103916399665309) (lf 9298167940976811344076) (lf 3187075)) (node (lf 53328528793629) (lf 125907840344261) (lf 1062975421309026468) (lf 3408231)) (node (lf 31339370061861) (lf 14027432077) (lf 1941613) (lf 138548935098396))) (node (node (node (lf 40134926016521) (lf 12214362166) (lf 40134926016521) (lf 40134926016521)) (lf 6863008549520194945170) (lf 53332287348821) (lf 2072701)) (node (node (lf 99516339626117) (lf 136353804124246) (lf 99516339626117) (lf 99516339626117)) (lf 34638307647519) (lf 123710025195735) (lf 3506473)) (node (lf 15100813469) (lf 56630687899719) (lf 57731273498665) (lf 3219847)) (node (lf 1044931881915957412) (lf 16040714439) (lf 1957999) (lf 139648580960286))) (node (node (node (lf 42333143965709) (lf 14227767363) (lf 42333143965709) (lf 42333143965709)) (lf 846776247694688404) (lf 16846151899) (lf 141304358887647)) (node (node (lf 10738630792) (lf 138553766936676) (lf 10738630792) (lf 10738630792)) (lf 140200551833759) (lf 9371950412022486253726) (lf 3547567)) (node (lf 99517413531813) (lf 1646665) (lf 132506789404901) (lf 100065222246416)) (node (lf 11879686309) (lf 132505178595529) (lf 9372022478413690945710) (lf 15033172003)))) (node (node (node (node (lf 1335443) (lf 13087604776) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 14295916691) (lf 1859795)) (node (node (lf 114910844559497) (lf 17047249022) (lf 114910844559497) (lf 114910844559497)) (lf 12819325083) (lf 121510733455517) (lf 141304224751857)) (node (node (lf 8117414157133615890572) (lf 139654620758136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 581699) (lf 1603340847951945796) (lf 3375457)) (node (lf 127005338443943) (lf 1794253) (lf 9150666052579048063176) (lf 10469531676))) (node (node (node (lf 1105927) (lf 109963242962996) (lf 1105927) (lf 1105927)) (lf 11879686289) (lf 120960574963908) (lf 17181909224)) (node (node (lf 46732801122309) (lf 14227955796) (lf 46732801122309) (lf 46732801122309)) (lf 12685058205) (lf 9298154428528259072156) (lf 3326211)) (node (lf 10805829789) (lf 125907571875973) (lf 131407277777063) (lf 3441009)) (node (lf 89464347826474012186542088) (lf 15906611405) (lf 139104396091621) (lf 98966650126366))) (node (node (node (lf 13490004103) (lf 117659958689846) (lf 13490004103) (lf 13490004103)) (lf 31339638464533) (lf 66526963769431) (lf 1711436585126035516)) (node (node (lf 30238650327059) (lf 126458870415456) (lf 30238650327059) (lf 30238650327059)) (lf 17114325179) (lf 123710025162911) (lf 3309867)) (node (lf 15100813457) (lf 127007486189767) (lf 66527500755017) (lf 3473789)) (node (lf 10994736881380318609442) (lf 16040714383) (lf 110621361574202983892762670) (lf 12080930868))) (node (node (node (lf 95118293082253) (lf 15033172035) (lf 95118293082253) (lf 95118293082253)) (lf 105015642841255) (lf 9224371956933029675162) (lf 140203773386943)) (node (node (lf 102815008792731) (lf 131956831289446) (lf 102815008792731) (lf 102815008792731)) (lf 12819341473) (lf 12986944728738600517664) (lf 3408201)) (node (lf 125906229469349) (lf 99135754527523827993837576) (lf 136905372803303) (lf 116557896908816)) (node (lf 12684992677) (lf 123709085556937) (lf 13577312605488242360368) (lf 15435874339)))) (node (node (node (node (lf 1409359877) (lf 123156577386536) (lf 1409359877) (lf 1409359877)) (lf 8781505959783715618958) (lf 1744981) (lf 1040505)) (node (node (lf 7674638256168252850312) (lf 125357748158536) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723570860085) (lf 123709890928797) (lf 17249050865)) (node (lf 122608365609119) (lf 1859779) (lf 130307497681061) (lf 3490145)) (node (lf 100617059360903) (lf 1925327) (lf 9150666052579047833768) (lf 117658213859356))) (node (node (node (lf 11208302727) (lf 125356405981236) (lf 11208302727) (lf 11208302727)) (lf 132503030800529) (lf 120960574849172) (lf 17181909224)) (node (node (lf 99516339626131) (lf 138552693194836) (lf 99516339626131) (lf 99516339626131)) (lf 16980091037) (lf 53332690034719) (lf 3547567)) (node (lf 1319071) (lf 125908377182341) (lf 1071984270166999206) (lf 3539313)) (node (lf 128104447402149) (lf 1695823) (lf 139104396091565) (lf 116558836432926))) (node (node (node (lf 11342520453) (lf 12214689846) (lf 11342520453) (lf 11342520453)) (lf 1387139475112755220) (lf 66526426865737) (lf 141304224522429)) (node (node (lf 47832446984199) (lf 136354475212896) (lf 47832446984199) (lf 47832446984199)) (lf 12819226783) (lf 122610245099679) (lf 3473717)) (node (lf 1351843) (lf 127007083520135) (lf 62129454227497) (lf 3383707)) (node (lf 1433763) (lf 62128917192783) (lf 140203907735759) (lf 1335363))) (node (node (node (lf 774704907479523460) (lf 15435874371) (lf 774704907479523460) (lf 774704907479523460)) (lf 12752183462) (lf 68725718605909) (lf 1153061708313116862)) (node (node (lf 981886983952629915) (lf 16107044971) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685025441) (lf 123710025212113) (lf 3539273)) (node (lf 125905692565637) (lf 110514274869385) (lf 136904835915945) (lf 9664552976)) (node (lf 15906349229) (lf 123709085556881) (lf 132507192107185) (lf 1925283))))) (node (node (node (node (node (lf 1106053) (lf 16912449571) (lf 1106053) (lf 1106053)) (lf 7449468967) (lf 8265082710607389065360) (lf 8892402629997261095088)) (node (node (lf 113809185431687) (lf 16107044931) (lf 113809185431687) (lf 113809185431687)) (lf 66524279119913) (lf 68725987057693) (lf 17249067261)) (node (node (lf 85837127663781805736280084) (lf 16913358972) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140750240579760) (lf 1153045214564941984) (lf 3375445)) (node (lf 8412526040113556504708) (lf 936859236700815496) (lf 136904835899593) (lf 139647641436176))) (node (node (node (lf 13221568645) (lf 131952670539816) (lf 13221568645) (lf 13221568645)) (lf 11879702697) (lf 1531272257522401300) (lf 1040471)) (node (node (lf 12013707411) (lf 136352864600136) (lf 12013707411) (lf 12013707411)) (lf 12685107381) (lf 121510330736797) (lf 17248952545)) (node (lf 999903581552459918) (lf 55531042086981) (lf 1062977070778040516) (lf 3457381)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 1958123) (lf 15771861020))) (node (node (node (lf 891803995215036551) (lf 136351522422836) (lf 891803995215036551) (lf 891803995215036551)) (lf 12148170899) (lf 14430126278) (lf 17114816699)) (node (node (lf 12147925125) (lf 14362173526) (lf 12147925125) (lf 12147925125)) (lf 9298010295745849426076) (lf 53332689936415) (lf 3293473)) (node (lf 1319069) (lf 1630279) (lf 62129454243941) (lf 3506553)) (node (lf 128104984289445) (lf 16040730831) (lf 9298240007368016167084) (lf 131951999451166))) (node (node (node (lf 13490266249) (lf 139650191573046) (lf 13490266249) (lf 13490266249)) (lf 103366241173668) (lf 16846135515) (lf 1153060608667254972)) (node (node (lf 1310868) (lf 15772450916) (lf 1310868) (lf 1310868)) (lf 140200551866527) (lf 140202699514015) (lf 3506487)) (node (lf 29139809902597) (lf 7896134315035445444742) (lf 66528037642281) (lf 10939924496)) (node (lf 1053944579064430754) (lf 62127843385361) (lf 9372026984762366017742) (lf 14228414548)))) (node (node (node (node (lf 1204359) (lf 98967321215016) (lf 1204359) (lf 1204359)) (lf 16040468655) (lf 8855446076609772716176) (lf 2056419)) (node (node (lf 927837191354318991) (lf 16912449603) (lf 927837191354318991) (lf 927837191354318991)) (lf 12685107379) (lf 139103322218715) (lf 141304358904033)) (node (node (lf 6936696433977169445004) (lf 138554572243056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140750106263712) (lf 8634112179769926238370) (lf 3490133)) (node (lf 56628540153895) (lf 12175328519692063703106) (lf 136905372803241) (lf 92369446043676))) (node (node (node (lf 11074183301) (lf 100067638165556) (lf 11074183301) (lf 11074183301)) (lf 11879686313) (lf 121510330785941) (lf 712759)) (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (lf 139100906021045) (lf 8265136760400524181660) (lf 3195139)) (node (lf 53328528793617) (lf 112713432342661) (lf 1062977070777794724) (lf 3342703)) (node (lf 26940786647049) (lf 14832738501) (lf 68727060930661) (lf 139648446742556))) (node (node (node (lf 9731907719) (lf 13087719478) (lf 9731907719) (lf 9731907719)) (lf 1482805) (lf 48934106603593) (lf 208915598770268)) (node (node (lf 117108525670533) (lf 138552827412566) (lf 117108525670533) (lf 117108525670533)) (lf 69823216672799) (lf 140202833862875) (lf 3522857)) (node (lf 1319057) (lf 47833655336967) (lf 66528037642343) (lf 3391869)) (node (lf 1044928033423917192) (lf 13893165199) (lf 69826572574823) (lf 11274616867))) (node (node (node (lf 9887797121270329483268) (lf 14228676692) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 103366241058964) (lf 14967070875) (lf 141304358887615)) (node (node (lf 32437673631771) (lf 139653278580836) (lf 32437673631771) (lf 32437673631771)) (lf 140200551768223) (lf 1843297) (lf 3178821)) (node (lf 95119098552453) (lf 40136939708425) (lf 136904835916005) (lf 9664225296)) (node (lf 12685025453) (lf 114912858284177) (lf 1974385) (lf 15033720928)))) (node (node (node (node (lf 1597587) (lf 109962437656616) (lf 1597587) (lf 1597587)) (lf 12819226767) (lf 14698602707) (lf 1859763)) (node (node (lf 6493974569610265067656) (lf 116561655005256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16845889723) (lf 139103053766813) (lf 141304224751841)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (lf 1614019) (lf 1603340847951945764) (lf 3408225)) (node (lf 100616656707719) (lf 1925325) (lf 9150666052579048063144) (lf 13087506460))) (node (node (node (lf 4764803079) (lf 116560312827956) (lf 4764803079) (lf 4764803079)) (lf 16174686381) (lf 120960574963860) (lf 17181909224)) (node (node (lf 10537312403) (lf 15772319828) (lf 10537312403) (lf 10537312403)) (lf 16980091061) (lf 9298167940976408625308) (lf 3350935)) (node (lf 88521357631633) (lf 125908377247941) (lf 128108608413863) (lf 3457393)) (node (lf 89464347826477860678582280) (lf 14832738445) (lf 132507057823949) (lf 100066161770526))) (node (node (node (lf 9731907717) (lf 123157516910646) (lf 9731907717) (lf 9731907717)) (lf 33538661720085) (lf 66526426882121) (lf 1711436585126035516)) (node (node (lf 47832446984211) (lf 15033262176) (lf 47832446984211) (lf 47832446984211)) (lf 12819292335) (lf 140202833862863) (lf 3326251)) (node (lf 1335331) (lf 113812943986823) (lf 66527500754985) (lf 3506557)) (node (lf 1433773) (lf 1712209) (lf 140203907735783) (lf 12214255651))) (node (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (lf 104465887019174) (lf 1810525) (lf 1153061709118554334)) (node (node (lf 120407194837147) (lf 136354877866086) (lf 120407194837147) (lf 120407194837147)) (lf 17248542909) (lf 12986944728738600452128) (lf 3424585)) (node (lf 125905424130181) (lf 99135754527527676485877768) (lf 132506789404873) (lf 117657408552976)) (node (lf 11611185293) (lf 132505178579145) (lf 13577312604388730732592) (lf 15436374118)))) (node (node (node (node (lf 4630585349) (lf 125355600674856) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 51133264076869) (lf 991335)) (node (node (lf 7674638256168252833928) (lf 126457259802696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570860061) (lf 139103322218701) (lf 17249050849)) (node (lf 855771900802187406) (lf 1613893) (lf 125909316706469) (lf 3514795)) (node (lf 127005875364007) (lf 1794243) (lf 9150666052578913616040) (lf 123155772080156))) (node (node (node (lf 13355786375) (lf 126455917625396) (lf 13355786375) (lf 13355786375)) (lf 16174686353) (lf 1761367) (lf 17114833147)) (node (node (lf 117110136283283) (lf 139652204838996) (lf 117110136283283) (lf 117110136283283)) (lf 103915996946589) (lf 53332690001999) (lf 3178765)) (node (lf 15100813471) (lf 7822338331541218279556) (lf 1044962122311188646) (lf 3408249)) (node (lf 97318121824393) (lf 6376005711) (lf 132507057627309) (lf 117658348077086))) (node (node (node (lf 13490004101) (lf 15772074038) (lf 13490004101) (lf 13490004101)) (lf 1387141674136010772) (lf 66526963769417) (lf 1153060609606910172)) (node (node (lf 10256632915856606773254) (lf 138553498501216) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 17114325167) (lf 140202699612319) (lf 3506485)) (node (lf 1368227) (lf 127008023109831) (lf 66527500738633) (lf 3408255)) (node (lf 1532079) (lf 53331750395977) (lf 140203907735727) (lf 1597603))) (node (node (node (lf 918828891648401540) (lf 15436636262) (lf 918828891648401540) (lf 918828891648401540)) (lf 104465887019174) (lf 53332555767885) (lf 1148555359906676926)) (node (node (lf 981886983818403986) (lf 16108052592) (lf 981886983818403986) (lf 981886983818403986)) (lf 17248526513) (lf 141302345490593) (lf 3162443)) (node (lf 125906229436549) (lf 128106595147913) (lf 128108608430249) (lf 15771762704)) (node (lf 15906218125) (lf 132505178579089) (lf 132507192074417) (lf 16107044899))))) (node (node (node (node (node (lf 1204357) (lf 16912769148) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 8855378520966094717072) (lf 9445818464107209818288)) (node (node (lf 96217938927759) (lf 16107724912) (lf 96217938927759) (lf 96217938927759)) (lf 1405189058262908968) (lf 68725718556749) (lf 141304358969585)) (node (node (lf 85837127663781805736230924) (lf 17046683755) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140750240579744) (lf 1153045214564843680) (lf 3391829)) (node (lf 1368103) (lf 1044945627757707400) (lf 136904835899561) (lf 86871887822876))) (node (node (node (lf 10000375941) (lf 136350717116456) (lf 10000375941) (lf 10000375941)) (lf 132503030849705) (lf 1531274456545656852) (lf 1040439)) (node (node (lf 14161191059) (lf 138551887888456) (lf 14161191059) (lf 14161191059)) (lf 12685107357) (lf 139103053717661) (lf 9482770506747171700960)) (node (lf 1318945) (lf 97926681079912863791333380) (lf 1062977070778040484) (lf 3506533)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 1925347) (lf 131951865233436))) (node (node (node (lf 1122313) (lf 138550545711156) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 14899929286) (lf 16846119099)) (node (node (lf 14295408773) (lf 15772336214) (lf 14295408773) (lf 14295408773)) (lf 1564735) (lf 69825498701855) (lf 3408169)) (node (lf 15100813469) (lf 47834058006599) (lf 66527500755045) (lf 3539321)) (node (lf 128104447385737) (lf 14027448463) (lf 8855504637150434525356) (lf 136350046027806))) (node (node (node (lf 7379454313395251101828) (lf 13422362691) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 103366241173652) (lf 14832853147) (lf 2089087)) (node (node (lf 1212552) (lf 131956697071716) (lf 1212552) (lf 1212552)) (lf 105015642808479) (lf 8265145767599913156766) (lf 3326265)) (node (lf 55528894308389) (lf 8486430125394151096454) (lf 62129453998121) (lf 92368640737296)) (node (lf 1417261) (lf 62128917192721) (lf 8855513644349823500462) (lf 14362001443)))) (node (node (node (node (lf 1335431) (lf 100066832859176) (lf 1335431) (lf 1335431)) (lf 12819226791) (lf 14430150867) (lf 2056403)) (node (node (lf 927837191354310790) (lf 16913031292) (lf 927837191354310790) (lf 927837191354310790)) (lf 12685107355) (lf 123709890977949) (lf 17249067249)) (node (node (lf 8117414157133615939732) (lf 139654083887216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1597507) (lf 1876069) (lf 3359063)) (node (lf 100617059377319) (lf 1695949) (lf 132506789159081) (lf 98966515908636))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (lf 97318390276241) (lf 117112149942421) (lf 2039929)) (node (node (lf 46732801122323) (lf 125358553464916) (lf 46732801122323) (lf 46732801122323)) (lf 139100906021021) (lf 9298167940976811344028) (lf 3227907)) (node (lf 53328528777233) (lf 125908377215173) (lf 1892455) (lf 3375473)) (node (lf 89464347826477860678582308) (lf 15906480325) (lf 68727060930637) (lf 10940039198))) (node (node (node (lf 92918464454791) (lf 109963377180726) (lf 92918464454791) (lf 92918464454791)) (lf 33538930286629) (lf 66526426882133) (lf 208915598770236)) (node (node (lf 117110136283269) (lf 139652339056726) (lf 117110136283269) (lf 117110136283269)) (lf 12819325111) (lf 123710025162959) (lf 3162411)) (node (lf 15100813457) (lf 98531217821735768159698950) (lf 62129454243913) (lf 3416479)) (node (lf 1044931881915957384) (lf 16040845519) (lf 62129856897071) (lf 11275624488))) (node (node (node (lf 86321394720901) (lf 14362001475) (lf 86321394720901) (lf 86321394720901)) (lf 1499191) (lf 14698569883) (lf 141304358756543)) (node (node (lf 50029859676187) (lf 15435915366) (lf 50029859676187) (lf 50029859676187)) (lf 9371806279240076607646) (lf 12986944728738600517712) (lf 3342663)) (node (lf 125905692598437) (lf 99135754527527676485877828) (lf 128108608659657) (lf 13087408144)) (node (lf 11879686285) (lf 132506252353743) (lf 13577312605488510992464) (lf 15301640227)))) (node (node (node (node (lf 873787397950718084) (lf 116559507521576) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040583343) (lf 14430134419) (lf 1728691)) (node (node (lf 7674566190327676371080) (lf 117661166649416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9224227824150620029082) (lf 123709890928845) (lf 17249050873)) (node (lf 52229017165847) (lf 1630403) (lf 1603338648727093284) (lf 3440993)) (node (lf 127005875314855) (lf 1695939) (lf 8855486620552901755048) (lf 109961632350236))) (node (node (node (lf 4765048839) (lf 117659824472116) (lf 4765048839) (lf 4765048839)) (lf 11879653521) (lf 117112082825364) (lf 2097401)) (node (node (lf 12147925139) (lf 131955623329876) (lf 12147925139) (lf 12147925139)) (lf 12684992669) (lf 1826911) (lf 3416479)) (node (lf 10805829789) (lf 117111747289221) (lf 131407143297191) (lf 3482023)) (node (lf 89464347826477860678565896) (lf 15906480269) (lf 132507057823917) (lf 10603749406))) (node (node (node (lf 92918464454789) (lf 125356540198966) (lf 92918464454789) (lf 92918464454789)) (lf 1387141674337476644) (lf 53332287332425) (lf 141304224768221)) (node (node (lf 30238650327047) (lf 15772418144) (lf 30238650327047) (lf 30238650327047)) (lf 12819292319) (lf 140202833862815) (lf 3391797)) (node (lf 303139) (lf 127008023060679) (lf 66528037642341) (lf 3539325)) (node (lf 1532077) (lf 53331750412361) (lf 132507192058063) (lf 12215148598))) (node (node (node (lf 112711552868493) (lf 15301640259) (lf 112711552868493) (lf 112711552868493)) (lf 12752183474) (lf 53332555817045) (lf 1153061709118554302)) (node (node (lf 837756402579759250) (lf 138553901154406) (lf 837756402579759250) (lf 837756402579759250)) (lf 17248542897) (lf 12986944728738332016672) (lf 3457353)) (node (lf 99517413499013) (lf 99135754527527676485861384) (lf 132506789404841) (lf 123154966773776)) (node (lf 15906218149) (lf 114912724066449) (lf 141303419363565) (lf 1925155)))) (node (node (node (node (lf 9463472261) (lf 126455112319016) (lf 9463472261) (lf 9463472261)) (lf 62125695688745) (lf 1531274456747122756) (lf 991319)) (node (node (lf 1204243) (lf 13422649416) (lf 1204243) (lf 1204243)) (lf 68723570810925) (lf 123709890863261) (lf 141303956250849)) (node (lf 999887088878043278) (lf 46734412161093) (lf 130307766132901) (lf 3539297)) (node (lf 127005875298439) (lf 1925339) (lf 893035) (lf 125354795368476))) (node (node (node (lf 11208351879) (lf 12080472116) (lf 11208351879) (lf 11208351879)) (lf 8855234388183685070992) (lf 12617996333166656798742) (lf 16980599003)) (node (node (lf 10537312389) (lf 123159664394326) (lf 10537312389) (lf 10537312389)) (lf 139100905971885) (lf 69825498701911) (lf 3522833)) (node (lf 10805829777) (lf 8412634141899923931268) (lf 1071984270166769830) (lf 3424633)) (node (lf 128104984289447) (lf 7449862223) (lf 139104127590605) (lf 125354929586206))) (node (node (node (lf 110512261111941) (lf 131953610063926) (lf 110512261111941) (lf 110512261111941)) (lf 11363464596172608667668) (lf 1794139) (lf 1153060609606910140)) (node (node (lf 10805747849) (lf 139653010145376) (lf 10805747849) (lf 10805747849)) (lf 17114325151) (lf 140202699579599) (lf 3522869)) (node (lf 1466531) (lf 118211393151111) (lf 66527500738601) (lf 85771570872336)) (node (lf 1925295) (lf 62128917192781) (lf 140203773452495) (lf 13422362659))) (node (node (node (lf 918828892453707908) (lf 1925187) (lf 918828892453707908) (lf 918828892453707908)) (lf 31339772813353) (lf 68725987057749) (lf 141304359002361)) (node (node (lf 981886983952621714) (lf 16643981419) (lf 981886983952621714) (lf 981886983952621714)) (lf 17248526497) (lf 141302345474257) (lf 3244363)) (node (lf 6641602578041397330052) (lf 128107132035269) (lf 136905372803301) (lf 131951059927056)) (node (lf 8707709976289488437388) (lf 132506252353737) (lf 141303419314385) (lf 16107462768))))) (node (node (node (node (node (lf 1335429) (lf 17046683683) (lf 1335429) (lf 1335429)) (lf 12819243183) (lf 8855446076609906966672) (lf 9445818464106941382832)) (node (node (lf 113810124955783) (lf 16643981379) (lf 113810124955783) (lf 113810124955783)) (lf 1405189058262892584) (lf 68725718556701) (lf 141304358969569)) (node (node (lf 88521223397525) (lf 17047576702) (lf 88521223397525) (lf 88521223397525)) (lf 1153025970829394080) (lf 1153045214430625952) (lf 3424597)) (node (lf 30239724216359) (lf 1044949476249747592) (lf 128108474212521) (lf 10469269532))) (node (node (node (lf 11074117765) (lf 138549740404776) (lf 11074117765) (lf 11074117765)) (lf 11879702673) (lf 12544200349672429617172) (lf 843863)) (node (node (lf 14161240211) (lf 139651399532616) (lf 14161240211) (lf 14161240211)) (lf 16980091067) (lf 139103053652125) (lf 3162371)) (node (lf 18144022470673) (lf 117111747322053) (lf 1044961022799544484) (lf 3539301)) (node (lf 1384489) (lf 15906513101) (lf 2056427) (lf 136349911810076))) (node (node (node (lf 40134925950983) (lf 139650057355316) (lf 40134925950983) (lf 40134925950983)) (lf 12282388627) (lf 122060220809414) (lf 9372081034554964132026)) (node (node (lf 14295670933) (lf 131955757547606) (lf 14295670933) (lf 14295670933)) (lf 34638576148511) (lf 69825364418591) (lf 3457321)) (node (lf 10805813393) (lf 43435608825863) (lf 57731273498697) (lf 3187075)) (node (lf 792726454291169416) (lf 14966972615) (lf 9298240007368015970476) (lf 138549069316126))) (node (node (node (lf 24740957921293) (lf 13423370312) (lf 24740957921293) (lf 24740957921293)) (lf 99517749035156) (lf 14967070931) (lf 1720444884026638398)) (node (node (lf 1310856) (lf 136354743648356) (lf 1310856) (lf 1310856)) (lf 140200551833775) (lf 9371954918371161129118) (lf 3350935)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 66527500509225) (lf 98965710602256)) (node (lf 7315234853) (lf 123709085573321) (lf 9372026984762365821102) (lf 14362632278)))) (node (node (node (node (lf 1597575) (lf 11274838056) (lf 1597575) (lf 1597575)) (lf 11745419407) (lf 14698586323) (lf 2056371)) (node (node (lf 82209907429036952849055752) (lf 17046683715) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16845873339) (lf 139103053766869) (lf 17249067233)) (node (node (lf 8117414157133615939724) (lf 138555109113976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 565315) (lf 59930430971973) (lf 3318163)) (node (lf 96218610196615) (lf 1679555) (lf 136904835670185) (lf 100066027552796))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 132503030833321) (lf 121510330671253) (lf 1693419987324829752)) (node (node (lf 46732801187861) (lf 126458065109076) (lf 46732801187861) (lf 46732801187861)) (lf 12685058221) (lf 9298167940976811278492) (lf 3252619)) (node (lf 1297054836638056464) (lf 117111478853765) (lf 13208364209916567142438) (lf 3408241)) (node (lf 89464347790445215167578120) (lf 13758931085) (lf 68727060930605) (lf 92369580261406))) (node (node (node (lf 11342520455) (lf 116560447045686) (lf 11342520455) (lf 11342520455)) (lf 33538930286613) (lf 53332287348809) (lf 208915598639164)) (node (node (lf 7822230220957683957892) (lf 125359358771296) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819325087) (lf 140202833862871) (lf 3244331)) (node (lf 1843361) (lf 118211393167559) (lf 62129454243881) (lf 3441021)) (node (lf 1044931881915941000) (lf 14966972559) (lf 69826572574799) (lf 12080021539))) (node (node (node (lf 95117487743109) (lf 14362894422) (lf 95117487743109) (lf 95117487743109)) (lf 11437260579666835849238) (lf 16846119067) (lf 140204578824383)) (node (node (lf 87421711769747) (lf 15772467302) (lf 87421711769747) (lf 87421711769747)) (lf 12819341489) (lf 106389051217826615441096736) (lf 3375433)) (node (lf 99517145063557) (lf 99135164195684672269221896) (lf 128108608659625) (lf 109960827043856)) (node (lf 15906250925) (lf 123709085573265) (lf 13577312605488510992432) (lf 15302156388)))) (node (node (node (node (lf 1089541) (lf 117659019165736) (lf 1089541) (lf 1089541)) (lf 16040452239) (lf 8043744303020015894674) (lf 137454121795762)) (node (node (lf 7674638256168252850316) (lf 123158724870216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1548349) (lf 139103322218709) (lf 141304224686305)) (node (lf 52231030448159) (lf 1728707) (lf 13134568226422339960868) (lf 3473761)) (node (lf 127004935774343) (lf 1794255) (lf 9150634525732254580904) (lf 116558702215196))) (node (node (node (lf 9597689991) (lf 123157382692916) (lf 9597689991) (lf 9597689991)) (lf 16174686377) (lf 990909030104334484) (lf 2040040)) (node (node (lf 14295408787) (lf 136353669906516) (lf 14295408787) (lf 14295408787)) (lf 16980091053) (lf 69825498701915) (lf 3449251)) (node (lf 10805829777) (lf 125907840311429) (lf 1071984270166999238) (lf 3506545)) (node (lf 92919941079177) (lf 8707854109071898083468) (lf 139104396091597) (lf 109961766567966))) (node (node (node (lf 110510650499205) (lf 126456051843126) (lf 110510650499205) (lf 110510650499205)) (lf 1387141674337476628) (lf 66526963769429) (lf 139105067180221)) (node (node (lf 47832447049751) (lf 131956428636256) (lf 47832447049751) (lf 47832447049751)) (lf 17114325175) (lf 140202699612375) (lf 3424565)) (node (lf 319523) (lf 118210990497927) (lf 62129454227529) (lf 3359103)) (node (lf 1925293) (lf 62127843434569) (lf 132507192058031) (lf 1597475))) (node (node (node (lf 112711552966797) (lf 15302418532) (lf 112711552966797) (lf 112711552966797)) (lf 12282380454) (lf 68725987057755) (lf 1153061709118423230)) (node (node (lf 981871590655615122) (lf 139653412798566) (lf 981871590655615122) (lf 981871590655615122)) (lf 17248542881) (lf 12986944727638820388896) (lf 3490121)) (node (lf 125906229502117) (lf 128106595147973) (lf 136904835915977) (lf 126453501706256)) (node (lf 12684992653) (lf 132506252353741) (lf 132507192107217) (lf 1335403)))) (node (node (node (node (lf 10000343173) (lf 11275165736) (lf 10000343173) (lf 10000343173)) (lf 62125695672361) (lf 12544200349672429617172) (lf 991287)) (node (node (lf 1543675923) (lf 15772221512) (lf 1543675923) (lf 1543675923)) (lf 68723570810909) (lf 139103322218653) (lf 17249018097)) (node (lf 999903581619609754) (lf 55531042054213) (lf 128108474179749) (lf 3391845)) (node (lf 6715398561535624495238) (lf 1053962173398220994) (lf 909419) (lf 126454307012636))) (node (node (node (lf 13355835527) (lf 15772057652) (lf 13355835527) (lf 13355835527)) (lf 12282405043) (lf 122060220809414) (lf 16980598971)) (node (node (lf 12147990677) (lf 125358687682646) (lf 12147990677) (lf 12147990677)) (lf 139100905971869) (lf 53332690001951) (lf 3211543)) (node (lf 15100813471) (lf 8412670170696942895236) (lf 1071983720075411622) (lf 3449251)) (node (lf 128104447402121) (lf 14027448519) (lf 139104127590573) (lf 126454441230366))) (node (node (node (lf 11342585993) (lf 136351656640566) (lf 11342585993) (lf 11342585993)) (lf 103915996995749) (lf 14967087323) (lf 1153060609606779068)) (node (node (lf 10738630792) (lf 126459138850916) (lf 10738630792) (lf 10738630792)) (lf 105015911309471) (lf 122609976598687) (lf 3408183)) (node (lf 1859747) (lf 127007486173319) (lf 57731139051561) (lf 86871082516496)) (node (lf 1532067) (lf 62128917192777) (lf 140203773452463) (lf 13423108168))) (node (node (node (lf 87420906365063) (lf 1597547) (lf 87420906365063) (lf 87420906365063)) (lf 66524279136309) (lf 53332555767837) (lf 141304359002353)) (node (node (lf 1286173) (lf 16644923512) (lf 1286173) (lf 1286173)) (lf 17248428193) (lf 141302345474209) (lf 3293515)) (node (lf 8412490009117514285188) (lf 128106595131529) (lf 132506789388489) (lf 136349106503696)) (node (lf 1433647) (lf 123709085524113) (lf 9445818464107210014928) (lf 16643981347))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x245622d84571125 0x245e45484511155 0x245c22b844d1179 0x12c0298014922f) (w 0x246e11f82749233 0x326064816f04d5 0x1c8435b874f0c95 0xc7c2ab8517123b)) (q (w 0xb6c0f1491f8b56 0x16c00a492185a2 0x1a3c283492380a2 0x1c7e3a6871e924b) (w 0xac413249278e5e 0x24ae26e843e9253 0x1bbc496c7590e19 0x1d2a497c43d0ddf))) (q (q (w 0x24ce38989318e9a 0x184c29c49358c96 0x24e63068672926f 0x10cc2d8802d0679) (w 0x103c31e865b0862 0x41c05080f49277 0x41e31d865a81eb 0x5249ec44b0841)) (q (w 0x1d5a49fc0b50186 0xd3c22249418eb2 0xcbc21a4943899a 0x24c439740cd819a) (w 0x251e2f6864b128b 0x2526123824501f5 0x252e34a86a111b5 0x253616782d903c5)))) (q (q (q (w 0x197a4a7c13901cd 0x10ca4a8c63b0d06 0x1a544894953818e 0x176c10c49558d12) (w 0x46a4abc1e31242 0x18ec32f495985ba 0x2576159895092b7 0x1d5c4afc7590e21)) (q (w 0x1a3c281496189ea 0x1b5e39f86d692c7 0x10344b2c4e10881 0x25a61ab804292cf) (w 0x255448786831221 0x25b62e9867492d7 0x9e24b7c63b05ae 0x163c31c497185d2))) (q (q (w 0x203442f884d12e7 0x25de174827492eb 0x1c4c4bcc74d0e09 0x13bc20fc41f12f7) (w 0x25fe2c3852292fb 0x962386c95f0e19 0x65429d495f84fe 0x14ea4c1c3551303)) (q (w 0x1c6c38c498586aa 0x110a4c3c4f30e33 0x1cfc383498986aa 0x256609c89588e0f) (w 0x25f24c5c97b09dd 0xc9c218497d88ae 0x263e31d865c931b 0x5a40b888e303c5))))) (q (q (q (q (w 0xd5c222499182b2 0x256e340895a9327 0x18e206dc6bf01b5 0x8ac0f146bf8b12) (w 0xc9e1938438932b 0x141a4cbc3b50cc1 0x1d64396499987fa 0x1d6625a84f28e5b)) (q (w 0x266e41580c7109d 0x22da4cec58f0c6d 0x198a4cfc843018e 0x31c45d49a18b62) (w 0x20ea4d2c8471347 0x26a641a89a79312 0xe2c368870f0dfd 0x64c13b46ff83a2))) (q (q (w 0x26b612182649357 0x524d7c2370605 0xacc32f49b186ae 0x4e416e83089367) (w 0x74435986d2936b 0x26de20684328da7 0xb544dcc19304f1 0x26f612382749377)) (q (w 0x78a4dfc6231221 0x8fc13249c18c7e 0xe141d183869387 0x271e0f481e2938b) (w 0x524e4c74d0da9 0x198a4e5c8011112 0x1b6a4e6c4a70b6e 0x273e12c870b0e36)))) (q (q (q (w 0x274639187350e11 0x524e9c97b09ed 0xafc13249d5848e 0x27660c6827893af) (w 0x109a4edc2e103c5 0x1c6c38549dd93a6 0x277e0a788368e17 0x22aa4d8c3151361)) (q (w 0x53c45e49e1829e 0x279611b81ce93c7 0x279e0ac815b0395 0x11124f4c73f0e79) (w 0x185413b49eb89a2 0x27be050811a93db 0x7424f8c2f704e9 0x1cb43ab46d18da2))) (q (q (w 0x1d5e1e485e88e5b 0x6541ac89d504ed 0x117c1d5839e93ab 0x27ce2828507078e) (w 0x27d61158169039d 0x3a24fbc2370611 0x1f524fcc143017e 0x27ee0ad815d04ee)) (q (w 0x7324ebc23f13ad 0xc2a4fec58d046e 0x1d3a4ffc1430572 0x1cfc3a746d78dae) (w 0x280e36b864e9403 0xc9a502c4830c9d 0x14cc31b4a078946 0x282e09684f29413)))))) (q (q (q (q (q (w 0x22e2506c06101cd 0x20ca507c8a508aa 0x185a508c83108aa 0x115442746558caa) (w 0x59412a4a13909a 0x1adc3908512942b 0x1a2445d46b78e9e 0x204c22a8814942f)) (q (w 0x1b543a686c49433 0x287605e80e89437 0x185a50fc32d0a4d 0x280c12a46458c8a) (w 0x1bca510c29f0906 0x289638a8a238e7e 0x28a627a8a2786e6 0x171a515c63b0ce5))) (q (q (w 0x28b6291852703ea 0x78a517c6470c2d 0x13b2518c2ab057a 0x1d2c3274a33926a) (w 0x24cc3274a358d6a 0x99a51cc4f7146f 0x1d343784a3b847e 0x16f42914a3d8e0a)) (q (w 0x29062de8524947f 0xab615682c103c5 0x1ac2160c1650a29 0x1c1420e46b18d66) (w 0x91430b46b38d6a 0x2e605c89ac9487 0x15644d6c1650359 0x291e12281e2948b)))) (q (q (q (w 0x292623f80af0841 0x292e0b2855f0a29 0x13c2526c2cd0609 0x16ac42e4a4f92f6) (w 0x16ec1cf4a5190aa 0xc543038601077e 0x295651b84f094a7 0x1bda52bc64303c5)) (q (w 0x1c6e36486f78e36 0xc2c18482b51299 0xf9427a4a59826a 0x297618f841c94b7) (w 0x2383c7070e9d 0x95a356c6af0d5a 0x28f41b746af9406 0x8141814a5f884e))) (q (q (w 0x3c408f4a61841a 0x299614b864e94c7 0x20e2322c4130c89 0x2132533c831063e) (w 0x9d2534c855063e 0x29ae0ad819b148e 0x1b2a536c23f04c5 0x6440f146cb8d72)) (q (w 0x1a7c2d5882294df 0x15941b94a719036 0x1ae436e4a7387be 0x29d60bb8a6c8d73) (w 0xdb253bca2509ed 0x1b3c0e84a7987be 0x29ee38384208d9f 0x157c4724a7d8c96))))) (q (q (q (q (w 0x1bf637e838a94ff 0x78a540c2a303c5 0x1cca154c2bb0552 0x2a0e38b87338e6a) (w 0x2a1618f855706d9 0x190426d80f308e1 0x2a1e38f86f081e7 0x992544c71f0d89)) (q (w 0x1cd437a4a8b83e2 0xf7c1f2876e8deb 0x2a3e2df8524951b 0x1a9e35486a70001) (w 0x1082354c0ef023d 0x1cd43634a9188fe 0x2a4e23f84f08d8f 0x107252bc5a714ad))) (q (q (w 0x18ec33a4a958636 0x2a66311890c952f 0x149a54dc47f0f1d 0x1d2c3254a9d8672) (w 0x19ea3a5c5ab0d6a 0x157c0d84a9f85d2 0x1b5412b4aa182ca 0x8c404b46b58d6a)) (q (w 0x10f438684f48dab 0x2a8e2418a768e1b 0x20a2552c3390871 0x185a553c817097a) (w 0x95a554c411048e 0x1bbc5394aab8db6 0x2abe34a8632955b 0x10ca558c6231225)))) (q (q (q (w 0x274c5244ab3894a 0x2ad605786ae93a7 0x1141b94ab7853e 0x2aee31288ba9573) (w 0x108255ec0ab01c5 0x280c12d4abf8156 0x2b0e0a180e29583 0x2b1614f812914a9)) (q (w 0x1102563c5ab0c95 0x22cc4628ac9881a 0x2b3610780889597 0x2952540c2af1501) (w 0x1492567c483025a 0x10d2568c527075a 0x121c55b4ad3881a 0x1ba436e8258956f))) (q (q (w 0x193a56bc75515ab 0x121c49e8ad98e0e 0x180256dc29f015e 0x23256ec607074e) (w 0x89c5404adf841e 0x98a570c309060a 0x248228ec65d0a3a 0xacc32e83050b7e)) (q (w 0x8c44904ae38c76 0x98a572c3050616 0x7bc32e860f03d2 0x2ba6243842095cf) (w 0x1bfa575c3ff0705 0x17c2075c0eb01da 0x1a8431a40ed8e5a 0x15ac284853a8e5b))))))) (q (q (q (q (q (q (w 0x2bbe2ef81e295db 0xc1410581eb0479 0x28f41ba4af18612 0x2bce5008720947b) (w 0x2bd620984c9087d 0x182257bc4150885 0x19da57cc6050a62 0x244257dc2d7099e)) (q (w 0xad40f144c7898e 0x135433b4afd854a 0x2bfe18d852889ab 0x121c53dca7b0c9d) (w 0x9040bf82629603 0x10413b4b0383aa 0x2c1e1e485e6960b 0x18da584c5090a71))) (q (q (w 0x1cfc3984b0b8aee 0x2c3e10681a2961b 0x2c4630a89ed04ea 0x2c3a589c03901cd) (w 0x110c13b8275160a 0x3a40108266961f 0x8a41844b158186 0x2c663508638962f)) (q (w 0x2c6e057829f04b5 0xc2418582d315f9 0x78c57e8a4c963b 0x2c7e58e82330452) (w 0x126c590c3f10a0d 0x194638386509647 0x2532592c9d10a21 0x2c9e182830b0466)))) (q (q (q (w 0x1412587c9fb161d 0x140a594c3ed099a 0x2872595c4c9091a 0x9f44234b2d80b6) (w 0x188c45f4b2f90c6 0x2cce2d5864c9663 0x14fa59ac62311ed 0x1c842884b378686)) (q (w 0x14c413947218e7e 0x96a298c2d70cea 0x1d5436ec6e90dba 0x2c6e36c8b1a8e7f) (w 0x2ce6221853304ed 0x38a59dc7350e45 0x18da59ec0e7003e 0x15c431c4b3f8ad6))) (q (q (w 0x9aa5a1c69d1683 0x2d448c4b45817e 0x24660a680e701c6 0xc22379cb0d0de5) (w 0x2a044a68b0d840a 0x8c44a64b47855e 0x8625a4c3050616 0x2d1c4a68227010a)) (q (w 0x2165a482af1502 0xb34169823303c5 0x292a5a3c3050616 0xc7c58d87350e46) (w 0x66c139472382ca 0x1cf6500873c8e6b 0xa52500c2cd03c5 0xb5c1394b4b81e2))))) (q (q (q (q (w 0x2945828014969b 0x9aa5a7c441088a 0x2bea5a8c01f0042 0x3c40864afb8d1e) (w 0x2d5630c89ca96a7 0x24445abc62510bd 0x2d6e30c886296b3 0x246c5ac8b5d8502)) (q (w 0x2d7e0a783050d1e 0xc5c18c839b145d 0x159c2a9889a945f 0xc243478b5a96c3) (w 0x246c42d8a81040a 0x24425b1c14f0502 0x2d9e3478b658c4a 0xc225b4c6231191))) (q (q (w 0x23fc540820516ce 0x18844794b67829e 0x2d9c42f819b16d7 0x814184868f1222) (w 0x2d7c5b188ff1502 0xe40cf4b5f829e 0x2d8e13280df047e 0x217a5b3c68f16b1)) (q (w 0x2dbe4648b6d8c56 0x24425b8c14f01cd 0x16c432e4b7396d6 0x2dde30e885096eb) (w 0x8340a78b13033d 0x2c4c49f4b79834e 0x78c5bec88116f7 0x2d8c536830b03d2)))) (q (q (q (w 0x2dec0714b7f829e 0x53c5bf8a811102 0x2df45178b7a96ff 0x2dfc34d82f316c6) (w 0x2de411f82d7059a 0x53c0d38b5f041a 0x23fc140885a945f 0x271e10389c696bf)) (q (w 0x2ac05f8ae90f4d 0x2de601d853a96c7 0x9941358241138d 0x18745b64b7b8616) (w 0x2dfe314885e96fb 0x8fc13b4b8191e6 0x2e1606384349707 0x19742d889190479))) (q (q (w 0x2b9c0f182931606 0x2dec18580c3040e 0x21845c3c2b3060a 0x243a5c4c14f1096) (w 0x2e241408889170e 0x1cb45af814f034e 0x2184140890e970f 0x2e1e3968b870d36)) (q (w 0x2e2632589450be5 0x23225b3c72d16cd 0x2d745b34b8b8c56 0x184c1314b5d8d1e) (w 0x2e361f1837496cf 0x2e125c7c61304cd 0x82c33a4b91881a 0x2e5649083091727)))))) (q (q (q (q (q (w 0x25cbc3a70a0d 0x19c07546b18d62 0x19e0938103020a 0x232449e844b1479) (w 0xfb41fb839f15ea 0x18125ccc88907a6 0x2e6e1148309042a 0xc2c1198b0303c5)) (q (w 0x12c41d88b9b1502 0x2e64282850708be 0x23ca5ccc8e7063e 0x2e764648b9b8c4e) (w 0x2e225cfc4cf0889 0x2e6448485ab07c6 0x19240d388e70abe 0x2e6645187a7090e))) (q (q (w 0x2a04114895716c9 0x14ea4abc2a3055e 0x2d925d0c5090ad2 0xc1418582331242) (w 0x2e7c5b2495792ae 0x2e9614b8b009747 0x5dc5d3c1ef0a51 0xc141858207047a)) (q (w 0xd244798509174a 0x1bc41ba83730636 0x24f422587050e9a 0x15941f18ba31192) (w 0x228c5cc89571212 0x121c01c803b006e 0x24fc3bf87a71246 0x2fc05a80c7133e)))) (q (q (q (w 0x38c59e89190156 0x2d7c0a7824b034e 0x1cb442f888916ba 0xdd2382cb71008a) (w 0x53c071474d8092 0x24f65cf8b5a9247 0x2dda4abc2291501 0x248c49f803b127a)) (q (w 0x24f6140884b16e2 0x9ca382cb870e0a 0x2e0a49fc2d3161a 0x1c144cfc72d145e) (w 0x158c2ae88e48e0b 0x2c3630c88ba945f 0x22a25aec619120d 0xe413b4b778c3a))) (q (q (w 0x67413b4b8781ce 0x2e8e31a88fe9733 0x242411089190efd 0x246635086a31112) (w 0xc2c18482d31501 0x2ea634789be974b 0x2eae48682210f05 0x2d725d6c2210ee5)) (q (w 0x18d45ac4b5d85ae 0x2ebc5d18920975f 0x53c18582af0612 0x2ebe5b489109747) (w 0x1c1410d899f1745 0x267c49e87051232 0x246617389da8e0b 0x99a49ec4870c9d))))) (q (q (q (q (w 0x844139499f82f6 0x246c106827693b7 0x1bcc1b94ba3847e 0x1bce1f185cb0be2) (w 0x99a5d8c359070d 0x133c2204a8b9516 0x2ed62e4867a9767 0x4825dbc28f0c2d)) (q (w 0x2ee61728279041e 0x246a5ddc20504f1 0xb5c48d4bbd9232 0x2f0652b8674977f) (w 0x99c21a832d02fd 0x1e04110890a9787 0x1dc411088b4978b 0xff42b98386978f))) (q (q (w 0xe401e80929793 0x4fc4a683089797 0x2f3e13689fa979b 0x20025e8c61d0fcd) (w 0x2f3c3ea82810e5a 0x125c21947058e0a 0x2f5601c801497a7 0x2f5e15b82a703c5)) (q (w 0x91c221803b0029 0xfe404b4bd98c2a 0x7dc29689a900ca 0xe441f81e30346) (w 0x2b7c00a80a505a6 0xb341778039073e 0x9dc26884c9099a 0x2cf45ec8b4f04ea)))) (q (q (q (w 0x187441a80e301ce 0x20bc27589df034e 0x26a63828283107e 0xb5c5edc619108d) (w 0xa0c27589df060a 0x2f524d4c9a90e0a 0x2f6a5eac0e7167a 0x1c1414189a90d1e)) (q (w 0x1d41fc86d49353 0xe7c56f835500ca 0x13340f18af70346 0xb4c5ea80390992) (w 0x9dc5a782d5059a 0x39c59e8bd904ea 0x2bc57446d581c6 0x74c0ed82c295d3))) (q (q (w 0x2f5c1058a96969f 0x2f66307867497ab 0xc225eec5090a6d 0xb0a5ddc2d31776) (w 0x2bf45eb81eb048a 0xb5c182830904ea 0x23fc5dd86231222 0x2f7e4d48705029e)) (q (w 0x2f7a5f0c5c90a7d 0x10d25d4c9a91752 0x1b544644bdf8046 0x23fc444814f1752) (w 0x229a36ac9a9034e 0x2bc58048898c46 0x1a8431a86d49353 0xa0441546d58daa)))))))) (q (q (q (q (q (q (q (w 0x9f442f4ba99086 0x2ea65d48be38506 0x2ea25f2c62b1055 0x1b5638286d50e5a) (w 0x27ea5f3c62710ad 0x1c1436a87d104fa 0x1c1630e89be8dab 0x295a5e4c3591791)) (q (w 0x2fa633c86770bb6 0x2fae2b385631141 0x255e5d28957168d 0x2e9615782330615) (w 0x196c5f6c60b0a51 0x183c2d0865c97df 0xacc182826516f6 0x229418f88e896f7))) (q (q (w 0x9c0f9817e97e3 0x2b7e01e8ade97e7 0x2fca566c03d1599 0x56c0d04bf382b2) (w 0x9260ae82488343 0x17a2323c5a70c8d 0x168c2f145e98b46 0xd9e18a83668bc7)) (q (w 0xd922f2c5a30bc9 0xc642854365862a 0xd8e18a83628a17 0xd0220bc317082d) (w 0xc4c19d43418626 0xcf6189833c8677 0x67a19fc313067d 0x56c0d2419f82b6)))) (q (q (q (w 0x68e0ad81a2834b 0x17122f3c5a30bcd 0x16842e345c58b42 0x170e2d085c28b8f) (w 0x5f20bfc15902fd 0x5640c0417d82b2 0x60e0ac81828303 0x271a3abc5a30ead)) (q (w 0x168c58349c782b2 0x1a7634e86be960f 0xc9235fc0bf1251 0xc441a64325861e) (w 0x17462cf85d0869b 0x27ca494c2bd15cd 0x75c52949f38626 0x2b9e0ef8b0294a7))) (q (q (w 0x24ea581c13d1691 0xc544ea493b8736 0x2b162418ac493ab 0x2125a4c2fb17a9) (w 0x15343794085827a 0x2c3e1368b0e8de7 0x742000c6ab0001 0x1bec1c541d18d9a)) (q (w 0xe2e380838a8d57 0x1af2360c6e90d81 0x1d1c0e846bd8dd2 0x1aae3a386aa83a3) (w 0x1b0a000c7490001 0x1b9c37246c38e1e 0x1b9644080148d9b 0x521cac3950029))))) (q (q (q (q (w 0xc4c00a4317862e 0x1b9e3eb80148627 0x52374c87f0029 0xc5400a430d861a) (w 0xc6618c8014862b 0x521c7c38f0029 0x204400a439b8736 0x1c0643b80148df7)) (q (w 0x52387c8670029 0x223400a474790d6 0x1f5e44880148e93 0x52408c8850029) (w 0x212c00a486790de 0x21ae43d80149097 0x52437c8730029 0x1db400a482f905e))) (q (q (w 0x563c980148edb 0xe7a009c013073d 0x241cf47938fb6 0x3e007839e8013) (w 0x1b921cfc7f90f25 0x57c28546e58ff2 0x1b9e0a986e68a17 0xc32374c7f70dd1)) (q (w 0x57c18c430d8fb2 0x1bee3e686fa8633 0x1c3a380c7ef0e01 0x1f8c3a3470f8fbe) (w 0x1d2640287488e8f 0x20423c9c8090fad 0x1f9c43347d78ffa 0x20463ea884a8fb7)))) (q (q (q (w 0x21ba425c7f310d5 0x1f4441748678fd6 0x1d8e3b1876c905f 0x9e200ac7890029) (w 0xe4449d476d94d6 0x21ae1778b488f13 0x962437c68315c5 0x59428b487382ca)) (q (w 0x21ee0288bc890ef 0x99c545802102fd 0x22064e48a1490ff 0x2400780131395) (w 0x1ae412a488591fe 0x16ac3268755111b 0x134c007489182ca 0x7e432f493b8996))) (q (q (w 0x99a571c5c514d7 0x9d25a4c1710486 0x31437d4bc99232 0x16341c34bd5816e) (w 0xc7c4534bf587fa 0x156c4754bf791d6 0x64c18b4bf9914e 0x2b8c32d4bfb93da)) (q (w 0x2ff621883ad15c7 0x2ffe24b81070c76 0x72c13982e1138d 0x174c2ba8937039a) (w 0x65429c42e1832a 0x16042848c018ba6 0x21ac16d83088b03 0x8c4500486b97ae)))))) (q (q (q (q (q (w 0x28061858305044e 0x89c601c2d30611 0xc12602ca0117ae 0x2f2c13b486b90d6) (w 0x81c1098092980f 0x302601582628427 0x78c573cae70482 0xc2c1828929040e)) (q (w 0x2fcc0884c0b96f6 0x1c7c2894c0d84d6 0x30461ef8374981f 0x111a609ca7706e9) (w 0x7bc4e04c15896a 0x19da4e0c6630cbe 0xacc6054c178c76 0x90457382649817))) (q (q (w 0x8c411381e295cf 0xf641ee838a9833 0x306e306844287bb 0x30762ce859f0bdd) (w 0x307e0ab81550359 0x200447f8c190efd 0x11ec260838a9843 0x11ee1ee84f709ea)) (q (w 0x8fc611c2d504e9 0x309e42f87c5184b 0x30a62b1855911cd 0x11d623a84b709e1) (w 0x30ae43182dd0f65 0x30ac16a82d70f91 0x30b64bc84209857 0x30c62788c2f8e26)))) (q (q (q (w 0xf34619c4d71109 0x11ea61aca97182e 0xb7460b447588ea 0xcf223dc68309c2) (w 0xd4c1c14c37805e 0x30ee1d8865e9873 0x30d631d898f186a 0x221261ec34f1255)) (q (w 0x263c32f83b1091e 0x12844c64c3f8c76 0x137c26c88849883 0x2400787929887) (w 0x1a0c60b4c45920e 0x31262398420988f 0x312e0aa85130fd9 0x21d444585ab0a21))) (q (q (w 0x19344804c4d861e 0x2ccc456464d8b3a 0xb5c3524c4f9172 0x303a628c30b0602) (w 0xb5c33d4c538b56 0x315e26f844498ab 0x107214dc29b0c9d 0x1a0c4c74c59861e)) (q (w 0x305a62ec5b918b7 0x1a6462d85b91242 0x31861aa843e98bf 0x2172631c67f1455) (w 0x218c42d87d518be 0x319633f8c1698bf 0x319e0ab81550361 0x1f1a634c2b31385))))) (q (q (q (q (w 0x181a635c91309c2 0xacc4c74c6d8ba6 0x31c61598a6c98df 0x2400780131021) (w 0x317c22f83b109ba 0x216c1598951131e 0x217262fc86110c6 0x2432639c8610d32)) (q (w 0x244a63ac6830d32 0x31d663a890b0d1a 0x14da63bc5d30cf1 0x174c2b98c7986aa) (w 0x31f6206843698f7 0x144a63fc4e10f65 0x31fc4314c818b3a 0x320e1ea837298ff))) (q (q (w 0x1c02642c02f0625 0x321e0048013001e 0x1d0a644c40d1311 0x174c29e4c8b8dee) (w 0x32160ac8c848a7b 0x12ba646c59d0a21 0x263a647c4350756 0xc52648c2bd0b72)) (q (w 0x8cc1834c938026 0x1a3416e813517d2 0x175c0cd8538992b 0x326633f8c90992f) (w 0x4c004800f0fb5 0x28941ba4c9b918a 0x14da64ec4f5144b 0xd542e984470c22)))) (q (q (q (w 0x2a2c5e14c9f8ae6 0x2f0e06682430176 0x110a650c3570885 0x32961ab8ca3881a) (w 0x6c2513ca2709ed 0x124c4424ca7830a 0x24845f44ca9894e 0x24845e04cab8d1a)) (q (w 0x2f0634682330452 0x62c28a8a890361 0x32b649c843e9513 0x2f042b985d315b9) (w 0x3182657c68d0ba6 0xd541c34c61881a 0xfcc4424cb18ae6 0xa3c5734cb387d2))) (q (q (w 0x10d41d5833c851f 0x1405d8cb58866 0x32e631f865c996f 0x24c420e850f0c95) (w 0x1314489450f92f2 0x3c6424cbb8f8e 0xeac004833c997b 0x311265fc433086a)) (q (w 0x1ee2622c9070026 0x1eda660c8bb09c2 0x1ed2661c8a709c2 0x13ba662c88f09c2) (w 0x159453f4cc78e2e 0x33262d585f294ff 0x19ea665c47309e1 0xefc2004ccd8792))))))) (q (q (q (q (q (q (w 0x2b8410a8a80999f 0x21609e8b03010a 0x2c0e119822903c5 0x98a64ec3e11939) (w 0x2482668c15d02b2 0x183c1334c919922 0x24842ef867899a7 0x218266ac2af1502)) (q (w 0xd842214cd788fa 0x336e38984ee99b3 0x1aca512ca2509d9 0xd5c6494cdd88fa) (w 0x3c3eb4c93869e 0x13ca66fc8fb0026 0x338e2f98ce19506 0x1112672c40d0199))) (q (q (w 0xd041c24ce786aa 0x8440cf4ce9938a 0x142a675c53b0a6e 0x8c1c0450b8b4a) (w 0xd041c04ced870e 0x9b44fd8b1099df 0x3026604826499e3 0x1792679c1f50cc1)) (q (w 0x305c5158cf5842a 0xcac1fa838299ef 0x118c323405780ae 0x33e620a831687eb) (w 0xc5c01c83410705 0x33f61e984f299f7 0x19d267fc0730221 0x12840834d018bb6)))) (q (q (q (w 0x11f448f4d038b6e 0x3416376834c923f 0xdba683cc5910d1 0xdb4432436f8686) (w 0x9ca684c311061e 0x65429e4d0b831a 0x10fa686c58d06aa 0x15cc29b4d0f89ae)) (q (w 0x15d46004d118ba6 0x27a4287862e9803 0x14e2287c7130e2a 0x13b2689c5371412) (w 0xe442564d1587be 0x1c643a144ad8966 0x18e268bc4f10967 0x346e2c48d198d3e))) (q (q (w 0x18d2549c4571525 0x347e4138d1d8d2a 0x251a690c3e70a09 0x1a4c31a4d238b96) (w 0x349603080e88d27 0x20a2693c6870c69 0x42403e4d298c4a 0x2640f680250766)) (q (w 0xf1c1b34025812a 0x34ae30c88288213 0x14437d4d2d85ae 0x38c07380b51a5f) (w 0x39c0598d2e9a63 0x2bda697cb2d01c6 0x205c5878d3386aa 0x1bec12380a50c46))))) (q (q (q (q (w 0x2cf407180e700a2 0x203416b88291a6b 0x30c0744d3784fe 0x34c66988d3980b6) (w 0x202a69dc61f1019 0x209469b8d3d9a62 0x1a6c5bd4d378e5a 0x350630e88169a7f)) (q (w 0x34ac3e688211791 0x2d3c0f581e30516 0x1f3441083050612 0x34aa697cd2f0c92) (w 0x9fc4068d2f0d1e 0x1cb44128d3d0496 0x2eec4064d2f9a6e 0x2f5c159880b04fe))) (q (q (w 0x34bc413869b060a 0x20943e688211a6e 0x26245874d2f8e5a 0x34be0a78d2e9a6f) (w 0x196a69ec0390df5 0x2c0324d438b62 0x2cf407180e7019e 0x351e0f7823c9a8b)) (q (w 0x2f52435c2d710d5 0x38c07384430076 0x351c3314d49881a 0x2f5c5818c029a8f) (w 0x2c3a6a5cb47054e 0x1d4c3274d4d9672 0x2b6656c841c9a9f 0x1c946a8c70b0849)))) (q (q (q (w 0x174c5e04d538a22 0x2c6413f88249aab 0x2f0413a85fb101a 0xc14540880b0516) (w 0x1a8c0a78b0305a2 0x355e41087cd0452 0x202a6acc6211039 0x18644124d5b84fe)) (q (w 0x357e01d83649abb 0x35862208443099a 0x9d413c82471a79 0x356c4064d3d967a) (w 0x358e3968d5c9ab7 0x2de26b2c5a90a55 0x16cc3044b798072 0xb6c5408d5a9acf))) (q (q (w 0x2084184830b05ae 0x18744124d5b8f9a 0x358c4148d271ad3 0xefc1e18cac9ad7) (w 0x355c0488405195b 0x140c41283a51ab6 0x205c26786350a0a 0x358c414868f1ad6)) (q (w 0x2465b8814f1a5e 0x18d2697c1610db9 0x20946948d578d12 0xd245144d2984fe) (w 0x2e1e5c38bd49ab7 0x250440e8be10ccd 0x13d451487110692 0x20a2388c4bd089e)))))) (q (q (q (q (q (w 0x4b41f0871105ae 0x204c13c8765058a 0x14401c804b0076 0x205c0738613008a) (w 0x34a44068d49170e 0x1e2c5ea80911032 0x25062a087118182 0x207440d850916f1)) (q (w 0x20925c3c5510ab6 0x204c3888b870c6e 0x2f544a080e700a2 0x24cc279471181c6) (w 0xa7c1f2864f1267 0x1e2c3b288271046 0x50c0a586950d3e 0xe40724941824a))) (q (q (w 0x120c4134b8784ee 0x50c34a89410f16 0x1c4404888190c6a 0x35266ab8aa697c3) (w 0x20646a484b51591 0x205a5f0cbe10122 0x352625a84bf0882 0x29526b1c40d1a81)) (q (w 0x13d26b5c483053e 0x1a0c6954d6d8966 0x206c2aa88229adf 0xc0c2fc8c5a9ae3) (w 0x17e654b85db17ae 0x91c21a832f0df5 0x204c650827517aa 0x35ce228845b102e)))) (q (q (q (w 0x35d6241829f14aa 0x9e26bbc4c51589 0x20a42218a970a6a 0x186c30c8817103a) (w 0x35cc6b588270c3a 0x50c3c58d49024a 0x34b46b181390f5e 0x2f84412827f101a)) (q (w 0x34b604888190e22 0x35bc41381251ae9 0x358c69682f71a92 0x50c09c878b0f5e) (w 0x2f84412827f101a 0x1c4604888190e22 0x2f860a18ae90f15 0x13c4389897915d1))) (q (q (w 0x34f40734d2d88fa 0x1c4c4bc8be11a7b 0x35be23e845709e2 0x11f45f08abd0841) (w 0x264c64f8cf0957b 0x12fc41488171a92 0x4e43c587af1aee 0x208c69e84b50286)) (q (w 0x13dc1f083e51026 0x35bc55e89790e26 0x24440c845708fa 0x21aa5f0c711102a) (w 0x311c414486b8d06 0x34f409c87af098a 0x1a0c54b4c9f896a 0x1c4c4bc8a489a93))))) (q (q (q (q (w 0x50c3c58a931adf 0x327e40c8c9f08ae 0x34f26a5c6991a95 0x2445f08827193e) (w 0x34f25f0c711102a 0x2f865f087650296 0x34f264fc05301d1 0x2f865f08d73824a)) (q (w 0x11d438989791579 0x1a7c411881f101e 0x35cc6ab88290c6a 0x110425a8940957b) (w 0x2af422488171a7a 0x11f431a82750c2a 0x209414286cd1a3e 0x2054048881917c2))) (q (q (w 0x30c2142c26d0e22 0x250623e8a55049e 0x1d9402580b30df5 0x4ac07380e3167a) (w 0x20546bb89410f16 0xb543d784c50e22 0x24440c8d1d104e 0x18d417b82d71052)) (q (w 0x34d450c4941850a 0x206431a82f71282 0xb5c41487110122 0x11fc6184711850a) (w 0x1c446ae4941815e 0xa1614282d71052 0x110a348c6910c69 0x1a1431c471193da)))) (q (q (q (w 0x2f861f285f2957b 0x2e5615a8b9515f9 0xc5a69ac6291039 0x160c31b4d3d80a2) (w 0xa14694880c9abb 0x34a605f8ac2850b 0xd926b9c2851016 0x110c2208d75878e)) (q (w 0x4dc0714d79882a 0x12c09b80e69af7 0x30c05a86fa9afb 0x13da6becd7d1af6) (w 0xc126bfc5f11506 0x1d926c0cba51242 0x4a409687af1afa 0x360e02580e69afb))) (q (q (w 0xa144058bbf1a75 0x204c2a8881c9b0b 0xacc32788269b0f 0x36146954d89852e) (w 0x1d941f28d229a57 0x160c40e814b14e2 0x355c41485771a62 0x34c634f88230a82)) (q (w 0x20346c480ab1385 0x18944bc89310842 0x207c40784750e26 0x1a7c31a447588fe) (w 0x35f423a88231b0b 0x18da23acd571052 0x11d450c86351a62 0x1b3468f881508fe))))))))) (q (q (q (q (q (q (q (q (w 0x1e2c6958825050e 0x202c04888191ae6 0x1440724475850a 0x347e017833d1433) (w 0x18dc695c61f1049 0x32142508d1f0a3e 0x8fc5c28953101a 0x99413586150486)) (q (w 0xa144058475018e 0x347e142880b0566 0x34c6017851f02fd 0x194a6b9cb3f1a69) (w 0xbf40714d7d95e6 0x31c30a82651b13 0x185c28d817e9b17 0x34d228dc2671516))) (q (q (w 0x31c69880e516f2 0x11d4142880b170a 0x34d6142880b02ee 0x31c28d823f1a75) (w 0x2e141d584af08c6 0x254c0488d1f1a52 0xa1440584751b16 0x3a417e826a9a77)) (q (w 0x20726c6c023005e 0x29c41ee85771a46 0x20a42a08823067a 0x18dc34f8d730d9a) (w 0x2094143880d1aae 0x363428d8d3b047e 0xeac257845d08c6 0x120c6c58b8512a6)))) (q (q (q (w 0x207c4078d290f16 0x11d406380911032 0x347c41382851016 0xf76694878a850f) (w 0x186c40e445d8252 0x1b3631a88250a37 0xa5c40ec45b14a9 0x29c425a8cd494e3)) (q (w 0x10344b287af08ba 0x18d441287cd1042 0x347c41382870d9a 0x2064142880b08ea) (w 0x18d44128d410122 0x117452a46cd850e 0x494071445d898a 0x35ec3b283e109ee))) (q (q (w 0x1d4c38c845d0f5e 0xa5c36688290c9e 0x116c68f8827018e 0x11d41438635104a) (w 0x24440c82851016 0xeac69a833c88bb 0x3214017880d0c26 0x90c1358615170a)) (q (w 0x11d40638265047e 0x18544a982851016 0x202c23a80c704ca 0x120c1ee46cd850a) (w 0x347c41380911032 0x1b32048c2851016 0x246048836908ba 0x3345e18a190df5))))) (q (q (q (q (w 0x202c23a80c70f9a 0x358c0488813050a 0x11d41438635104a 0x33634689b48123) (w 0xa1635386eb0649 0x99c143ca8b02fd 0x117615c878a87bb 0x48223ac5bf0cc1)) (q (w 0x8c418046a78112 0x286614b8a548d9b 0x1492538c60f04e9 0x208a66ac5b502ee) (w 0x94428a4d1f8ac2 0x9464bc871f0846 0x327a69ac5090a49 0x14242914d3b817a))) (q (q (w 0x8544ed4d638ad6 0x35ce64885f893b7 0x1d926bdc3490879 0x2f645a64d8b828e) (w 0x363e0cd85df17b3 0x25426c8c5ab1269 0x344a6c9c2b9094a 0xc0a6cac56b0a12)) (q (w 0x30641804d9783de 0x1a2433b413d827a 0x48409a80fa9b33 0xcb421841238246) (w 0x367624b86629b37 0x30126cfc3fd0c11 0xaec53a4c0582a2 0x115418f84269b43)))) (q (q (q (w 0x36962a185129b47 0x271a6d3c3fd0a09 0x36a618583050522 0x36ae218802d0865) (w 0xd926d6c0591439 0x31626d7c58f0af2 0x90c6424db188fa 0x223a6d9c26b04ca)) (q (w 0x121c62c4db58d12 0x296e0958a5a98b3 0x221a6dbc0c30619 0x158453c4db98c3e) (w 0x1aa6ddc30f0622 0xd4429b406b8d76 0x36f62ae85148d77 0x19ca6dfc17104d5))) (q (q (w 0x241864dc18ba6 0x2bc12b4dc38026 0xa3415880fa9b8b 0x50c09c80f69b8f) (w 0xc3c0b28dbc9b93 0x372e0fa817c9b7b 0x3926e6c13901c5 0x11fc6834dcf80c6)) (q (w 0x50c438879108ae 0x9aa6e8c869029e 0x322c3174da99b52 0x374e19684349917) (w 0x37562ec84e30cf1 0x375e43c898910c9 0x33ba6ecc4a50cc1 0xff42db8cef99da)))))) (q (q (q (q (q (w 0xadc32e4d9f9b3e 0xb026edc5bf0c76 0xf7c44142c1861e 0x160c2be88651a12) (w 0x1bd459d82c110ea 0x1504187841d0e12 0x44400e80e09bbb 0x3474443401d817a)) (q (w 0x37861f785049bbf 0x110a6f1c6b90e4d 0x10d26f2c441078e 0x10ca6f3c4330756) (w 0xd6c4954c8f991e 0x37ae05e8ac29bd3 0x17126f6c4950871 0x115453c4def875a))) (q (q (w 0x11126f8c30f0622 0x11546d84df386ba 0x37de2d885249beb 0x21c26fcc33b0a4d) (w 0x2a1c5254dfb973e 0x220c40788751be2 0x15042b885790ad6 0x188c4474a4b861e)) (q (w 0x19cc67a8676950f 0x37f6196852299eb 0x95a6ffc051129d 0x13c0e64e018156) (w 0x185432c82649c07 0x18ba702cb850872 0x15846454e078e86 0x3102705cdbb1c13)))) (q (q (q (w 0x3045594e0d881a 0x25341804ab3881a 0x3846306865e9c1f 0x13c2709c04f01bd) (w 0xe1270ac473024a 0x18342204e1786b2 0x2e5e5cb86629c33 0x386e34d814f0a05)) (q (w 0x3876060829f0f21 0x10e270fc42310d1 0x388e0638e21865a 0x2a2712c14f0a0d) (w 0x389e05a8243082a 0x32e26e1c00f1b85 0x21f46e14cb98b62 0x38a62088dd29b87))) (q (q (w 0x370a715c5090a4d 0x1412716c4c9099a 0xf0c33c4e2f829e 0x183432d4e318782) (w 0x38ce1d183a70862 0x110271ac05b0705 0x2dc1864e378826 0x38ee2bc86369c73)) (q (w 0x18d442486251b69 0x25864b086669b6b 0x21b271cc0c51c71 0x3044db4e3d8c4e) (w 0x39061f486069c7f 0x111402883c10705 0x391602883949c87 0x391e02780590619))))) (q (q (q (q (w 0x432724c365087d 0x26a086c143017e 0x31c4db4e4b8476 0x21246da8db89c9b) (w 0x2bdc72283849093 0x21f43ec8c931b86 0x26240318b0e9b6b 0x36e467e83889b73)) (q (w 0x4a421289790e26 0x2dc3c8886908fe 0x91c05480ab0166 0x136418688710f6a) (w 0x328425a846b1c5a 0xc3c6da84130882 0x2f2427340a99092 0x39c587811902da))) (q (q (w 0xe3443e87d904ea 0x105442484410722 0xd54295830d048e 0xe141f883a706ae) (w 0x2a605488490712 0x34de12384151a6d 0x2a40318051061a 0x38b471b40a99092)) (q (w 0x36e61f88db59b86 0x25f46e184b51c6d 0x21a4295847f074e 0x2f4062802b0f22) (w 0x39c07281250156 0xf4c1df8db910e2 0x2a402d8389070a 0x2a631b8887061e)))) (q (q (q (w 0x39a4bec0c71c3d 0x5cc5884db98296 0xd741ad8527061a 0x11042228611082a) (w 0x223a70fc8490fb2 0x387c26e8e2d8c32 0x271a70fc637110e 0x73413b8279048a)) (q (w 0x21e440781950396 0x212443e85510ace 0x110426b8e2c9c8b 0x221c70f8dc30826) (w 0x4a46624e1f8c6e 0x222c22d8d6b0c32 0x12d424a84a110e2 0x110441684310f22))) (q (q (w 0x10345c884350182 0x393e3068afa998b 0x394e4478e519766 0x18dc4438e558c32) (w 0xf841b64e579092 0x1c240a586f50ed6 0x39c07280ab0846 0x21a422c830f0622)) (q (w 0x331472b88711cb3 0x18dc4438e451c3e 0x203a054c0a910ca 0x20b412382831c8e) (w 0x387e424891b04ea 0x387c72bc2d71c59 0x396e22d88491c16 0xc3272bce571091))))))) (q (q (q (q (q (q (w 0x91c01c85270042 0x395c13a82790c26 0x322c1b84e5d9092 0x9da188c30f0622) (w 0x6547238c8b848e 0x15442b38879101e 0x39740544e5f9092 0x148a054c637110e)) (q (w 0x18446e5c5271b96 0x39861fe83889cbb 0x2a4731c61d10d9 0xc3c055897c8153) (w 0x38a605b8e2892fb 0x221a732c05101cd 0x39a054c0a90c6e 0x399e13b803905ee))) (q (q (w 0x9e253bca771a11 0x104684c0e705ee 0xf1c1b2803b1cd3 0x39ae42484430882) (w 0x19b4736c621111d 0x18545828275088a 0x189c4368e6b1622 0x2cfc31a858310f2)) (q (w 0x2a442487d90b0a 0x396e72d8e589cdf 0x2ecc5cf853313d9 0x223c43c8e5b10e2) (w 0x150420c86190c36 0xf1c6e14e5b9092 0x10c4221844108be 0x21e2662c40d198a)))) (q (q (q (w 0x220c2b48e718c36 0x2a466288691cb6 0x39c2662ce6f110e 0x2a466288650ada) (w 0x223a054ce6f110e 0x37440714cc585ae 0x221c0548e629ba3 0x24643b640a99cde)) (q (w 0x396e424887d0fb2 0x3912737c0ab01bd 0x5347374e459cbe 0x397e4bc876b0846) (w 0x36c2737c67d0c69 0x39ce4458c4d13a2 0x11247398e6f150d 0x39d63448b069ce7))) (q (q (w 0x39cc73bc5410c6d 0x2a1e6ab8a869ce7 0x39e6543861d110d 0x34624fec06313f9) (w 0x39ee43c8d198ae2 0x10346508e390869 0x115c22d886910ca 0x21b273ece7910da)) (q (w 0x139a73fce7915a6 0x10c408c845f05ae 0x10401d827901ce 0x110c1e38e7f1c72) (w 0x2124275840d0882 0x9e273fce7910da 0x3a0e0ca8e8185ae 0x186430d888f10f2))))) (q (q (q (q (w 0x15146eb4e859092 0x387c72c4dd78ab6 0x21e41aa886505ae 0x18bc30c861b111e) (w 0x387e4bc873b1092 0x387c21180ab1ba1 0x21a418784431bae 0x198415687909ba3)) (q (w 0x11cc23f888b0b52 0x1c7c6838db10a22 0xc3c43e87d912f2 0x395c13a4d0790d2) (w 0x37464248dd10c2a 0x387e38f873b0c5d 0x3a144078dbd0506 0x156c72b891b105a))) (q (q (w 0x39f473f8dd09caf 0x2a443a8e7910da 0x39f623f87909cb3 0x203c0728ddd017a) (w 0xd946d7830d06f6 0x110c1e385330082 0x91c41686370882 0x9e413a891b0c2a)) (q (w 0xf042734e859092 0xd5c1c181190cda 0x104c0288e651326 0x15dc4ce8b0f0346) (w 0x18dc31a820d04e2 0x1a4423e888a9d0f 0x292c40785951bba 0x39f44ee469190ca)))) (q (q (q (w 0xf7c09280ab017a 0xc3444180e701ca 0x64c2c581bf1af2 0x3a1c4328a4b0d22) (w 0x2124275830f0c6e 0x2a472c88871d0a 0x28ea0dfce7910da 0x64c0dc8d791b6e)) (q (w 0x1652348c849032a 0x341c3784db78d3e 0x2ce4441860d1be2 0x20b43488db70ae2) (w 0x3a1c0df854110ca 0x9c410686350c6e 0x21a4742884909d6 0x2a443a8e59110e))) (q (q (w 0x21e20dfce7910da 0x219452586918c42 0x292c2bb86909497 0x18dc416866d111e) (w 0x27b411f84410c6a 0x21a474281bf04ee 0x21b472c88871092 0x11fc6a841bf9cf2)) (q (w 0x2f416087910e4a 0x394416830d0156 0x2c3c1bd823f048e 0x212418784431942) (w 0x9d2160c80f0a82 0xb0430a89ed1d0e 0x13ac31b8b0b133a 0x221c05488751092)))))) (q (q (q (q (q (w 0x219473c886d1cb2 0x39fc43481bf08aa 0x6fe58c88708153 0xb06054872d10e1) (w 0x1a4607181450f21 0x21b2525c61504e9 0x212430e86191ca6 0xb0444380a910e2)) (q (w 0xb0624b84308153 0x99a683c19504ed 0x53c7324d51818e 0x8c01680e49b6f) (w 0xe401d87109bbb 0x394e72a88488e23 0x21a46db8e391245 0x21b4229844d10ca))) (q (q (w 0x38e40724db79ca6 0x10342218ca106f2 0x116c436886910ca 0x36dc438845108ae) (w 0xe442734db78152 0x2bdc1bb86369ca7 0x19b408c84e69cab 0x33ec31a8275071a)) (q (w 0x1854206841313da 0x264c732858306fa 0xc3431b8ca106ae 0xdf63ec8ddd1caa) (w 0x21246db88870152 0x3956313887899f7 0x33ec43686370aee 0x39a267dcdb7110e)))) (q (q (q (w 0x110c31a8e390e22 0x221c22a8869081a 0x113c43688491b6e 0x39664388cfb10ca) (w 0x26dc6f3845f1b85 0x110422183c71cb2 0x11544368869081a 0x21c467d8865089e)) (q (w 0x33ee6db88870e5a 0x398a6dbc14f01d1 0x38c0738e390e22 0x2a8c6dd4e599092) (w 0x50c438879107be 0x33ec72c8125029e 0x2a8e054832d10ca 0x2cfc6ab8e6d10f1))) (q (q (w 0x39a455188869cd3 0x21946dd88709547 0x10344c486f71766 0x21b444788790e4a) (w 0x187430c861b189a 0x36ee43a8cfb0aaa 0x39344db8e1d1059 0x3874543886c9c3b)) (q (w 0x16ac599864b08e6 0x15046268b3b0ea2 0x19246dd88870c6e 0x36f2543caa310ea) (w 0x18da551c55d1c3e 0x13c71c4dbb8b16 0x36f60a780e301ce 0x26ec3c88ac50f69))))) (q (q (q (q (w 0x31c71c80c1105a 0x1daa3daccfb1092 0x17c0928865193a 0x394071804500c6) (w 0x11046eb84b50f6a 0x21c430e886d081a 0xc3c6dd88871b7a 0x1ed6543888319f6)) (q (w 0x1c441bc814b00c9 0x26ee6ee80e501c6 0x31c41682831545 0x2a43da880f1376) (w 0x1034424844319f6 0x3614443861d10da 0x18da3daca871106 0xf8453b4aa38afa))) (q (q (w 0x21c43c8876b0906 0x4940a781430296 0xcb44328cfb1cb2 0x21d455188870152) (w 0x1dae54388830f6a 0x1dac3c8c5411c89 0x2a1c4418aa3110e 0x1ed443a832d10ca)) (q (w 0x365c4c7476b8152 0x8445eb81e30f6b 0x1a0c13a8279048a 0x186444782d71a92) (w 0x222c424887d0fb2 0x1dac4458ddf0ed6 0xcfc59f8e548ed7 0x29de3b580a91bba)))) (q (q (q (w 0x19b408c84fb09cd 0x2c1401c844501ce 0x18544f68b1104ea 0x18dc31a85851cd6) (w 0xcfc1c68391167e 0x29dc4368ddd0676 0x21243b580a90fb2 0x2a41be88488233)) (q (w 0x3164055869086fb 0x3134392870b0846 0x222c4418db50652 0xdf4349869d1286) (w 0x21a467d80a9061e 0x38f41bec1190ed6 0x6fa348ce7b09f7 0x15dc34888831ce6))) (q (q (w 0x21b46ae84fb10f2 0x1dac434811906fa 0x8540f141199cee 0x5b413b8279048a) (w 0x212443e87d9032a 0x20b41418e0a837f 0x396c2e981771106 0x33ec4328619111e)) (q (w 0x19821bec119110e 0x36c420e888b08e6 0xa0c317873b12f2 0x370c41685630c82) (w 0x17740f881771106 0x33ec1878e5b0ba6 0x221c290876b10d2 0x2a41be83290232)))))))) (q (q (q (q (q (q (q (w 0xdf608c88871c5a 0x13ee08c8619110d 0x46444383551cc5 0x9d427d8cc48a43) (w 0x14e40ce830d048e 0xdf6424850906fa 0x1140248e5f0e75 0xc3c3c883110c5e)) (q (w 0x21a408c888719f6 0x398a188c6d50ed6 0x14ec0ce830d15ee 0xc44432830d8a42) (w 0x212427dc119110e 0xdf6284837d10e2 0x13ee424850909f5 0x221c42485090619))) (q (q (w 0x25e46fa430d8232 0x2904317888b0e76 0xc34432833b0f22 0x14243b5886919f6) (w 0x13ec438837d0152 0x2a02186c119110e 0xa0c4168a6d1746 0x221c43e837d061a)) (q (w 0xc363ec88490232 0x6fc1238e470395 0x203c0ca853904ee 0x37742848849061a) (w 0x186c44341bf8152 0x2d4133430d8232 0xc3443c437d82e2 0x18c07341bf837e)))) (q (q (q (w 0x221c2b78e7089f7 0x99a290c1bf0232 0x20b44bc823f12fa 0x382c6f882830de2) (w 0x2194441831110e2 0xc3443c856d0ad2 0x150428f8521101e 0x33ec0548849037e)) (q (w 0x1dac4348119110e 0x21d467d8e568153 0x212408c88870152 0xd546e88dfa837f) (w 0x223c43c81bf10ca 0x187430c861b10da 0x464443876b19f6 0x19ca054c0a910ea))) (q (q (w 0x7cc0be4119899e 0x33b41d68340837f 0x4c3a3430d8702 0xc46459800f0012) (w 0x148605a80c30e8d 0x1114220836119f1 0x2cc05e87468d23 0x82e10585e68ed7)) (q (w 0x1e460b8824104c5 0xd9a3ecc2231329 0xe041c483c90076 0x29240948a4e901f) (w 0xbc0be482d88fe 0x2b405886b090cb 0xa4614880fa90d3 0x21b61f383f1001d))))) (q (q (q (q (w 0x78a43ac919152d 0x197c32d81f90512 0x23ec0048cde90f3 0x220e566827890fb) (w 0x472445c4131a1d 0xa7c502411d8522 0xf8409584f48523 0xd6c1e78446911f)) (q (w 0x170429443cf8112 0x79c329497d866e 0x85c1e885e483cf 0xa740f38254932b) (w 0x24fa0f3c9311392 0x2bf45ca893f8c1e 0x281616b868f060a 0xbdc48d86250fa5))) (q (q (w 0x1e1c51087cf01c6 0x201c3f488031586 0x55434486a10d2a 0x293e2278d5a9483) (w 0x342a53bc0c3133d 0x13142784a8785a6 0x2b3631087f0958b 0x192a588cd57100e)) (q (w 0x1afc3a887870906 0x1fb42d58c4b1676 0x15042b8856b0ff6 0x1cb43f48b110c6e) (w 0x2c4611f8d1d1006 0x1fb42d5891d1895 0x2e5602886e6923b 0x2c44626c6190ffd)))) (q (q (q (w 0x316618f85149623 0x2c465888bbf100d 0x307a64ec619100d 0x66c5844c1f8442) (w 0x33160948c309613 0x13146624cdf88fe 0x1ffa67cc47f198b 0x142463d4cfb8c36)) (q (w 0x342e30d87f098f7 0x24ec00980090dcd 0x343e38880e69277 0x99a6adc4971c99) (w 0x4c3734d978c2a 0x36d60048db1801e 0x2a3a6dec61f0fa5 0x4e41824dc382ee))) (q (q (w 0x375e2068dd29ba3 0x1ffa6efc5d3152d 0x1f4c31a8df18c3e 0x142463c4df59622) (w 0x1ffc33e88069bf7 0x1f4c6fa861f0c4a 0x39343f04df59622 0x150448e847308fa)) (q (w 0x1fa43fd8637167e 0x37d440186870d0a 0x1894403862b0fca 0x2c443e986290fe2) (w 0x162c55e46858c6a 0x2af61d6833a8d0f 0x37d633d860d088d 0x1b9a705c47d0841)))))) (q (q (q (q (q (w 0x3a70ec059009e 0x10445e14e2d879a 0x1fb42d58c4a9787 0x383e09c8e0e9c73) (w 0x73a71ec2a30f21 0x120c2764e4580c6 0x2a044908b169c8f 0x37c258bcd81174a)) (q (w 0x1a1658887d30d0a 0x30412d829f0f0d 0x1a143e781550156 0xa7c56187869623) (w 0x272458886850f9e 0xb5c4fb4d818fc2 0x14e41e4836293ef 0x39062ec8e409cab))) (q (q (w 0x78c02c816b039d 0x64c0c687d90dce 0x9d413c8247048a 0x395e16b87f502a6) (w 0x28b429183a70711 0x1fc4196850900c6 0x15542a587dd0fda 0x1fec3fa85410ac2)) (q (w 0x28160a18a049cb3 0xa7c05784871581 0x396e34287cf02aa 0x1f6272fc96f100d) (w 0x7ec2e24a4d949a 0x127c32f41fb876a 0x95405782970f0e 0x1a143e7815504b2)))) (q (q (q (w 0x398e0a58308876b 0x2f4a2edc5db17ad 0x141a5e9c4971c22 0x53c70d8e698782) (w 0x1b9c16083ad001e 0x31405b860d0c7a 0xa5c5e98d9d0cbe 0x24ea5e9c4970fea)) (q (w 0x1fea49dc4cb0fea 0x16dc3f68c4b0aaa 0x305c1e6893b0b7a 0x16a40fc891910ea) (w 0x1fd40a9895b020e 0x2dc3734875892e 0x9145a5493b818a 0x2d2e16b8d4892b7))) (q (q (w 0x201c30e8d570ffd 0x162c31c4c4b8c46 0x2b362b58acc9b3b 0x1fec36c8b3b1c72) (w 0x110a71cc5411b0a 0x1f2c13e87d31376 0x10cc239891d0b0a 0x38e45888a41086a)) (q (w 0x200c31a8d57100e 0x1a143e785411a3a 0x1f942068d850ff6 0x2472520c6371896) (w 0x200c3f4847d159a 0x1a2434a86a1100e 0x1f842a08d850ff6 0x247631b86351482))))) (q (q (q (q (w 0x514264801d1b61 0x312c3f287f5093e 0x29063fa8db4803b 0x32724c1c5091305) (w 0x1f4c14187cb1cae 0x1a143e78acd84fe 0xe126d8c91d0ffe 0x38b26dac33100b6)) (q (w 0x262422289c50826 0x36d469986e716f2 0x1fd428483550a6e 0x33ea6dacc4b0fca) (w 0x36d46854cfb923a 0x1f2a716c91d0ffe 0x55c02280630362 0xf045204e3982aa))) (q (q (w 0x27144c484450826 0xd543658e39070e 0x2e5272bcc4b0fca 0x145418d838500b6) (w 0xd546998e570e4e 0x1fb42aa8cfb0fe2 0x1f940aa8db11c5a 0x2e5648e87ff1896)) (q (w 0x1ffc2b0845b0c5d 0x21d43f04cfb923a 0x186422c87d3100e 0x24743ff862f0c3e) (w 0x1c9c3a28cfb0fd2 0x21d648e87ff0ac2 0x5142668b970039 0x18343c38441093e)))) (q (q (q (w 0x2f4c3f083b5015e 0xa5c12c8c4b0fca 0x1a143e7815504aa 0x1ffc31d8c9c803b) (w 0xd0c55c43b5923a 0x12d4092844501c2 0x197c23984ed09ee 0x1d0c37b8719076a)) (q (w 0x1fa422d83df19f6 0x9540558297003a 0x55443a86b904b2 0x1a143e78c4b0fca) (w 0x7648e87ff0ac2 0x1fec5ca87dd159a 0x1a143e7891d0ffe 0x247468587fe876b))) (q (q (w 0x1fb46da87dc9573 0x24743ff855d0ace 0x2ae430c8e5e959b 0x36f41da891d0ffe) (w 0xcea1dac91d0ffe 0x2bac3f44ab9805e 0x145422b87610636 0x1f2c3f687e1183e)) (q (w 0x15b41aa8c891c72 0x55443a87dd0af6 0x24743ff8c4b0fca 0x1cec31783b50a82) (w 0x272435c86c71676 0x1ffc0aa82590db2 0x150434287cf123a 0x38740e343b5876a))))))) (q (q (q (q (q (q (w 0x78c3ec865d03ea 0xb34307824717ae 0x65413c827705a6 0xa0c13f87cb0fa6) (w 0x1f3c3fa8153076a 0xed648e87ff0d0a 0x65413c82d71939 0xa0c13f87cb0fa6)) (q (w 0x1a143e7891d0ffe 0x7600e87dc8ec3 0x312c3f289ed1312 0x1d8400e48758ec2) (w 0x16c373401d8ff6 0x67400e8d3301ca 0x2ac62587e510ea 0x1ffc6de87fb076a))) (q (q (w 0x126c5cb401d923a 0x1ffc00e8d0a876b 0x25bc3f8401d923a 0x186430d87d3100e) (w 0x7448e87ff0c3e 0xae44e6401d9006 0x116c64487dc8ec3 0x24743ff8c4b0fca)) (q (w 0x25be48e8c4c90eb 0x2c0a4e6c91d1be1 0xb5c1848275048a 0x1fd40a989cd0fa6) (w 0x323a4e6c96f100e 0x135c02086e7018a 0x9d42208443048e 0x1f9420682d704f2)))) (q (q (q (w 0x396c3f08dbd1896 0x27340a781430f0e 0x74324891d0ffe 0x952373c96f100e) (w 0x1f3c0aa89c91b02 0x21d468549cd8d0a 0x328449d80e495d7 0x103414187cb00c6)) (q (w 0x24743ff8c4b0fca 0x391a49dc6850f9e 0x30436d87870e32 0x28a236dc01d1622) (w 0x38c0728125008a 0x1f7422d83df0db6 0x11041a184b51276 0x19242068e590886))) (q (q (w 0x1f2c00e86e70ff6 0x1f3c48e87ff0506 0x1b6e62587e50d0a 0x2eec58e8afd1499) (w 0x396c3c381431277 0x1f2c3e986db0fc2 0x1fd40a9828304fe 0x1ffc00e86850f9e)) (q (w 0x54c49d46db923a 0x24743ff8dbd0fea 0x86c14b830a8feb 0x1b2c35c81ad04aa) (w 0x55c2b1862f0e8a 0x1fec34287cf02aa 0x55e48e87ff0dce 0x1f743f88db50fd9))))) (q (q (q (q (w 0x33ec30d85410aaa 0x1ffc37387fb0c5e 0x1f2a373c6db123a 0x1e1c0a181570fea) (w 0x1b6c34287cf156e 0x24743ff8457003a 0x1b9c4e6873a82af 0x2bac0ab86db003a)) (q (w 0x24743ff81570fc2 0x18645d98806803b 0x24743ff8c4b0fca 0x1f4c727880682af) (w 0x1f9430f861902ae 0x55e48e87ff1896 0x1f8200ec01d0fd2 0x1ffc36dc45710ea))) (q (q (w 0xb5c13a46e7923a 0x18544b788070fa7 0x396c34188028fbb 0x2f406287870fc2) (w 0x64c1c7805901ca 0x9d413c8a41048e 0x110433684d709ba 0x312c3f281530fba)) (q (w 0x36f44b78807003a 0x1fc200ec91d0ffe 0x1ffc2a08553159a 0x54e00e87cb123a) (w 0x272439d86e70c5d 0x1f3c00e87cb0506 0x1fc40ab87e90d0a 0x54c48e87ff0c36)))) (q (q (q (w 0x55c36d87e88dcf 0x24743ff861b0fe2 0x96405580e482af 0x319c02281550dce) (w 0x55c31787450d96 0x24743ff828302a6 0x743e586850f9e 0x54e3418dda803b)) (q (w 0x14820aac67f1bbd 0x1a643b04157818e 0x1a161d28e328a43 0x260a086c2b10219) (w 0x123c3c446db8ade 0x1d860088bc28dcf 0x2ffa3c3c00b1af1 0x31cc62f47898d02))) (q (q (w 0x1f3e0168d8c8f97 0x32423eec68d162d 0x1a6c60247e18d1a 0x1fa62a48a888fcb) (w 0x17e23f6c68d1ae5 0x1a5c6cf45f98d06 0x102c1c684088fe3 0xdf6121837c8813)) (q (w 0x32ba205c411196d 0xb9c6c747f58726 0x154c2ae88de8ff7 0x110c4fd8bfa8fff) (w 0x4c65e480395ee 0x21d65b08d86900f 0x7ee33181fb0221 0xa1248eca3d0839)))))) (q (q (q (q (q (w 0xeb43314285803a 0x25be1d58ab89277 0x96612c8de30a29 0x260e017851f0679) (w 0x8443f804f062d 0x2e6a43fc1590c2a 0x238c64349cd8c3a 0x290631d8616947b)) (q (w 0x293602781930395 0x218a544c61b11ed 0x30c64f4acd8c3e 0x2c4605a80e295d7) (w 0xa1e06382871aa1 0x2c5e063805901c9 0x23d25cac61f10b5 0x189c46f4b978c4e))) (q (q (w 0x2f4e31488f69787 0x12bc21b4bfb90c6 0x2ffe1c7839b0626 0x301626284bf1199) (w 0x30143dd84bd0f91 0x301630c8acc8f77 0x295260fc61f10c1 0x2ffa625c1290906)) (q (w 0x21fe0ac80c710fe 0x313630e861f10a1 0x19ea62fc12d0efd 0x31345b74c678bbe) (w 0x321e30c88dc98e7 0x22f20c7c18f038d 0xdf42054c918c3a 0x32be06380e2993b)))) (q (q (q (w 0x379c21a8dcf0679 0x36fc1328615196f 0x7140724cbd818e 0x380c43f4cfb818e) (w 0xac41598b17039a 0x704074487f82e2 0x102a6b9c2f91a17 0x5c40e6887f00c6)) (q (w 0x392205c0c71ae6 0x31c67d840b036e 0x78a205cb17197a 0xe7402787d9031e) (w 0x18541218c8f17fe 0xac4205826702ba 0x32f415782b30546 0x20720c7cb17018e))) (q (q (w 0x1e6446588950906 0x1d7c096878484cf 0x4a4095875c8817 0x168c577440b8816) (w 0x30643b747858a7e 0x20761ef83e5113e 0x21fe228845b1129 0x2bbe1f283e11141)) (q (w 0x135258bce690a05 0x6545a644d585ba 0x32f6020844497ff 0x199a67dc03b0889) (w 0xd5457a40ed81da 0xfe41f7800895eb 0x35e62b0862e9ae7 0x3aa6c0c6b30e75))))) (q (q (q (q (w 0x7403340eb803a 0x600e800080cf 0x1ab2358c01d0d61 0x7436846ad803a) (w 0x1b4e00e86d28da3 0x742367c01d0d9d 0x7437f41d1803a 0x7600e88688dff)) (q (w 0x21a602781930399 0x361e2bc858511bd 0x363605980bd1395 0x37ea6c7c45f09cd) (w 0x24dc13b4d9f8ada 0x36d62c78e449b63 0x36f645283e10f01 0x39a6edc3df0be1))) (q (q (w 0x3c4334ddf809e 0x37c646a80130012 0xdb26fdc6b10715 0x10542204e1d868a) (w 0x24ee1d5893a9c5b 0x2a222edc5db1a91 0x56c5374e338c32 0x29c23680fa94df)) (q (w 0x32f467d896881f7 0x1a441b2844492d3 0x306403780929c73 0x5e42954e4580a6) (w 0x600080da9c8f 0x36e0cb83610a75 0x9e45e4818d148d 0x393e48c867a948f)))) (q (q (q (w 0x10e218ec31d1bf5 0xe0a6fdc32f018a 0x395e1978439003e 0x2cda72cc165123d) (w 0xbd431a4e5b830a 0x2b5656a87449cbf 0x23fc30f8b5d10b5 0x15b463c4e5f9cbe)) (q (w 0x1164226889f1936 0xe741cc83930b46 0xff42ff4e698b4a 0x1492735c5a10b46) (w 0x16841c985231572 0x15b46fe4ab98b4a 0x23ea736c5a50b42 0x14e2738c77b0476))) (q (q (w 0x10429b4e738ad2 0x39de2d285a30a72 0x23fa73cc61f11fd 0x186c47f4e7b8c3a) (w 0x15144c888209cfb 0x26460f081dd0aa6 0x354a73fc61b11dd 0x241a6a9c4870b56)) (q (w 0x16846fe4e858c42 0x11f420e4dfd8b4a 0x3a263448e849d0f 0x19d2745c5af0dfd) (w 0x2dc3724e8d8d12 0x397c7468e7c9d1f 0x39f674285a70b46 0x3a26dbc0c51b6d)))))))))) (q (q (q (q (w 0x5242584e85818a 0x141a748c5010a0a 0x207446a86a102a2 0x192c2f9847307a6) (w 0x1b1436589310e72 0x15040f087f90436 0x7740eb8579047a 0x28f42b888fb0b56)) (q (w 0xe7473e88ef0ad6 0x95239cc3990726 0x59450dc1b51436 0x15ec2b9823c9d27) (w 0x20741f08e709d2b 0x207644f81e10ff2 0x3a4738c0230679 0x22cc3d180c10872))) (q (q (w 0x28cc239847d0906 0xe4c1ce8a3d0b56 0x34744814e978732 0x37c440e84bd1d2e) (w 0x23ec11e814b0e5a 0x15ac2bc89070aee 0x23fc7468d130ae2 0x168c2d381d70c3a)) (q (w 0xe741cc839303ba 0x39f44778e5f0b4a 0x12d423e8aca9d33 0x37c440e8e971712) (w 0x52c481872d0b56 0x23ec11e8a3d1a3a 0x15ac2bc85410aee 0x75c10d8d130ae2)))) (q (q (w 0xe742d281dd0b46 0x39f447783930732 0x1c4412386e4903b 0xbfc0738275167a) (w 0x187c483885b0cea 0x397c2d185a70c32 0xe4c1cc839d1936 0x207674c881d11fe)) (w 0x148a565cc79113d 0x74dc52510ca 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949268407121976427069444),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(14,15089819494550180372486),(18,66800826099900788803485832),(43,923348437818286213),(51,3166850113202627131669033295454382120826470417),(53,14315015698960621871108),(66,9445786907568770375825),(72,11274756136),(84,67),(92,103366241001619),(100,846776247090651269),(102,140203907219615),(109,8560329705974398263431),(117,2150128559605231334346751075393563),(118,314470926191642825358326612016),(121,9408830389920510238877),(122,837758051981418645),(125,116010960257179),(131,1153061709319864540),(132,1035950524204638342),(134,120958427046042),(140,9445881521099197128919),(142,549711270947254738864305225870),(145,67103426624814251013980302),(158,70729171056982811749900433),(169,140204712960173),(170,1148557009375518910),(171,99515802632276),(190,810742502202318980),(191,1026915284316102788),(192,1026919682362613892),(193,1026919682631049348),(199,123159597981865),(207,819750800968704134),(208,1035927981531660455),(209,1035923583082487942),(210,1035927981531652230),(223,810740302977540228),(232,1751958533056086060),(243,15385147558008480768045),(253,5192923328738667914020240177209492),(261,1144046262788145329),(265,7047444454062500708488),(292,837769598330101906),(296,1032473428561955796014758043701),(300,31435797858558812415623188),(307,41875022798103199739606694292454080544),(322,247610980104290664207699984388),(323,8412674663849934520452),(327,1130528863346401448),(328,1711436584387518493),(333,1711436584052023325),(340,8633927506343123763357),(342,9335106447525364908189),(352,1139534415078768836),(368,77077913385045456571408520),(390,71637415128354257066598598),(392,981901280825409620),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(398,17614096571487847391846150224063021060),(402,11953940561512800755716),(403,990909029768831124),(413,954875284611965060),(414,1026932878649892996),(415,1026937276696404100),(416,1026937276964839556),(422,12027736550504854511622),(433,963883583378350214),(434,1035941177416278150),(435,1035945575865442438),(439,99139259408901681300668424),(446,125906229469331),(453,15053020595190753755202),(455,923326993851793540),(458,932334193106534532),(461,986377388634980484),(463,119860593524899),(474,9445872500153832145056),(487,69823399128548118870745222),(494,8412530547011919970436),(506,1144052860663341242),(516,1080987069898621072),(517,711654512695975969),(523,981902380739747986),(527,13023815695588877959188),(558,1139514620848177180),(570,9335178527112722612397),(573,140204712845471),(598,1135030266232471708),(601,3088737),(611,9372062948129113825311),(618,1153061709118447775),(637,13490266272),(645,15436906723),(647,874023451131908411224008335416),(653,126455112474664),(654,633901773896626827518304231602),(656,139104395829405),(664,77380661420841874503426226),(670,9408924972660920205478),(704,9408924972111030050985),(737,1135039063399366828),(738,1080994217999302828),(739,1135039063399170220),(744,13503584176538181550126),(749,77078356138430072729608354),(753,1144046262788341966),(754,1080995317645164718),(755,1144046262788145326),(756,1144045712428351662),(764,9408979020804452237474),(802,1017933926738911410),(803,1144052860663316666),(806,208924121587772),(808,1535796199658586172),(810,9482765988852080984242),(834,1153060607123661005),(835,140204444623017),(840,1040453574143000708),(841,16980582625),(846,136905372737737),(851,549707644132965457774102315142),(852,8191210140627843129491),(853,14352044320389790793794),(854,1787965337157812228),(855,4612100382582213353492),(856,1842008532686258180),(857,1878051628054650948),(858,1878034033720860692),(859,1715930838636208164),(860,3547445),(861,8781695141208057831625),(862,3547409),(863,12148162717),(864,3547421),(865,3318049),(867,3481897),(869,3547433),(870,855787294904549521),(871,1783483730447679532),(872,1819512527466643500),(873,1842030525603495980),(874,15099961385),(875,3121461),(877,8523427204579471057065),(878,1950091627557322772),(882,129202415255684),(883,9445872508950864896200),(884,80273342496875),(887,2810185),(889,2576145825245727450618361171550216),(890,3481929),(891,3514697),(893,756685010740740136),(894,14610298737421724516418),(895,262470492037476332793191841836),(896,1026900988382969956),(898,17047683159),(899,3121493),(901,3514709),(902,240188780625143531241661005846),(903,900800198816596040),(904,118209782030471),(908,3514721),(909,2695465),(911,3416421),(912,1896074823731028036),(913,37782658488106155097006109),(918,2040033),(921,3481969),(922,1040435979809603759),(924,89771929643408942538563709),(926,3121529),(927,1715904446934056980),(931,954843394345042004),(932,1134987379439861884),(933,1878069771674361948),(934,812120101089506725772176728081),(939,1144045712428294318),(940,12987512183940916576288),(944,959377233696587923),(945,657604719426961424),(949,954849442665644116),(950,1053969319149887660),(962,631419243840446821342454792354),(963,126458267238547),(964,77078356133923176916361426),(968,1031427681311695017),(969,1143994578694602878),(986,9445881522745243041965),(989,1144031963700273247),(997,64986478234349958526271542),(999,141300466098309),(1001,17114259634),(1003,1080944183911415920),(1004,1053944579265732770),(1005,963850593599782998),(1006,9408924973757076095136),(1008,77078356138430072796651682),(1010,9335106467317178187921),(1012,255046175978743031858834210824),(1014,9408979020804452163746),(1016,5132046386948918436923737523142832),(1018,9408924972109419585698),(1021,1153061707843035311),(1023,1035953266741813289),(1025,7932991765037982974006),(1027,8634058124478226407589),(1031,72241878047169870420320452),(1032,819735405523927094),(1038,15772033112),(1046,29319919509904114892136477),(1047,810728206269186100),(1060,1491011),(1061,1035908187637710950),(1074,887308094182588581),(1075,1008886589873487968),(1076,1044935730676441223),(1077,9408979016952738758816),(1078,8634089656273023344775),(1079,77078356106902125954744480),(1081,11363649243757330898964),(1082,1035937876733272169),(1083,107598382910851808959569961),(1084,633901773896631326170330546338),(1085,1085494518890438791),(1086,1080983771162443888),(1087,963880279541031001),(1088,15385039454025237831721),(1089,927845989125062799),(1090,1117012568181407864),(1092,139651399213128),(1093,140202431144134),(1094,1950091627758788644),(1095,106389051217824415410806801),(1096,37783101282014371540017193),(1162,954873080286290009),(1163,1008923978503233625),(1164,9408893424920318804130),(1165,12752183477),(1166,257519336712220040576608272392),(1167,37783101282034714451451940),(1168,1148546560659128482),(1169,1843348),(1170,1148541614803255456),(1171,3023205),(1172,1153060604975915181),(1173,1148536116574019782),(1174,3383639),(1175,12138380987250208456726),(1176,3416445),(1177,14056855885013754445856),(1178,194072191795292),(1179,1071984270166614182),(1180,1153061708313116883),(1181,1153060606586691772),(1182,1711436583582269469),(1183,1153059505598488736),(1184,29319919509904114892144669),(1185,123709488226505),(1186,3121521),(1187,37783101322573159686963280),(1188,981885336094474395),(1189,141303955292256),(1190,1053947327709200543),(1191,1302664),(1192,140204712886460),(1193,120960574963893),(1194,141303955308668),(1195,77380144839922725451743392),(1196,140198404112526),(1197,75564874335441879613825181),(1198,140204712886453),(1199,11363739315200122454036),(1200,314470019017617729175188652064),(1201,1148541614937571488),(1202,140202162667679),(1203,140202162692255),(1204,999917328266281095),(1205,141295700902008),(1206,9445881521099398504638),(1207,995412079304810661),(1208,140200014823583),(1209,140754200109225),(1210,9445552686847001804840),(1211,140200014921887),(1212,3416405),(1213,2892117),(1214,8449626711986313396357),(1215,8707894651363880632489),(1216,8560329705973257527465),(1217,1049450876786745509),(1218,8560329705974398525606),(1219,15827743316089871400992),(1220,127008023134409),(1221,103064505213886385210654752),(1222,990909030104408265),(1223,1153061709319864508),(1224,8670784956893873643623),(1225,122060220735623),(1226,131957436235919),(1227,9335178522163913654413),(1228,9445818456959310438560),(1229,819737051435286580),(1230,16711753897),(1231,1031423832416747653),(1232,9445872508951536042172),(1233,1144013821154672724),(1234,1143996227424780340),(1235,7933045818129854021684),(1236,4612082381927867654173),(1237,100617260703879),(1238,732891939054749636707565772838),(1239,1153054008510218409),(1240,7933005284632488460420),(1241,1153060609606779061),(1242,140754602557599),(1243,120960709206164),(1244,104465886945415),(1245,7932996276335131558036),(1246,12752183443),(1247,139654620708951),(1248,633901773306272447823716139170),(1249,103366375415956),(1250,1044947826982305928),(1251,1053947328648847525),(1252,3416373),(1253,1116972980930379896),(1254,16644882519),(1255,1535758262815981588),(1256,2924885),(1257,240188176162224716726678061085),(1258,69822882570179408582426756),(1259,1139511323186667668),(1260,104465886994601),(1261,131403921899695),(1262,240188176162224716727684694036),(1263,98966851813428),(1264,116559037857876),(1265,117658549485654),(1266,1085495064887853192),(1267,127554691555464),(1268,3449209),(1269,123709488152735),(1270,14161469606),(1271,7010483411371183726734),(1272,141299526549665),(1273,77379886544987041975279776),(1274,1044934630963486856),(1275,9445881516147703357600),(1276,12147990664),(1277,1335350),(1278,132504641413286),(1279,140754468339869),(1280,77379886378340109383893137),(1281,169882935853116),(1282,9408893443612016394397),(1283,959379434061930644),(1284,136904701436071),(1285,106389051217826614903808017),(1286,13490192529),(1287,9298113886230101631065),(1288,7822320306140880773172),(1289,7822320307240392400950),(1290,11363649245956555579433),(1291,1157562007659987028),(1292,57126357099710502968950816),(1293,257509664124927370043389673480),(1294,87971467427973),(1295,8560320698775009566884),(1296,4612122898381125484573),(1297,3449161),(1298,2109610787560546446077945300156424),(1299,2109610786955935926285395525107720),(1300,2109610787560398836092710112460808),(1301,1153061709319880926),(1302,623994323983129723818510745796),(1303,1080989263015518249),(1304,9335106447525834768546),(1305,37782916796577930048897104),(1306,229256563753020),(1307,194072191664188),(1308,37782510945687010961489952),(1309,100617461989524),(1310,1026940575633997924),(1311,9335097462319832735940),(1312,1148557008368713906),(1313,1126024165750956215),(1314,732894659137843769623208861734),(1315,77077654932443652016119970),(1316,12544222867670566346781),(1317,14161526967),(1318,1044935730206638215),(1319,2109625643747786017824911181217800),(1320,8855464076159572877366),(1321,633898146676441616215547707565),(1322,37782510954696409776357408),(1323,1148555905367113890),(1324,9445786904819991306397),(1325,106389641527148872540086289),(1326,12544240884268300673097),(1327,1866199586675493380595453123526664),(1328,140750106255527),(1329,8191210155471317229725),(1330,208919893876828),(1331,8412616116498780954676),(1332,8412616117598292582454),(1333,9445872513899875238061),(1334,103366375415972),(1335,8634116660276118233255),(1336,16845881527),(1337,812122821504678280811744927752),(1338,1031427681043259565),(1339,125906229543045),(1340,812122821762973238486863757380),(1341,4612100397977322356756),(1342,4612172457770585071636),(1343,1080989261941514281),(1344,1053946228801650850),(1345,3023201),(1346,812122821652252239999162458182),(1347,100617260753065),(1348,139653412798585),(1349,99517749108884),(1350,900799097895395409),(1351,9335097462319832473764),(1352,12544222867670566150164),(1353,106389936675054051691593757),(1354,1531332181376041045),(1355,1153061709319880894),(1356,139654083772503),(1357,6715317457704702353462),(1358,8560320698775009263749),(1359,9408965508355497320607),(1360,732891031327367257607480066056),(1361,16712081637),(1362,1031445275242299525),(1363,9371909852130196578344),(1364,1126024165952250003),(1365,1927573629621936148),(1366,849261022683239689058718654472),(1367,16980582632),(1368,139654889177175),(1369,139102651064477),(1370,37782326446705681700921373),(1371,562996686424023069),(1372,1058473471150555336),(1373,139652204494903),(1374,1067469673342738564),(1375,1531305793096974421),(1376,4612100382582011887636),(1377,1286292),(1378,106390158035981836895911967),(1379,1711436585461653596),(1380,14899929301),(1381,71939757281747201695604808),(1382,139650191573113),(1383,37782510954694208873799697),(1384,1044961022799618212),(1385,118211795779732),(1386,1697887849401319444),(1387,1715902247910801428),(1388,4612100397977322422332),(1389,4612077878329112698909),(1390,9445818464106941358256),(1391,113260906135695),(1392,77379886387346209127006353),(1393,77380587633869427754893516),(1394,77380661348759536823173265),(1395,1026924081684324520),(1396,12544348968460132720669),(1397,99516540919941),(1398,1121523316177813670),(1399,1080973868241920017),(1400,77380107968956423587758224),(1401,3121509),(1402,1040455223679312073),(1403,14430027923),(1404,77380144848956314797605031),(1405,1148555359034204343),(1406,1053946228331790493),(1407,1062975421308764229),(1408,4612082381927867457556),(1409,1085496165540438178),(1410,109413689344135),(1411,1144046262788087982),(1412,8781695141208258961583),(1413,16711999689),(1414,139652204798036),(1415,8486470663287281696936),(1416,12148015251),(1417,11208491143),(1418,99517749002373),(1419,1153045214430617760),(1420,16712007905),(1421,15643401971191922327581),(1422,77379886355818262956343453),(1423,77380144839922724176658589),(1424,9445746396615486808224),(1425,9445872500153832251552),(1426,1535786853541388356),(1427,77380144839925472955728031),(1428,9445818456958974943392),(1429,9445746396066401747101),(1430,110511657296005),(1431,9371765743541136334889),(1432,125358687903844),(1433,1711436585461653564),(1434,139653412601943),(1435,1071983720075149383),(1436,8597223188074167984306),(1437,3481957),(1438,1310853),(1439,16711999717),(1440,140754200436967),(1441,136905372786913),(1442,103366241058973),(1443,77380144839925474365030560),(1444,1031423831812767891),(1445,140204713033911),(1446,140200014921894),(1447,1135011022027219100),(1448,103366240837765),(1449,66497856896837421320347796),(1450,1116972980930379903),(1451,136351656697976),(1452,139654621216888),(1453,139650191532086),(1454,129205435555961),(1455,1117021912418426921),(1456,1035937873579024425),(1457,841874186793267153695102664789),(1458,139654620708919),(1459,124807187701924),(1460,136353804181624),(1461,136354877923448),(1462,136351656640599),(1463,136353804632184),(1464,1843336),(1465,139654621610104),(1466,9445872513900143747260),(1467,117661972242516),(1468,1044962122310688903),(1469,9445872475961690423444),(1470,16644489303),(1471,136351656640615),(1472,136354878374008),(1473,12282405030),(1474,117112082825397),(1475,100617260531847),(1476,37783101313563760603562032),(1477,136353804124215),(1478,812122821762932697843544236040),(1479,124806717800596),(1480,118211795779765),(1481,9445881521095975510191),(1482,15772074105),(1483,138553901154391),(1484,127005875388551),(1485,136354877866071),(1486,136354878636152),(1487,140202833797318),(1488,1085494519158849702),(1489,12282405039),(1490,1153054007906115744),(1491,8449626707038779580580),(1492,1116992775226073129),(1493,9372026932528314458153),(1494,7895855044022208176169),(1495,139654621479032),(1496,8560329696077853819015),(1497,140202833797330),(1498,1148555358832672879),(1499,1017928977191755954),(1500,999899734335553695),(1501,140749770711200),(1502,9408893420522138075298),(1503,17114259637),(1504,9408924975959656243362),(1505,126459138834519),(1506,9298239956233342033961),(1507,8855391997672062066729),(1508,9408893420521936748706),(1509,6494006103054195196039),(1510,77379886544969447977009311),(1511,1499299),(1512,14362632313),(1513,139653412798519),(1514,959359089606967336),(1515,1139539361270186146),(1516,9445881514498905792678),(1517,139650057314356),(1518,1071984270167023814),(1519,959382179284066437),(1520,111225344855152483302244369),(1521,1116992766971650089),(1522,100067638435892),(1523,126456051720246),(1524,77380661380303427791585442),(1525,1080973869852729385),(1526,1130533264211607716),(1527,77380587570812985120686244),(1528,9298185943824139460677),(1529,125355601207437),(1530,8892344063958369771656),(1531,9371972920119111884869),(1532,9371972920119112179817),(1533,139653413257342),(1534,5192923331761425261497770068058322),(1535,1148544910854865065),(1536,9408924972110828724393),(1537,1153022121733382304),(1538,17047142521),(1539,55314924080981030422544519),(1540,103366241173637),(1541,633901773306308472771840327840),(1542,564567155771003225575670390932),(1543,1878060425221546020),(1544,812122821762973238486863740936),(1545,2109610786955935926285395390889992),(1546,118211594469471),(1547,1153061709319749822),(1548,1053944579265675409),(1549,16846086342),(1550,1657386792460812336),(1551,138550679928953),(1552,1116994974048518160),(1553,12282380447),(1554,12282405023),(1555,1116992221443702814),(1556,1117018059497611305),(1557,105011816611870),(1558,1878051628054650900),(1559,1589821251902939156),(1560,29319919527920164816551956),(1561,77078171589914098054824056),(1562,633902378470284645573112332408),(1563,1026932878649893029),(1564,7674777890300112208007),(1565,9445872513899875115196),(1566,1148536116574019785),(1567,633902378470284644474674446456),(1568,1139527817807634633),(1569,9150589481488032718968),(1570,1144034165945630846),(1571,140204712902846),(1572,1531345375247114260),(1573,37782510954694208873816093),(1574,14362787961),(1575,114857251049340192068108348),(1576,623996742056093830621481533600),(1577,15385147569556574478372),(1578,1148555359906676919),(1579,118211393142943),(1580,13134550210373489336356),(1581,140204713017532),(1582,1148557009375166637),(1583,9150233644883486449693),(1584,1040453574143418569),(1585,1148557009375576286),(1586,1148557009375445182),(1587,9408965504507206680751),(1588,139100503318676),(1589,9298163434072474353694),(1590,77380661380308928101482672),(1591,1153061709319864501),(1592,139100503318692),(1593,16644751542),(1594,141295700902000),(1595,9445881516150925017278),(1596,8781695141208057897161),(1597,9408924972111030313161),(1598,990910129817288852),(1599,8228216230858358964254),(1600,1603340298196131876),(1601,812120101421584151194838286344),(1602,108312969494662),(1603,139653010104416),(1604,127008023158985),(1605,12282282131),(1606,1603340298196131908),(1607,76170591758968490734878868),(1608,123159664599136),(1609,579421832775745762476176982148),(1610,77077913330978620133597341),(1611,8892375605650314944687),(1612,1148557009375109293),(1613,981902380337037398),(1614,959376683940782227),(1615,87970863521925),(1616,118211594494087),(1617,14430150854),(1618,118211795820679),(1619,89466672332408328242364424),(1620,9335169515514481582200),(1621,9408924973759827640482),(1622,9445881505704490705103),(1623,14295670944),(1624,8892371093253386739848),(1625,9150670547930928717944),(1626,8412674679794329354372),(1627,8412674679792248979588),(1628,9445872508951535780027),(1629,9372080983420290474079),(1630,122060220457095),(1631,579424855201015800836289790100),(1632,8228216247351033626654),(1633,8228216240753963761694),(1634,314466089824209517642955071508),(1635,128149715970889940585807904),(1636,111225787599528250737033264),(1637,12987503176741796118560),(1638,9408965499558397796542),(1639,8855446076609772716231),(1640,12617949347),(1641,138000857333908),(1642,8892375604550803300525),(1643,9297978721614351212598),(1644,127008023134343),(1645,125731864331660682236395552),(1646,15385147560759407583300),(1647,29319919509904113415725076),(1648,13614134027244725207072),(1649,2292179711696774801765023678332960),(1650,968391031363379333),(1651,127008492937417),(1652,70126110207819738898301060),(1653,70126220951332925597876358),(1654,1044949476249747589),(1655,70126110207823587592184006),(1656,1035943925054242950),(1657,9335178522162772680869),(1658,77380661420845722727334094),(1659,77380661434356521609445582),(1660,38386973837478274483331092),(1661,122060220211335),(1662,12987449133546267705376),(1663,66498484090639526938181777),(1664,9445881521099398168751),(1665,9445881522748665798861),(1666,15053002578593220976646),(1667,127005875388585),(1668,141299526451336),(1669,797230053851398292),(1670,77077913371525862804349097),(1671,118209782218887),(1672,9408924972110828871878),(1673,1121527164670107874),(1674,106389641527148872808988745),(1675,13909281932424078098464),(1676,16712081639),(1677,16712081609),(1678,2072825),(1679,8855193826645483528232),(1680,9445746397715132653728),(1681,314474553079800153585719410768),(1682,110511657222289),(1683,17114800353),(1684,1482909),(1685,136350716583976),(1686,309514329740854972839673200669),(1687,1950149352387682324),(1688,1049447026616762533),(1689,127008023060627),(1690,1062977070912282788),(1691,968384433085546643),(1692,110513066606725),(1693,87971467501701),(1694,7785431311700773118084),(1695,9335065910729866739860),(1696,117659019452456),(1697,9445872513900143747292),(1698,64080447947945132722192528),(1699,5192923328738372621993826374189200),(1700,140204713033918),(1701,9335137997462372106400),(1702,8597151127729539006632),(1703,235303877705788),(1704,117110136520868),(1705,309519165813126859626725482516),(1706,9408924973760431661218),(1707,2089209),(1708,126455112523816),(1709,1139534415213011125),(1710,16711983305),(1711,1035941177416278153),(1712,8486515702034146590857),(1713,1121526065091354820),(1714,1044961020786016365),(1715,77380144830940816776732848),(1716,136350716846120),(1717,37782510954694208404062237),(1718,13909281932423809597472),(1719,13023838213587014688797),(1720,8855464068462723014696),(1721,8634089656273022886021),(1722,1035950523265114246),(1723,38388006895680449608409117),(1724,13872496541112807792696),(1725,103366958029716727928528918),(1726,1607853793696514108),(1727,2292184663456931934276724996833312),(1728,1697907642959831108),(1729,10738606215),(1730,2040049),(1731,1121524411662123108),(1732,17248526484),(1733,756693258620698640),(1734,1116979029250982008),(1735,9371954918371362455710),(1736,1589839395522650204),(1737,140204712829085),(1738,136905171460325),(1739,116010624778388),(1740,1148555360644874430),(1741,1031445275242807497),(1742,140754200436905),(1743,1071983720276877513),(1744,1031424932129906845),(1745,102762421346446116274118676),(1746,13134590746619634556964),(1747,9445818456959444656288),(1748,77379886378339009738006676),(1749,120960574963845),(1750,92919471251589),(1751,9187528000683587739782),(1752,1071984270166646950),(1753,887312492832915590),(1754,1121506819946389668),(1755,123709353427077),(1756,1187976),(1757,16712081577),(1758,9298059812248247607377),(1759,1031427680908943508),(1760,9445881521099398504670),(1761,9335097462319832539309),(1762,11363577188362517651485),(1763,981888634763567250),(1764,119857573224594),(1765,70126147164355531113824388),(1766,1302676),(1767,13490266260),(1768,140750240579743),(1769,1031441426750709908),(1770,9445881516149314142367),(1771,1031442526463664276),(1772,9335178530960543547549),(1773,111225344864159682557190192),(1774,1613957),(1775,11342708871),(1776,9445746397715132317841),(1777,2924853),(1778,14430126287),(1779,117112082899092),(1780,1148544913002610895),(1781,1286277),(1782,1013427027905642644),(1783,1080994217999245484),(1784,1008926177124515936),(1785,122060220784775),(1786,9408911456363406213310),(1787,9335137996365948010660),(1788,574473397570472581674774593668),(1789,120960574890117),(1790,1058473471150563529),(1791,13490184327),(1792,1387190602873372725),(1793,1044931881915957383),(1794,9482765981703577444500),(1795,1927607167948095544),(1796,12138502598184109940792),(1797,12544348973408136634388),(1798,1139528917520589001),(1799,8633922999994583105695),(1800,1153060607593439420),(1801,92919471177863),(1802,12987503211926369583192),(1803,8560329692229227577479),(1804,16846143703),(1805,139103322226908),(1806,812120101089538254818597478468),(1807,1607851594404790328),(1808,1031445275242733716),(1809,1031445275242733749),(1810,140752589652176),(1811,118209647952019),(1812,125908377215123),(1813,1044962122512498852),(1814,14899929235),(1815,140752589668560),(1816,1153061706366836926),(1817,17047535737),(1818,936859236700815493),(1819,14899962071),(1820,67103316016415099577221252),(1821,16711999657),(1822,125906632220841),(1823,120960709206173),(1824,77380661380308926490812592),(1825,7933032307332180639879),(1826,579412159819473169523215024261),(1827,8707908163811694452869),(1828,69521425950599287018160262),(1829,8892267480221159096456),(1830,120960709206197),(1831,631424986680973997978596769954),(1832,140202833797303),(1833,9371954918370355814558),(1834,574474002033391393989526339718),(1835,8117526773515532419205),(1836,309519165702428380786294431785),(1837,1071983720074371111),(1838,70126147096801536703266948),(1839,15772147889),(1840,8892375602350102446216),(1841,140750240481425),(1842,13490192519),(1843,1157530119877050503),(1844,8671010172059614126165),(1845,9445818462457674080457),(1846,1058472921394749641),(1847,17114833145),(1848,1026932878649893001),(1849,8892402627248280846502),(1850,9482747982151360766126),(1851,129208187412615),(1852,16644923447),(1853,16644923479),(1854,15772033127),(1855,15772467321),(1856,17114259622),(1857,140203236188329),(1858,117108726890629),(1859,12544348973408136634436),(1860,141303956201575),(1861,20771479616327491572077834781940203566),(1862,1148555360645005502),(1863,1058463020420743300),(1864,633901470742785174533928779980),(1865,257522055762165886130237808648),(1866,70428452293635046798360720),(1867,39050697260795913706537666013569941584),(1868,129204495253591),(1869,71335183677961894102401192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24274ec9bd0dc9 0xdec0734e9f8daa 0x38a750c39906c6 0x1a8c7354ea3816e) (w 0x39c0318061047a 0xd8c0ee81d71d42 0x23fa735c14f0732 0x39ac46a84511616)) (q (w 0xd8c4628e7d11de 0x39ae4628e990732 0x235431a845b11fd 0x38c750c14f05fe) (w 0x39ac1aa889f103a 0xc52752ce7d11de 0x3a94073801f016e 0xd5444f87f91d42))) (q (q (w 0x207473e88ef1cd6 0x3a8639688d48ff3 0x116422a8ea591fe 0x227c40e87f91166) (w 0x39f44778e6b06aa 0xd8474c88c48ff3 0x39ae73e88ef0ff2 0x3a66229844f1d49)) (q (w 0xd64462889f1cd6 0x39f447787f906c2 0x39dc6dc8e948ff3 0x39f447781dd03ae) (w 0x3a6444f8db980a2 0x52c7428e9c9cd7 0x6f474a819f00c2 0x227c735853f0a6e)))) (q (q (q (w 0x7742d181d71d32 0x39f44778e5f0b4a 0x328c4624e5f8ff2 0x397e40e87f91cbe) (w 0x3a540a78aeb0dc9 0x227c46a8d331b72 0x113422c8457118a 0x207429b81dd03ae)) (q (w 0x1fe42d18e5f1166 0x36e62d28e7d11de 0x18d422a86a111a9 0x36e447f8577113e) (w 0x397c459881d0a6e 0x39f447787f90b46 0x1b5446a4db98b4a 0x23ec22a8739148a))) (q (q (w 0x15c444f890311c6 0x86c2bb8d1d167e 0x14fc0de8821030a 0x397c459881d0a6e) (w 0x39f447787f90b46 0x6f66dc883f0b4a 0xe0c1a0802d01c5 0x3a540a783ff00c2)) (q (w 0x115c734889f11aa 0x14dc0de88ff08b2 0x1fe472f88b3103a 0x168c0eb8e7d11de) (w 0x6f62d2839303ba 0xc520ebc0b701c9 0xa1a050c02d0142 0x10341604287847e))))) (q (q (q (q (w 0x1fe64f684408e73 0x39240ec0c51d1d 0x37f444f4a45818e 0x36e62a2855111c6) (w 0x4662d185a70231 0x1b926fec061070d 0x1046514e5f8166 0x1042214e698346)) (q (w 0x1b4e369872a9cd7 0x13c2395c04106c9 0x23ba73bc47d0892 0x16942d18d130c42) (w 0x39f631c8689120e 0xe12742c0510dc9 0x33743894e8f80c6 0x120c0a187a29d2b))) (q (q (w 0x113c25e8a331d2e 0x227c1ef85ab0a1a 0x2bac6c186e49d2f 0x22ca74cc14b1622) (w 0x2e24239847d1c9a 0x3a9674c877b0442 0x3040738e710869 0xa7c20687a30286)) (q (w 0x20fc72c88911166 0xe4c74b88c51d4a 0x16ac2868e7d0a82 0x227c1ef8d1d1206) (w 0x3a9e19e84309ce3 0x18d43448e71120d 0x15dc2b8882111f6 0x1e8a738ce7d0af2)))) (q (q (q (w 0x3a244774ea98562 0x39c4755c6351d13 0x227c72c88fa9ce3 0x15e42bb85711042) (w 0x3a542764ead9cfa 0x39c47504e95863e 0x3a8616a82789ce3 0x39c4471856b1d55)) (q (w 0x355c4834e719cfa 0xb5450482789d57 0x103456484e70886 0x3ab413e88b310b6) (w 0x3a5c4628ea5107e 0x20842a0839d0732 0x15e474f88d507be 0x3aac3328577113e))) (q (q (w 0x1a5448185ab1ce2 0x23ec2b588e30c6a 0x18d47448e7d0ae2 0x39f625e84ec9ce3) (w 0x10d4744c0c1095d 0x3040714e978862 0x3aae0b081b49d4b 0x3ab6325870714b9)) (q (w 0x3abe09d8b3d0d21 0x23fa758c03f06c9 0x1072759ce710c32 0x238a75ac31f08f2) (w 0x6243564e6d9cda 0x31e44774eb78d9e 0x16942d185410a96 0xc222a5ce7111fe)))))) (q (q (q (q (q (w 0x169c62a4eb985aa 0x39b444f45a78b46 0x39b6011843898ab 0x3aee1bd83790a55) (w 0x46273dce711cf5 0x241c73d88c50d1e 0x1dea08cc8d51d66 0x252246ac4f507c2)) (q (w 0xf413a8e9d1a76 0x48408f82791106 0x4e41ce839905aa 0x240e34c89029293) (w 0x110a74ec0c501c9 0x52c46a437786ee 0xddc44f80e3024a 0x59447185290a4a))) (q (q (w 0x95c12a80ab02c2 0x1d143a186b90e32 0x23fc2d285a10c5e 0x39ec46281191ce2) (w 0x227c1aa81a286ef 0xddc22d84431cd6 0x292c48d8279107e 0x46473888ff03ba)) (q (w 0x7764108e7b118a 0x4940968ea90601 0x240a1bbc119037a 0x23ec459860508fa) (w 0x11cc1e983e51c9a 0x168c1bb84f109ea 0xdde08c81bd0b42 0x1c641bb8e990ef5)))) (q (q (q (w 0x39c447f862f0e86 0x3a121bbce7b118a 0x22cc6728a450ec2 0xddc22d8457113e) (w 0x231408c8e7111fe 0x246c5ca43779cf6 0xdda3bdce7111fe 0x246c738882116be)) (q (w 0x39c45ae88fe86ef 0x3e4713477b8ef6 0x16c09c81430dca 0x78407280e300a2) (w 0x15a447141e1873a 0xdc4539831f11f6 0x23bc29f85390686 0x16942d181850316))) (q (q (w 0x385407146e58232 0x235608c80c71c9a 0x4940a18a930f45 0x240e08c8e7111fe) (w 0x39c447f877b1729 0x33967388e78948b 0x339442d8b5d03b9 0x291441f88210506)) (q (w 0x216a0eece7111fe 0x3a0c4774a4599ca 0x23fc30c861b120e 0x38565ca8ce59ce2) (w 0x7760ee8e7111fe 0x1f0431781291a2d 0x241c16b82dd16be 0x1e8c22b847f0c32))))) (q (q (q (q (w 0x23fc06380bf1166 0xddc41081191ce2 0x1b944e1885a86ef 0x240c06f80450362) (w 0x1d0c36586f70e32 0x584410862f0e8a 0x116c0ee829704d6 0x23141bb81e1113e)) (q (w 0x46473888ff1cf6 0x22cc38c88d48dcb 0x2d7c31786e50e86 0x78444f845b0ef6) (w 0x39c447f882106ee 0x385473d88c50232 0xc020f0ce7111fe 0x1d0c38c890316ba))) (q (q (w 0x77414b81bd0c5e 0x115c0f0883f0506 0x2e5408c8e7111fe 0x139a0eece7111fe) (w 0x2b2413c82d705aa 0x464275839d0732 0x494665843886ef 0x39ac40e80e31376)) (q (w 0x103408c83770886 0x18bc3a18719148a 0x23fc0f0883f0506 0x20840ee88b31ce2) (w 0x39fa0f0ce7b118a 0x78422d889f1312 0x103473888ff0232 0x231441081dd1166)))) (q (q (q (w 0x23fc5ca8ce51cf6 0x50c75241dd9ce2 0xdde18f86b283c3 0x397a372c4c5120d) (w 0xec223477b817a 0x252437287c08f47 0x291425a81190b4e 0x2c435641dd83ba)) (q (w 0x1dec4348b948b4f 0x150473888ff037a 0x39ec46246e583ba 0x159c56588ee8ef7) (w 0x23fc2d285a30aa6 0x1f060ee85411ce2 0x23ec02f84030c05 0x227c372856101be))) (q (q (w 0xe4c2d1814309f6 0x23fc0de85a10732 0x150408c84eb1ce2 0xe4e3e0882103ba) (w 0x1a3406784e71c59 0x253c300802b1322 0x373c47d81cf11de 0x168c2a5806318f2)) (q (w 0x16942d0839d0732 0x13ac73888ff037a 0x20840ee85410232 0x2ae447141198f82) (w 0xe4c08c889f0ab6 0x10640ee85410ef6 0x315208cce7111fe 0x36e4477855d0ace))))))) (q (q (q (q (q (q (w 0x39c447f81191166 0x75a0dec1dd0a82 0x148c2928c85036e 0x14e444f855b11c6) (w 0x20843bd80db18f2 0x22cc6dc88ef037a 0x23fc0ee85410232 0x168c2d085a51ce2)) (q (w 0xef41dd85f08233 0x1eac5df878e837b 0xe4e16e8c4683bb 0x46a1ccc5ed11f1) (w 0xad45f440f181e2 0xff41c0439d992a 0xaec60643bb8ae6 0xef602887488577))) (q (q (w 0x50c05f82b11819 0x16c42bf86088807 0x168605f89d68a97 0xc2a2d1c6991341) (w 0x21822d2c2b30d36 0x14ea301c913177e 0x56c0f146e5833a 0x9d413b82cd05a6)) (q (w 0x15cc29e477b8232 0x1f060a785a48a7b 0x2f7240ec2d50609 0x1b3a410c5690ba6) (w 0x1bf241fc21f043a 0x1e3242dc48508f2 0x50c58f41dd83ba 0x20243d58863121a)))) (q (q (q (w 0xf4433d478d8232 0x9c0df48698242 0xb5c62341bf8a52 0x1f4a459c855113f) (w 0x135626a88c58c1e 0x9ca46ac2d7182d 0x39ca471c15d02b6 0x19da477c5090ba6)) (q (w 0x11c1b848fb85ae 0x235441548ff8696 0x182c29148d5908e 0x211c34188d49207) (w 0x241e2b4852291ab 0x241a4a4c5bf02f9 0x46449049078a12 0x78e08c81e29243))) (q (q (w 0x25324c8c11913e5 0x4643b6494d8232 0x26ee08c8a588edb 0xaa2156c1190559) (w 0x46451642a98232 0x27ce08c8a8093af 0x21ba516c11915f9 0x46458e486f8232)) (q (w 0x296608c8b26948b 0x271a4abc11912ad 0x46448c49c78232 0x2a0608c8b469233) (w 0x2f5a55cc1191799 0x4645184acb8232 0x2bf608c8bbc9463 0x2f22570c11915c1))))) (q (q (q (q (w 0x4641704b1d8232 0x2608c800885c3 0x2802593c1191815 0x4645724a018232) (w 0x270608c89c095cb 0x3a5a3c1191831 0x464009400f8232 0x2d7608c8bc08027)) (q (w 0x32aa5afc119197d 0x4643f64b958232 0x17e608c85f88fdb 0x2c0a042c1190109) (w 0x4643ee4b038232 0x1f8608c87e08fbb 0x352a5dec1191aa9 0x4644354bc18232))) (q (q (w 0x2c7e08c8b1e90d7 0x4f25e4c1191925 0x4646d4413d8232 0x1f9608c87e4979b) (w 0x21e2502c1191409 0x4643ec48798232 0x21b608c886c8fb3 0x383a5ebc1191ae5)) (q (w 0x4644034be98232 0x302e08c8e4e900f 0x29ba606c1191c89 0x4642ed4a6f8232) (w 0x46608c8a468bb7 0x6054809f0001 0x1e6a04fc9f304d5 0x255a523c143029e)))) (q (q (q (w 0x2441749578d46 0x31565a688109833 0x2c9e1598cd1164d 0x31e600480131021) (w 0x24009800f1095 0x325611f8bfe9927 0xc2c655c2af1241 0x24841824cbf8612)) (q (w 0x32fc111822b13e6 0xc2c15a8920997f 0x16347304ccb8612 0x295c4ad4ce580c6) (w 0x3144111822b0fb2 0x30624adc13505ba 0x248260cc013001e 0x3146182830b0456))) (q (q (w 0x1c006815b18a9 0x19da62ac01102ba 0x25de17489770c1e 0x1bea3f0c7e1135d) (w 0xc2268bc0090026 0x35564908d4b8fb2 0x1a0c62882b7054e 0x334434187e09ae7)) (q (w 0x53c6b947e18566 0xc1416687d89b53 0x1f646014db98616 0x300e6dc82a71596) (w 0x21e043811d0241 0x2fd208ec56f1c55 0x1cc2e24bf580c6 0x383e088866100e2)))))) (q (q (q (q (q (w 0x145a633c2eb18cd 0x5c408e45178b56 0xaee6d082ba823b 0x314415282b51aa9) (w 0x219a628c68f054b 0x21aa6aac0b3017a 0x238c6284da198aa 0xb7c0f148e385ae)) (q (w 0x5c470742df85ca 0xafc132826b0c1e 0x6058800085cb 0x305c54b83cd09c9) (w 0x46648c811898a3 0x24009800f0029 0xff42c686069c1f 0xe0c2c684068c0f))) (q (q (w 0x91c6834e15870a 0xb5c11583089c57 0x8bc3004e458d1e 0x345a727c5750ba6) (w 0x3c63c4d17801e 0x397e16681e298f3 0x2b2a738c47f0f55 0x17342f84e739776)) (q (w 0x39e611f8d068b9b 0x2d4e1568b5303c5 0x341c73dc6131301 0x183c4cb4e7f8af6) (w 0x994172816900f6 0x1ee064826b0222 0x73a064c29503c5 0x5c471e85870fb2)))) (q (q (q (w 0xc2c115894c85cb 0x1f6455c49979ba2 0x1a6c4cb82b7054e 0x37461698e5e9573) (w 0x72a18ec3210639 0x2c7a190c1970ade 0x275473f4e5f8d46 0x29141118a2c93ab)) (q (w 0x3a160a18e7f9b72 0x2ba4243829f0ca1 0x2ba672a853a8ca3 0x17c272acb070a71) (w 0xcac1c14a839506 0x1c1c5634e9987e2 0x2a2c3bd470794ba 0x1a8473f4ea9847e))) (q (q (w 0x2a1c4f94eb38292 0x3af66ab8846950f 0x212a75fc4b51769 0x8fc5434ec18c4e) (w 0x1dec0b48a6c950f 0x8fc13b815b150e 0x210c3118ebc9d87 0x2dc275ec61d1d86)) (q (w 0x3b0e46c88a300c6 0x2a3a762c5790c65 0x25145994ec782da 0x2cce2eb8538928b) (w 0x3b261f783f91109 0x1dfa26dc4db1109 0x3af45be4ecb8132 0x2d1615f8b4496fb))))) (q (q (q (q (w 0xcea766ca8f03c5 0x2d9c7664ecf8756 0x73c1028a310f22 0x51c18047918396) (w 0x252e4a586349d9b 0x2172768c72d16f9 0x1a1c4314ed3958e 0x1c2c3a98ed30c46)) (q (w 0x2134429847d14ba 0x3b445be8ebd10c2 0x3b4602787928d0f 0x1d22343c62b0d0d) (w 0x171a769c059009e 0x7e41d686330d3e 0x36fc5c785270a4a 0x2f9a5c7c1710b0a))) (q (q (w 0x30c408804f0642 0x21540b8837d171e 0x3af45be86870c56 0x2fc154826a8643) (w 0x2df44ce83208553 0xdf62bc8aae8643 0xc865be8d1d0641 0x1e42343c97b14b9)) (q (w 0x21323c8c17113ce 0x279e4ce844b0c56 0x2374557c62111a1 0x3af44f38320971f) (w 0x188442b432196fa 0x14940168abc93cf 0x16b47454abd8a4e 0xc8475e8be496fb)))) (q (q (q (w 0x123424e80128643 0x2c96592841c97cb 0x51473f4be78b56 0x53c1fe89909d17) (w 0x22124c8cce517ea 0x136a5fac4cb09a6 0x117c25544db89c6 0x3af62c58b1899cb)) (q (w 0xe141c483bf06cd 0x15e42c7889a9dab 0x189c71d88f69daf 0x2c1418a4ed98c46) (w 0x81610281a49db7 0x3b76344862311b9 0x2f9a76fc5850c6d 0x256c3d34be7863e))) (q (q (w 0x243c4008297053e 0x108438587530c9e 0x13ac09c80e30156 0x31ca4adc90f08fa) (w 0x10ec38289cd1d06 0x4bc36186d09dc3 0x3b843448ed8825f 0x1b461718a628d87)) (q (w 0x24840fc8e4f1735 0x53c18583090e0a 0x298e11b861d1002 0x217c76cce850f4d) (w 0x2b6e400862515b6 0x1dfc52483e11315 0x4940a1814b0f4e 0x262c4fb8c729317)))))))) (q (q (q (q (q (q (q (w 0x24444da87c5097e 0x298c46c847d15b6 0x298e11b861d0876 0x2646451899111b1) (w 0x3b6275cc1391d71 0x200475c87c51aee 0xb844e64eb996da 0x264475c891118e6)) (q (w 0x8dc53188a300c6 0x1792170c61d0876 0x26a24c8cbff09a6 0x3a2c6dc87a7052e) (w 0x19da531c90f1002 0x3a2e11582ef14ae 0x10ec0a78a6318e5 0x298e30e83210d86))) (q (q (w 0x20b44c58e7f0f4d 0x20044ad87c5097e 0x243c56d891108fa 0x10844bd84ec95b7) (w 0x236456d8c7292f7 0x243c170843b14c6 0x298e30e83210d86 0x1f1425f882d1db1)) (q (w 0x31cc382880112b6 0x10ec1708a631d86 0x187448786c30642 0x256e1fb850685c3) (w 0x2212531c3f30c11 0x9144c84adb8996 0x264652b86751d16 0xb84224844b1d85)))) (q (q (q (w 0x161431942e18c3a 0x3a2e31588569cff 0xc7c2d584871649 0x3acc44d88f10f3e) (w 0x23443f989731d7a 0x25ce74586271d8a 0x25ca592c0af1aa5 0x3b5c31c49739d8a)) (q (w 0x1b0c31389729d17 0x11f45f3497385c2 0x3b146ce88f097cf 0x50c516830a9b3b) (w 0x1b0c5f38d9c9d67 0x25ce313897305c2 0x25cc5f3c6271d15 0x7224b9c2e10d86))) (q (q (w 0x2f0a6cec15902b6 0xb844b98e7f1d8a 0x3b145cb49738d86 0xa960a182a4972f) (w 0xb843618973172d 0xb843618be692e7 0x392170c9730896 0x188c4b54973808a)) (q (w 0x122c24d8884972f 0x35cc26387c49787 0x2364400814f1572 0x35ca263c61d05c2) (w 0x1f1448888010272 0xb8426384bf097a 0x2c8c45144c78c3a 0x35cc3824ab991b2))))) (q (q (q (q (w 0x236440082e1029e 0xd0c73d4be78c3a 0x31cc21e857b17fe 0x262c49688a3139a) (w 0x1e9c524847f0e06 0x10ec38282a51ae6 0x1b0c40082e10642 0x1c0e5f384c70c3a)) (q (w 0x4642dc8e4f1399 0x1c1430e880110be 0x1c4c27783e51212 0x292423f877f12f2) (w 0x300c3d381250296 0x1874400885f1d0a 0xa9c4a68d4a925b 0x262e09c8997056e))) (q (q (w 0x1c0c49680d70f8a 0xb8419084c717ce 0xb8630e86c31002 0x16f419489030cb5) (w 0x1c0e44f8910898f 0x1eaa481cb071b29 0x81c4e0492d815e 0x5944e78420932f)) (q (w 0x1a1e34384ec9383 0x1d324e7c0491719 0x54c4904b8d87c2 0x25426a5c67717cf) (w 0x17ec5ae4e4f8572 0x3a160248a729cff 0x305a4e8c9d110ed 0x3a2e31d8675079a)))) (q (q (q (w 0x78c31f82410a39 0xc7228eccd11252 0x89c28e431d861e 0x147615981510b4a) (w 0x24822d2c21104f1 0x27fc4c7830503de 0x179275cc2b90286 0x16e44904ebd8422)) (q (w 0x3b5e0f8817c9d87 0x3b660aa8ec3131d 0x25441d8845f1109 0x3a2c2ef8acb131e) (w 0x54c4908c171a92 0xadc49d41539002 0x149401788650676 0x14242d885690a46))) (q (q (w 0x207609c881c90cb 0x3144181845f1a8d 0x4e40a581551596 0x368444f82d70ff6) (w 0x18ac42f86231222 0xb8447988010876 0x31462758d1d0c3a 0x26fa6a3c47f0f4d)) (q (w 0x18740a7880110d6 0x187446c862b10be 0x37a435cd1d18a2 0x2e5c4354c5180a2) (w 0x149a435c6490c3a 0x18024a4c5231292 0x2ef42e981551d86 0x25e41f28cda9d87)))))) (q (q (q (q (q (w 0x292423f877f097e 0x1e9c092814b0f8a 0x20941528d731316 0x200476189091852) (w 0x262e68e81530a82 0x35cc524c14f11b1 0x242461488251316 0x25ac48881531d86)) (q (w 0x21ac2a086490c46 0x262e68e88f31002 0x20942e2806313e9 0x263c4848c290762) (w 0x24444ae87ed02a6 0xacc40085410c46 0x5ec29341539146 0x2e5c0a945c58662))) (q (q (w 0x210c479886b0c92 0x2af20a9cd1d1316 0x239c2848dbf02e2 0x15042b28557104a) (w 0x3b0c4df4cdb86d2 0x54c66d89090d32 0x23cc4c588430566 0x150468e84191002)) (q (w 0xfa4304415390d6 0x18f45818329100e 0x242304c5250a46 0x37dc3f7486b8506) (w 0x5640af87cd0aba 0x28bc6b847ef8a82 0x28be5f588129317 0x2dd465c860b0c11)))) (q (q (q (w 0x18740a946098b62 0x336e2ef8d4882a7 0x3b1c3ec8a6f0391 0x7262848e3d02e2) (w 0x2eea537cdd10ed9 0x1a40334d718272 0x189c0a94067820a 0x54e72a853a80d3)) (q (w 0x2b2c15b892119b5 0x18262bf860899b7 0x1ff22a5c3fd0a95 0x1fbe2b181a70fde) (w 0x4c004800f0e1d 0x18042eb8aca9ae7 0x32e665c8b028c03 0x311251fc329147d))) (q (q (w 0x228a6fbc5d30baa 0x1aea72ac5710ae6 0x124c33046bb8baa 0x325c0f14ec38c7a) (w 0x34d231fc60b0c7e 0x179454b4d358ad2 0xb7e16f876c9d8f 0x3b1a770c3a715c5)) (q (w 0x3b8432d4ec79d16 0x3b8e0a080de9dc3 0x140a38dc71b1821 0x11ac07e4adb95b6) (w 0x29c23684169dcb 0x11b6060876a814f 0x238a3b5c23f14ed 0x1a5c2a548e38292))))) (q (q (q (q (w 0x1aee2b986ba8a97 0x397a142c30f0509 0x1a344fb430f8292 0x29de1368da093ef) (w 0x29ba6d0c565139d 0x9b44014e5f8022 0x30360038c0c9007 0x21a757c4d11d5d)) (q (w 0x1a0c75c40878016 0x2df62ce8b7c9d73 0x1fc20e4c56f0391 0xb741ce454b8a96) (w 0x1ee15f807a873b 0x303205cc2bf0171 0xe5c04347f18296 0xe76346839c810f))) (q (q (w 0x108a28ec69b0a39 0x160c4754c0d863e 0xf9c0044ee7914e 0x175c5184ee987e2) (w 0xcec1fb893b0bfe 0x142469a852302f6 0x175e2d886970ad2 0x263a1b5c36b0365)) (q (w 0xbac09145ff9876 0xbae36985d08247 0x2a3c294837f01cd 0x271c2df865d0c16) (w 0xc2c18282cd1ba2 0x1b4e68e87048ba3 0x34824c7cb1715b5 0x2ae44c78bc309a6)))) (q (q (q (w 0x263e46c86811146 0x112446c86d3029e 0x1b4e68e80690896 0x6d2547c2ab15cd) (w 0x1774689471b8e36 0x1e3a55cc5090ad6 0x2bc4184adb815e 0x2bc3cf4c3b8f2a)) (q (w 0x3bae0a78b269a27 0x28be5f58d1f145d 0x23e23f7c7ef0f99 0x1a268fc81f0ac6) (w 0x9d2034c6d3089a 0xd6418a444d8c26 0x23ac2a288f68da7 0x21ce4e488729ddb))) (q (q (w 0x345a777c63d15c5 0x13d2778c48f0942 0xb5c7454a839506 0x3bd666d89509de7) (w 0x41a77bc02b0871 0x25a535c63b14d6 0x2f3c16f4ef9968e 0x1b4065811085bf)) (q (w 0x122c24d831080db 0x14242b68a1e9df7 0xc144cb830a9dfb 0x123c2508884932f) (w 0x14240b98a9c9dff 0xc6418a89809e03 0x3c00983129303 0x3c0e19c8333073e))))))) (q (q (q (q (q (q (w 0x35b66bc83df1ad9 0x29fc45085591131 0x14fc1e880429133 0x3144334a7f86be) (w 0xc4c1604d79816e 0x24009839f062e 0x2c5c37383f7001e 0x1a5c24b89990a0e)) (q (w 0x47e26d811e8d2f 0x136e61f8ef318e5 0x3c16400843b19b6 0x123c783c40f0861) (w 0x3b6666d8ed89e13 0x21ca785c1391781 0x187c42e48738156 0x176e49085da9e1b))) (q (q (w 0xbb2787c16904c5 0x176a788c1d303aa 0x9f404845db856e 0xb8c17482489e27) (w 0xba66f18da485c7 0x185c21b80a30491 0x114e22988969bc7 0x375278ac4cb1b81)) (q (w 0x2f9c7454dd585ba 0x3c6630f88529e2f 0x1402492c14f1249 0xe7c18b450187ce) (w 0x3c760a78bc09e37 0x219278fc0ab03f5 0xfc09045d78bae 0x114e228845290cb)))) (q (q (q (w 0x182c15b82b31d35 0x3a6e2d88d431342 0x24345d58be10f05 0x37441138e629e43) (w 0xf941108ce29e47 0x33443e84f258b52 0x3c9e0ea813c99a3 0x1db2794c0c10871)) (q (w 0x1662793c2d51e4e 0x584294852b0a12 0x17cc0da831b0b52 0xda411080490e9a) (w 0x3cae09487c88b33 0x27f60ad89fd0fbd 0x1e4a795cf2b0f55 0x161c1c44f2d816e))) (q (q (w 0xe62797c32d00c6 0x18ba1ccc59d0b3e 0x184451f44b38966 0x1e462c387909e63) (w 0xe12799c587143d 0x18c714832d0da6 0x158445346d39e02 0x21742b0884c9e03)) (q (w 0x3bf40ac86d29e6b 0x3c7988c408da7 0x3c241c283bf06ce 0x310619680631e5e) (w 0xc5a77ecf011219 0x15444534f018012 0x31472e455191ee 0x3ce20780f29e63))))) (q (q (q (q (w 0x3b4279bc6211011 0x2cf40738ed1816e 0x3b62e480ec9e73 0x273279dc62911e5) (w 0x2dac4b546318c62 0x228a79ec6950c92 0x18c279fc8d9089e 0x165a318c61d1e7a)) (q (w 0x1c122cbc6311a3a 0x165e2cb861d1e0a 0x188c30e864912d5 0x379c61b45978b2e) (w 0x9ac1328615170a 0x34c46a84631818e 0x19644a984390c2a 0x18dc0638631057a))) (q (q (w 0x165e68e8596857b 0x337232cc3c90bc9 0x34344614c37863e 0x241447688f9113a) (w 0x78a686c81f10b2 0x190c64b853714a6 0x2ef433a860b0c82 0x294e16b868d0ba6)) (q (w 0x155444e86db11c1 0x158647c8d1f0ac2 0x1b6e3fb854114a6 0x1de25ffce7b17fd) (w 0x2ffc40f82211bfa 0xe641e98c1d06aa 0x1b6c31787410e66 0x2164461890511f2)))) (q (q (q (w 0xc1c14b864c97ff 0x133c3478151113e 0xf7c1f188d30ef2 0x246c41e477985ae) (w 0x207c470851302ca 0x22745ff857b0ada 0x30741cc821b0ef2 0x1d0438f89310e66)) (q (w 0x167447c862f0e76 0x241447686db05ae 0x2272289c8591186 0x16046cf881f0ace) (w 0x21aa2b0c5610ba6 0x2efc41e45819d06 0x27cc18145818b02 0x144c3468bbd0ff6))) (q (q (w 0x23b42c087f705ae 0x241236dc859120a 0x387c6404779977e 0x294c2b488e102ca) (w 0x23b42c087f70a26 0xe62435c859120a 0x24121ccc8f907be 0xc7c12c4bff9aae)) (q (w 0x144a60ec1650abe 0x20f4435881f1802 0x238428485610ef2 0x23b45ff88fd0b02) (w 0x158642c88c3120a 0x1fdc289857514a5 0x23f442c89050b02 0x21ac40f88ed17fe)))))) (q (q (q (q (q (w 0x3432289cbff11fa 0x23f42aa855d0ab6 0x20f22aac56117fe 0x23f42aa85130db6) (w 0x116c469451397fe 0x15564c48bb3113a 0x234c44e8355173d 0x1034458845708b2)) (q (w 0x355c47e45558aaa 0x23b428985550ac3 0x9e2289c9051186 0x16c74e45558e56) (w 0x1b6e206843e8b03 0x120c4588e3f0f41 0x1582395c47308fa 0x144e48285130c36))) (q (q (w 0x39c05987110dd1 0x1e840a780e3167a 0x292c2204561853e 0xb1425a86668dd3) (w 0x314a3bcc2790ff2 0x23e439487a182ca 0x35742c4852f11c2 0x36bc1b288ed103e)) (q (w 0x15041a183c70a66 0x18dc22084431cd6 0x246c13a883d0c2a 0x22c2297c1850b3e) (w 0x22742068c8d063e 0x2cfc5858b3911c2 0x1c7c2a0862111da 0x18dc2cf86670eb6)))) (q (q (q (w 0x24042978271058a 0x188447642719a3a 0x12d422286370a66 0x1cac469427184e2) (w 0x24c4326864b0ac2 0x8fc41e87790eb6 0x3474480827104ee 0x23f2138c59f0b3a)) (q (w 0x9c642c82710c32 0x2c92297c5d517b9 0x33b41894561863e 0x230c13885128b3b) (w 0xc0c14a8b0284e3 0x193626184f28a27 0x10c2333c1871d6d 0x376a38fc4391e62))) (q (q (w 0x1b9c20247298aca 0x3b82373c391072e 0x18f437383fd1b36 0x1b9e45b840f0916) (w 0x108a395c48b1c35 0x57c30b442394ce 0xadc331475b82ba 0x132439545b98b72)) (q (w 0x1de626588fa8e57 0x1de43fbc6191199 0x207e395869b0c7a 0x1cac40f86931191) (w 0x1b9c7918aca903f 0x53c31a85071002 0x207c034865f056e 0x187431e848b0d36))))) (q (q (q (q (w 0x1a43f146e7903e 0x5dc6e88304903f 0x10fa41ecc710566 0x13342804859869e) (w 0x3bec2de86628a03 0x133442c486b8622 0x152c17c866290b3 0x32cc1aa8507061a)) (q (w 0x157c48488f31146 0x1a6c4738c290a92 0x1404442430d8a82 0x24242b288a3098e) (w 0x209434d830d1d36 0x30b4362430d8a82 0x28bc2eb8874898f 0x34822a5c69b0fde))) (q (q (w 0x2f241dd45d7899a 0x2443e8c930626 0x23223f7c00f0026 0x39cc2e8487d8fee) (w 0x17465e7814f0d36 0x38c59e8013019d 0x21f244ec14f0bae 0x2c3445b487d80d2)) (q (w 0x227453b869310fa 0x125c3738b23093e 0x53c34d85d1164e 0x326a2e8c14f09f6) (w 0xb0418880690886 0x241898315062e 0x174458b839f0026 0x1b9c34d8e651646)))) (q (q (q (w 0x39cc1da45d1829e 0x1a6c58b8507080a 0x1f9478e85d1029e 0x326c03483108dcf) (w 0x1b9e5e786e690fb 0x2f3c601883d1dd5 0x1f946a2814f0d36 0x125c24f8bcf1806)) (q (w 0x1a6c0a785d10dce 0x127c0a78d448ba3 0x2fbc0b08a1a893f 0x2f1c2b28e93115a) (w 0xe8c0248297116a 0x20cc1da83f7074e 0x224c18888150ee2 0x132458b8e251d3e))) (q (q (w 0x1b9e34d814f0a06 0x13242a08b190619 0xc3634d814f0a06 0x1b645f786c71d55) (w 0x2bc749825711ce 0xae448487a70442 0xe9c1d18049052e 0x1dfc45183b507ee)) (q (w 0x187c1868825110a 0x2c5c71286351d3e 0x1a6c0a785030992 0x301442f430d8dce) (w 0x18d42e8830d0fcb 0x1a6c0a78503099e 0x20f63128846861b 0x140c267830d1056))))))))) (q (q (q (q (q (q (q (q (w 0x1a6c0a785d1093e 0x389460c83f9113b 0x53c28184c9162e 0x187c63c48b18d36) (w 0xc3476483f91187 0x140c58b84c91162 0x18d40a785d11c4a 0x10fa186c4190d36)) (q (w 0x4c1cf8315062e 0xfbc27c8bd7001e 0x2f0a24dc48b0936 0x141426684cf180a) (w 0x1a6c31a814f0ba2 0x106424d849e89f3 0xc3618684f9061a 0x3bec2668de11139))) (q (q (w 0xc340a7869b092e 0xe7c18987388937 0x2f5c188800f0026 0x1a14202431187f2) (w 0x132418886e70d2e 0x126c7128503162e 0xc360a7869b061a 0x12c041835d0085)) (q (w 0x20e43587471626 0x324a188c4cd1bc1 0x131c29c81ad0316 0x31e42a58459033e) (w 0x82c6b9800f1a2e 0x146404183111786 0x147432e826302c2 0x78c11e82930482)))) (q (q (q (w 0x11cc24580ab0186 0x265c69f886f040e 0x24a465c8305076a 0xacc5888cd10436) (w 0x92c6ad87c11dd6 0x53c2e88e9f061a 0x2d92041c69b0c6a 0x18d42e887e50c3e)) (q (w 0x20c34d81d91b52 0x82e30f8800840f 0x17441da8acb0faa 0xc360a7869b0c6a) (w 0xe7c4428da91809 0x18d42e88207061a 0x20e041869b0e56 0x133428283bf0889))) (q (q (w 0x20e34d814f0106 0x2c8c2eb88c31109 0x53c31a872b0106 0x139a041c5d10d36) (w 0x81e222844308ce 0x14da079c49101e5 0x8f2186c5dd06b6 0x23ba188c1d503b6)) (q (w 0x10c21dac8210082 0x18546f34467892a 0x127e0968d6a8937 0x1662263c615087d) (w 0x399c48d43e387c6 0x8fc31a8ea902ae 0xa7c39f829089f3 0x224228ccd1d1172))))) (q (q (q (q (w 0x22e445a851d853e 0x22ac3498e9f1686 0x2cfc45681650a32 0x67440a846d0f2e) (w 0x13e441982771a0e 0x1b5c62745198156 0x152e324829f04b6 0x22d42a58d1d1171)) (q (w 0x22b440a857102ca 0x20cc59f8e3b0c6e 0x14fa27cc0ab09f2 0x12c01d8bc701da) (w 0xf7c26280e7116a 0x15e440a8541058a 0x15c445a85771126 0x9e416a87b90286))) (q (q (w 0x1cb445540ed833a 0x11b428c861301da 0x2c1a076c4f90f2e 0x36c429d82150d3e) (w 0x146430980ed0c66 0x11b40ce82790cca 0x22ea076c4f90f2e 0x1cba076c0ed1aae)) (q (w 0xa2c29842c5981e 0xc140f581e314ae 0x11b616b87fb0612 0x2f1c27cc4831711) (w 0x38c561814b0f2e 0x22e445585ab07be 0x3b431a86950d42 0x20542b888b50a82)))) (q (q (q (w 0x22b42bb88930af2 0x2c0a076c6370ad6 0x9d41848519848a 0x3a341e68ebc8a63) (w 0x1f4c13c860f1b32 0x22bc31088bb05ae 0xc12076cd8501da 0x1644c0454b945a)) (q (w 0x38ac0ca81cb149a 0x2a1c7878dd08b33 0x16422ebc91b047e 0x72c11b87d91c7a) (w 0x57c29d4685838e 0x135c60c469382b6 0x39ac2ce469789ba 0x16761aa8d330702))) (q (q (w 0x372a34dc61d1069 0x8dc6ce457d8afa 0x56c4818aec8daf 0x19f476346e783b2) (w 0xf7c227870c8e57 0x16c469a470d8692 0x1cfe206875a8e73 0x20423dccf030679)) (q (w 0x3457447c18c3e 0x1cfa3f2c15f02b6 0x5746a8473f8c76 0x35d422147fb82b2) (w 0x2a42435c40d1592 0x19fc5ba486f88ae 0xf446fa489d8c76 0x169a1e8c1210796)))))) (q (q (q (q (q (w 0x15fc50f45a7815a 0x3922458c15f02b2 0x19dc33c860d0bb2 0x238624a8b209187) (w 0x23b63148c551e6d 0x23e63e882b319a1 0x1412261c4c309d9 0x2b4247dc68f099e)) (q (w 0x207a480c15f02b2 0x23b4425481f8b2e 0x2bb455c83629207 0x207c0ad800d0dce) (w 0x10ec30e880106fa 0x54789851c86fb 0x5746a881e1105e 0x3400386fb02b2))) (q (q (w 0x11f474a415d8022 0x207e31589fa8dcf 0x1fca482c61f13f5 0x2004494c8ed167e) (w 0xf7c3734981920a 0x107e20f84ec8dcf 0x191c1c884631d4d 0x10343adc75b1aae)) (q (w 0x347440286e70e8e 0x241440089810e02 0x1c008881f0fb6 0x207e1b481df001a) (w 0x23b43f98e3b02b9 0x1c4fd88050e02 0x272a0aec00d0022 0x440ae89058c3e)))) (q (q (q (w 0x26044fd800d000e 0x1c008890282bb 0xb743954a1b801a 0x18741be87ad1002) (w 0x76439f87e7097e 0x202431289fa86fb 0xda440f815d06fa 0x2cdc3f9415d8bd6)) (q (w 0x251c6918a850b92 0x11f461b85ab0de2 0x57c0ad8d1d100a 0x44380855707be) (w 0x5743f1800d000e 0x6ac0e387cc86fb 0x17cc1ba821b008a 0x247c2d586f10e5e))) (q (q (w 0xf7c0ad8159186e 0x5743f1831f0aae 0x574737880482bb 0x44380837d1012) (w 0x44482800d000e 0x5764fd800d000e 0x27ea0d5c5ad0c95 0x26040ae420b8416)) (q (w 0xdf630e89ca82bb 0x1d6a39fc90513f5 0x1f6c20689291a3a 0x115422788010e8e) (w 0x441b4815d08b6 0x5760ef800d000e 0x14ec29c8e750c71 0x56c47687f30aee))))) (q (q (q (q (w 0x1f7c10581d902be 0x1faa0aec5eb02ba 0x140a0aec15d0e5a 0x1cfa0ecc4c90912) (w 0x34008800702ba 0x11e623c864e82bb 0x6aa31cc4550dcd 0x8442f341ab890a)) (q (w 0x110a373c53b0a6e 0x5743adc317062a 0x1f8e23e84ec8f5b 0x248a3f9c87303f5) (w 0x1c943858c0d0156 0xc7c58c854110ee 0xb5c3118792900b 0x22444088297060a))) (q (q (w 0x160c42587010c52 0x53c58c86a10aee 0xe3c1ca87ad1936 0x15de36a815d0736) (w 0x207e3d6861d1935 0x5741cd838f072a 0x24a62c189d690e7 0xe6c43985771109)) (q (w 0x15de0ae838f072a 0x21f224cc4990861 0xc4c2bb87490582 0xe3c1ca87ad062e) (w 0x17ca2bbc15d0736 0x1d8c4c0c3e50442 0x383c0a180e900c2 0x1cbc53e80ab015e)))) (q (q (q (w 0x16ac2ac816518a6 0x1d24494847d0e02 0x17ac3a3887d0892 0x1eb464d83130632) (w 0xe3c1ca85771be2 0x3a223b1c15d0736 0x15dc1c7839b0c92 0xc4c18b8431086a)) (q (w 0x1d222bbc76302ba 0x272a2bbc5771a3a 0xe6c6b9857710e6 0x15de0ae838f072a) (w 0x21cc442858f1d1d 0xc5418985770df6 0xe3c1ca839b1ae6 0xc4c747457782ba))) (q (q (w 0xe6c6b9858f062a 0x1d8e0ae838f072a 0xe6c3b1881f1395 0x1d8e0ae838f072a) (w 0xe6c4398d571109 0x207e0ae838f072a 0x207e40f86250f25 0x24a41478d570c8d)) (q (w 0x185c3b185eb0626 0x35cc2bb882f047e 0xc5c1c783950736 0x207c408831902ba) (w 0xe541cd8873110a 0x1d8e324815d071e 0x1d8c3a48b8510f9 0xe6c3d683170626))))))) (q (q (q (q (q (q (w 0x20bc0ae838f072a 0x47437d45778aee 0x155c2b2884b147a 0xe54189839b0a9a) (w 0x1d8e2bb815d071e 0x92c1908b850e8d 0x1eb464d8313062e 0x5741cd838f072a)) (q (w 0xc5c1898b848643 0x189c64d481f82ba 0xe6c1c783950f5a 0x28f2439c84b02ba) (w 0x24a62d485ab1ac6 0x28ec5458d9502fd 0x29f44a380ab0b92 0x287e11f847d07be))) (q (q (w 0x1b9c323856b051d 0x24a450f8df11a4e 0x17ac11f861710e6 0xc5c18a83130632) (w 0x1d1c22583210ec6 0x21f43a485771936 0xe3c1cd87ad103e 0x383a147c15d072a)) (q (w 0x3ab423984870806 0xc64675856b0e02 0x24a4190828f062a 0x112c189887d0e92) (w 0x1eb464d881f0e8e 0x5741cd838f072a 0x1eb464d8ec10aee 0x5741cd8395071e)))) (q (q (q (w 0xc860f48ba6851f 0x17ac4eb856b1d81 0x326c03483130632 0xe6c1c783950f5a) (w 0x20146f8464782ba 0x191c38085ab1cb2 0x326c22580690e92 0xe6c1c783950f5a)) (q (w 0x15dc147882f02ba 0x1bec3618ec48c8f 0x326c313884b0c8e 0xe6c1c783950f5a) (w 0x1a24373464782ba 0xc5443985791d8a 0x17ac18c815d072a 0x1d2414f86ae8af3))) (q (q (w 0xb0400a84730156 0x3a7c24c8431086a 0x20bc0ae83170626 0x15e43238747051e) (w 0x28cc2398430802b 0x15ac2cb87491252 0x188425e884b0dce 0xc4c18c85eb0f26)) (q (w 0x1d1c1b48317062a 0x326c22785790c8e 0x546f883df0f5a 0x5741cd838f072a) (w 0x192474b42c18aee 0x1d1c00a83170626 0x5741cd838f0c8e 0x8444b882488933))))) (q (q (q (q (w 0xb8c3958a9703b6 0x185c2b58cf509ca 0x165c31d867d1292 0x5416084990e92) (w 0xa3c32387470af2 0xc5c18983190bd6 0xe3c1ca87ad1936 0x15dc1b4815d0736)) (q (w 0x14dc0ca859a802b 0x541be42498a7e 0xe541c787ad1936 0x110200ac15d0736) (w 0x1324220428f899a 0xb8e0a789628583 0x10d218bc5651211 0x31c1324499818a))) (q (q (w 0x14c02587da8ad7 0x3c840a58d248aef 0x260c21a45799a36 0x191e135859b9bce) (w 0x18c233ec62d0e09 0x1b0e0b8899d0566 0x147c15e837f01c9 0x1b0c31a86371c0a)) (q (w 0x145c4938578857b 0x243446e88eb0b56 0x162427f831b0a3e 0x254c5c286470a82) (w 0x32bc2b586150c6e 0x20a415e891302c2 0x362431a42bd8c6a 0x18d215ec2bd06ff)))) (q (q (q (w 0x71431880e905fa 0xaf40b886370b1e 0xaf642388bb134a 0x244227fc35b0a5d) (w 0xbc77b42bd857a 0x26c1e280928a5f 0x148a2c4c1470af3 0x89c51646318b66)) (q (w 0xa7c501825c8d87 0x2ac06087ab0906 0x166c31b425d82c2 0x23322cdc40d1bae) (w 0x2cfc47b859b0c4e 0x97668e891304ba 0x166e46687bb149d 0x1143c981290e22))) (q (q (w 0x39c05b82d51856 0x7843d580e30602 0x124734859a8e03 0x52c17b878304f2) (w 0xf7c38081250272 0x36142a08ee7121a 0x3c4c59786350c6e 0x74c0f481f111ee)) (q (w 0x5f42868b3f04ba 0x1cb446e88290302 0x84072417d8496 0x38da0bec17d018a) (w 0x5f4488425d89b2 0x39c76880e282fb 0x166e25f870c89b3 0x18d431b81b91a11)))))) (q (q (q (q (q (w 0x96c14f87aa8373 0x2442380c0ab0182 0x16ac174472b8c6e 0xbb4181896b0e02) (w 0x60c0e981d503e2 0x1cac2c281c311d6 0x5840dc80e5018a 0x5f471d88f70496)) (q (w 0x24446dd890d1222 0x71431b41b982fa 0x24440be81b90387 0x6e40e1894e8373) (w 0x22ec15e817d1222 0x1dec12281e282fb 0x10344c48e328373 0x142406d88288387))) (q (q (w 0x229c2a085510ace 0x71666c8e3281b7 0x132478184671889 0x1e4a15ec40d099a) (w 0x159c06d882902e6 0xaf456440db914e 0xba6317845b11ba 0x6540f1829304f5)) (q (w 0x2b3464b82471552 0x159c284882902da 0x229c2a88efd01b6 0x36e0e185411012) (w 0x36c17481c3114d 0x1e4a06dc17d1176 0xac2068e291942 0x244a0e1c8bb1bae)))) (q (q (q (w 0xbc422f865f1ad6 0x39c273860f024a 0x253c58282791a12 0xd7401d88dd08b6) (w 0x328c73584b5057a 0x36a15ec40d1592 0x9fc4af89c90e76 0x1e4c3d582bd10c6)) (q (w 0xac05b89a50182 0x5f40b088bb0156 0x248c06dc1c3114e 0x288c1b78ba0857b) (w 0x304c38a85511dfa 0x229c22d81b709ee 0x12d466341b7808a 0x159c3a68cfb0dea))) (q (q (w 0x116c0db882900ca 0x394453878307c2 0xc6c07181250296 0x10d4017843308e6) (w 0x22ec0e180db081a 0x36e15e88dd02fa 0x110c22f83c71e05 0x220dbc40d0d22)) (q (w 0x70e25184910b12 0xaf625184910011 0x14bc24a84890011 0x23dc4b987e885d3) (w 0xc6c43189890502 0x26945c88287196a 0x10340b081810496 0x5f406d882911d6))))) (q (q (q (q (w 0x4e427342819176 0x110c220845f078e 0x8420680e10a5e 0x22ec27582810056) (w 0x103414782e88503 0x1e4c2668df2850f 0x125424480bb188a 0xa1c0c08431086a)) (q (w 0x268c0c040bb881a 0xa0446e80bb005e 0x201a0c0c8bb01b6 0x379c65a84891286) (w 0x2ec01781810866 0x22ec206828111ba 0x103416040bb81b6 0xbc2068cb68303))) (q (q (w 0x110c1b08f2c8503 0xa02160c40d050f 0x22ec06d80bb134a 0x23ac0b0825886df) (w 0x2ec14080ab0636 0x3bb41b788bb01b6 0x2ec140802f0582 0x119e45d817d01b6)) (q (w 0xbdc2c883a30c09 0x64c701833d01ce 0x1e4c650803b1372 0x7d440180b70eae) (w 0x60c43181d303d2 0xdbc160824b04fe 0xa04017840d0c5a 0x22ec0be80db0176)))) (q (q (q (w 0x12544ad40db88ce 0x12846f28c448307 0x7a62068f090862 0x9fe174814f09b1) (w 0x3cb2140cf3901c5 0x229c29784391942 0x35ac273845b08be 0x237414081250272)) (q (w 0x244c0f087ab04fe 0x7a442384b51bca 0x36c2068b911592 0x2ee0be88bb0176) (w 0x199a06dc46501f9 0x16bc32941e98532 0x19f40be427f8542 0x96205dc0bb119a))) (q (q (w 0x132471b417d82ca 0x369436e872684b3 0xcbc24c42818b56 0xb062688e388543) (w 0x298a174c4eb1295 0xe5c257436f8b76 0xd3c00443a3871a 0xe9460c44679792)) (q (w 0x37b224cc45f0782 0x188c41a43338666 0x14be310883a89b3 0x21122c4caf10ce9) (w 0x1cb441b467d9a3a 0xfb41fb8c188dbb 0x1cae23e87068e03 0x1c4c6b189791529)))))))) (q (q (q (q (q (q (q (w 0x28cc27688390b52 0xf7c33e847d0c72 0x247c0d48b888ec7 0x16ac1ef856508fa) (w 0x1d8e3b1852e8353 0x1fa64188b0b0a5d 0x13b2402c14b0135 0x38c42824807946e)) (q (w 0x212e270839c903f 0x332a28cc5190605 0x355c42148738286 0x1ba241ec83d10fb) (w 0x13143d8892785aa 0x1fa44214929896a 0xcf23f4c87d108e 0x36ac783883b167e))) (q (q (w 0x139c1c8845f0c42 0x13ac2068ac91bca 0x28443b1494b908e 0xda44a583691066) (w 0x210c49481130fd2 0x20f4415887d108e 0x110c299852e8ec7 0x308c13c86150c6e)) (q (w 0x211c3b187b105aa 0x210c41e882b10fa 0x136643e884709b2 0x210c26c8d851081) (w 0x29641148a2c89b3 0x17ca297c9bb026a 0x280210fc565043e 0x1b72299ca450d86)))) (q (q (q (w 0x187426cc84309b2 0x20dc4ef88fa8d87 0x1d8e30f882a8dbb 0x102c50c47b189b2) (w 0xc0c731845708fa 0x138441b884510e6 0x2bec2fc8b03096a 0x9d430782450cee)) (q (w 0x13643e887b105ae 0x17e63618835108e 0x32e21f9c3f31acd 0x185a3d8c2291596) (w 0x28e051844108d2 0x28c21981b70869 0x241a051c509081a 0x28a0dbcf030b66))) (q (q (w 0x33644174005800a 0x12ce25984f68147 0x126430c861f11a9 0x20f63468dc08fd3) (w 0x306243ec6c31069 0x1a6a46ac3e715ea 0x10fa494c49918c2 0x23541aa84a908c2)) (q (w 0x1264494861d106a 0x20d246ac7e9074a 0x3064230861d0882 0x20d2230c3a50932) (w 0x186430e8847173e 0x20d2230c461077e 0xe5c254861d0db6 0x23542308ccf0802))))) (q (q (q (q (w 0x11863f48499074a 0x1c042318dc117b5 0x13f6230849909fa 0x118c30c883d108d) (w 0x1fa41d284fd0952 0x2b22230c49908c2 0x118634d84610932 0x20ea231c9391255)) (q (w 0x136423084998c36 0x12a630d89a688c3 0x197a27ec3e51415 0x1ec2380c6610bea) (w 0x1a0c6a547b18d32 0x23563418f168fd3 0x14242b682110a75 0x24a62f185e706aa))) (q (q (w 0x34f249cc0510705 0x1f4c415494b80b6 0x185430c861f108e 0x20ae324867d1086) (w 0x210c41584a90d35 0x394a254c6490cfa 0x1b343b6482b871a 0x176426e8c628d9b)) (q (w 0x13fe2b484fe8bb3 0xd323b6c6710c09 0xd361b683750066 0x118628284610a05) (w 0x39b24a9c0c517bd 0x1a3c230495b818a 0x103401d844288c3 0xd0c25a8a2892bf)))) (q (q (q (w 0x1ee24b1c4430882 0x2b4c6f3845f06f2 0xec41780b7136e 0x2b244a984431bca) (w 0x50c0744379881a 0x118626784608f73 0x28a4a9c14b1c95 0x75c072883b018a)) (q (w 0x13641bc840d0c36 0xcf6415833c8147 0x11c21bcc6a30305 0x33d2050c4310142) (w 0x1a3463b44718c82 0x25ce33f8d029077 0x19dc43c82151455 0x19fe33f89838c76))) (q (q (w 0xcea4d1c2150bcd 0x33a21d7c029075e 0x269603183550af6 0x3794221837b1abd) (w 0x2d1c16780f086f7 0x159c31740f18266 0x65449b827a8267 0x6fc1db42cf8aea)) (q (w 0x24de38287f6837f 0x269e1b183c71999 0x29b24dcc3590dc9 0x26ee0bb852503f2) (w 0x66c584821504f5 0x246c14489c29393 0xa4c48d40a5814a 0x8fc28480a50c2e)))))) (q (q (q (q (q (w 0x66c4dd81e2814b 0x2e0c05280110a12 0x14940fc8268814b 0x2af44cf49bb82ee) (w 0xe524cfc17b0b8a 0x3b6c29d86e7033a 0x29411f8509133e 0x78c20b8bb693bf)) (q (w 0x2af42da839704d2 0x5ec2e2852506c6 0x3b3c2914a0b8006 0x28c42d8863f0e02) (w 0x14e41af89c90bce 0x8fc4dc819d0a76 0x1ff21afc5091b86 0x179e0ac815d0e72))) (q (q (w 0xd7c2d883130a45 0x14242f3899f13be 0x1f6a1afc0a5047e 0x3b6c29d819d06fa) (w 0x142411f899f014a 0xaac0f1420b8416 0xcdc4dd82690b8e 0x282c2938525157a)) (q (w 0x67418a817b0b8a 0x14e429b8b0902b6 0x18fe052823f0a12 0x24640538a310191) (w 0xd7c520863b0bbe 0x18fc11f85091b86 0x32144dc833a814f 0x171c4eb852502f6)))) (q (q (q (w 0x295c30b84170722 0x29c052823f0a12 0xc4a053c63f0ba6 0x149c0168abd1372) (w 0x8fc28481771376 0x2c1429d40c9814a 0xcee11f8509033a 0x82e2fa86330415)) (q (w 0xe5418986e70a46 0x294284833b062a 0x1dac06480a70c7e 0x1492053c23f1392) (w 0x5640ae87fd0416 0x29e284863f014e 0x5743fe88b10fc9 0x3c0c318800e8417))) (q (q (w 0x9ec1498617081e 0x78c11f853506c6 0x82c2848c9719aa 0xc4a149c5d5014e) (w 0x2d5219dc527153a 0x2ec1afc5f50c66 0xcec0bd85d30832 0x294149853b033a)) (q (w 0x148c053820b0a12 0x14ec0ce833b190a 0x82c05285090526 0x5ec19d4293814e) (w 0x14e429b819d062a 0x29c10580a50a12 0x105e00a87d686c7 0x149a2fac33b02f6))))) (q (q (q (q (w 0x185c0bb89bb085a 0x9ec583866f1232 0x17d40ce853b1392 0x82c052823f0a12) (w 0xe02216c363014e 0xcb418a85230bee 0x10b414989b90b8a 0x1424053820b06c6)) (q (w 0x32145c840a7814a 0x142405380a50676 0x23bc1fa8e4c8417 0x77c0ae87fd0bce) (w 0x103430b820b02b6 0x77e284823f014e 0x171a105c3610dc9 0x149400482ab0baa))) (q (q (w 0xb4642833704d2 0x192a016c5090626 0xd7c6fb42938e7a 0x5ec3d6838f0fae) (w 0x191401685270a46 0x1a4c0cd80c903c6 0x29411f853b0a6e 0x1424053820b03be)) (q (w 0x2ccc32b85c6805b 0x104c0f186170336 0xcdc13480090c8a 0x5ec2938525157a) (w 0x29411f80c9062a 0xd54284820b03be 0x296053802d06b6 0x1c0ac89011bf1)))) (q (q (q (w 0x77c0168355014a 0xb628480a70416 0x1982052c15d0ff9 0x27cc53a40a78942) (w 0x246c064cba31ba2 0xb60168569014a 0x205a0efc3af0a51 0xc02134c81500d2)) (q (w 0xc5c45142ab85ae 0x1e9a18bca2f104a 0x22dc421890f156e 0xcee34d8842866f) (w 0xd7e45b80691191 0x116418f8d810c5d 0x2dc062839486c7 0x122424a8d16872b))) (q (q (w 0xfd612289c6875f 0x18c6838279039a 0x10b60ca857b0b32 0x16c4483896f0e71) (w 0x99412180148a47 0x1f52293c26b02f6 0x14de16b89210c3e 0x5642d8857f0a49)) (q (w 0x5760ae87fd02be 0x341c0afc3650885 0x125444245259356 0x22c4052453b8912) (w 0x171631689368b33 0x37522eac6831de5 0x114c79f45f58d1a 0x185e4fe80a48bef))))))) (q (q (q (q (q (w 0x2762318c6d70149 0x7543f8463385a6 0x7262f381c88c7f 0x1b4a2f3c2af1e1d) (w 0x53c47d46458b0e 0x198632087788caf 0x32b21f9c57f07e5 0x1a0c76c466f89ba)) (q (w 0x182634c86088d27 0xf42369c455186d 0x7142e243d189c6 0x118e26e8462838b) (w 0x1fba322c6451881 0x56c2ce439f873e 0x1b5e2a4817c8b3b 0xf8a033c12700cd))) (q (q (w 0x8240464127834e 0x2082104c09b012a 0x53c6d343e38686 0x190478a46e58d46) (w 0x117c4cc46e78d16 0x1a8c380c14f0dca 0x1cf600484168e73 0x1dae45386191145)) (q (w 0xb2e26282cb12c1 0x26ba139cdd104e5 0x26123bcc68d0a6e 0x9aa3d6c5090ada) (w 0xec16047d78186 0x27ac09d8b3d01ce 0xab61568dd88277 0x3072160c44b1819)))) (q (q (q (w 0x188447a47e5815e 0x103c2448d9a8fdf 0x1ff630e890e8fe3 0x1d22458c143163d) (w 0x1f4a47dc0c3016a 0x2d3c5304901848e 0xef602d83bc920f 0x7ac2c4893f0479)) (q (w 0x162616b8309060a 0x1ff434486350ff9 0x15cc1b347fd9562 0x24fe3468c6c926f) (w 0x258646d814f195d 0x3946e787610779 0x117c67d4761818e 0x10340118c8f00ca))) (q (q (w 0x1ff44658e4d1722 0x2584275814b0286 0x1d8406380e5195e 0x327476980e492c3) (w 0x1d863b08961018e 0x8fc06180b51db5 0x25be0a788da92c3 0x21844ce861f121d)) (q (w 0x2d43a483571006 0x373c06187fd1196 0x11ae23580f88e93 0x180e30c861f0c05) (w 0x243c401cd571225 0xb2c3e349858c06 0x218407181250272 0xf7c4c285cb1d52))))) (q (q (q (q (w 0x162c47a8a0f1216 0xba431b8e3b11b6 0x22943b08603121e 0xf7c4ee49858e92) (w 0x283c23f890b17e2 0x18dc46d858b0b0a 0x22943b088b905d2 0x2fc3d480ab0e92)) (q (w 0x47447a4585930a 0x277430d831b17e2 0x36f208ec8a508b2 0x243c055811d0296) (w 0x11fc3a481250b0a 0x2fc3d487611172 0x3b4c073896f130a 0x30c208ec985016a))) (q (q (w 0x283c23f84b5025a 0xef43d48cfb0f02 0x2ac05f88fb0096 0xba446d80e301ce) (w 0x232c301890f1622 0xef63b088b90ffa 0x22945078bf1139d 0x172c47a8b0b167e)) (q (w 0x1c5c51187330be2 0xf9423f84fd0e2a 0x1e045e2890b0f52 0x1a7c0a1896b1976) (w 0x22e46ab81390296 0x150448782e911b6 0x1d8448786370c6a 0x180c1de811d104e)))) (w 0x23b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25691666153878105062809606),(2,69823915677937124003561619),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,80273342496881),(14,15089819494550180372486),(18,66800826099900788803485832),(22,127008962437301),(43,923348437818286213),(51,386578382959305066761281567924922548912145),(52,16979255381),(53,14315015698960621871108),(54,66498779238544706290983045),(61,626470203544961933733667250324),(65,16980386007),(66,1153021021282099345),(67,8191286701821508419719),(72,11274756136),(79,815247201072857236),(80,41542878107970445532528149560772698246),(81,118211795648564),(82,1966243),(83,9335178530960543686844),(84,67),(92,139100368904339),(93,139649050722388),(100,1031429330310701218),(102,140203907219615),(109,995397782834733202),(117,2150128559605231334346751075393563),(118,136903426236500),(120,6530877072654526980238),(121,1148538315798208669),(122,837758051981418645),(125,116010960257179),(131,1153061709319864540),(132,1035950524204638342),(134,120958427046042),(140,1148518521837527202),(142,16912916604),(143,631424380963487401181684383864),(145,631416523462150734003743899790),(147,33618195383758859511485751713352106152208703496209),(151,262460819450183661710485979152),(153,13872496527367905673257),(157,8302003220352303644831),(158,7010609527005029589137),(169,76775645027646455489609894),(170,1148557009375518910),(171,99515802632276),(174,139103590490275),(175,8486470663288825380998),(190,31435797858558812415664148),(191,1026915284316102788),(192,123709756727509),(193,9445818456958840709280),(199,123159597981865),(207,819750800968704134),(208,1035927981531660455),(209,1035923583082487942),(210,1035927981531652230),(212,309519165702428380786294464553),(213,1711436585461522509),(219,72846304058987637320040653),(220,100616992293026),(222,13577312602189103489072),(223,4787215711312213236697871265726632),(225,547233879157993619320214716549),(226,139652070695033),(228,1139537714687156393),(232,1751958533056086060),(235,14295392392),(236,9445746396066402181280),(238,702630814726651932),(239,71335072983978957723697293),(240,1745053),(241,102266259734690),(243,15385147558008480768045),(244,170158797070203461017491916287379673071620),(253,5192923328738667914020240177209492),(258,1035927981732978822),(259,9371954913972309246110),(260,515045321926098099812703469702),(261,8560329705974398378119),(265,7047444454062500708488),(271,111225344855139287552073769),(292,5030631864864080937448332884230327),(296,1032473428561955796014758043701),(300,15101288663),(302,14698602655),(307,41875022798103199739606694292454080544),(308,1139528367697362984),(312,7181353014),(313,824256599887757474),(319,14020088508101261893661),(320,309519165776233357734404456468),(322,30225949719762040749342724),(323,628943363356115258358052716670),(327,123709488251087),(328,1711436584387518493),(329,207266331328604),(333,1711436584052023325),(336,117112082866309),(338,1153061703682113693),(340,815247201072857245),(341,1148521271354851488),(342,76473782525628771802038429),(349,544748932320315260028465684628),(350,995412629462950021),(352,12544240881519320178708),(354,1661887643107762212),(357,314470019017590703177699950623),(359,8892402627245663248553),(367,127005875339423),(368,9150346226077474152533),(369,140202833854684),(370,8449514108801221148808),(373,311994441502579288907440308268),(390,9408884439714182652111),(391,1085491217536663709),(392,1080966726785761424),(393,887298196832829572),(394,896305396087570564),(395,1117024662406365289),(396,124804368744580),(398,262470492295739760873408970758),(400,1031448572636569773),(402,11953940561512800755716),(403,990909029768831124),(409,1031448024021835924),(411,76171477175644285463101496),(413,136353804615732),(414,628942456993836971214880620676),(415,1026937276696404100),(416,1026937276964839556),(422,54504960150234700260387877024921362500),(431,1139547059529613432),(433,36573843421024009725747256),(434,1035941177416278150),(435,1035945575865442438),(437,6003850756274581760990178428919846),(439,77380144830927622167199917),(443,15385039471619571621961),(444,1085491219550281888),(445,1049465171444646025),(446,1116972980930379863),(447,16711655572),(453,15053020595190753755202),(455,923326993851793540),(457,140204712902815),(458,959380530956247174),(460,13577884560991651110985),(461,986377388634980484),(462,9408924967158731235485),(463,557138912068617926376648736870),(465,1135030266232430748),(471,8302030245798761267240),(474,1148550411634647175),(477,8892371098750475092164),(487,69823399128548118870745222),(488,9408807865323961450655),(494,8412530547011919970436),(497,1148550411634647111),(505,9445818459157327061168),(506,860288146155643045),(513,1026941673467609245),(516,1080987069898621072),(517,711654512695975969),(523,131951194325124),(527,240188780772721990180415242260),(529,841868142865284946595326361620),(534,1040442027123482786),(550,15235268791),(553,1008916275814670423),(558,1139514620848177180),(560,9408852905717610577972),(561,9445881514500583710918),(563,8043748802220925706402),(565,1004404982089482395),(566,77380661344279578105102496),(568,77380661375804228358594766),(570,9335178527112722612397),(572,1711436583985127484),(573,140204712845471),(588,126455917781044),(589,117111747141780),(591,37782510954694208404037649),(596,139101711269940),(598,1135030266232471708),(601,299612925157454736733382311968),(609,106389051208817216626221087),(611,122060220711091),(618,1153061707440382111),(620,12080578612),(621,633902378470284645024900022392),(636,309519165960714329613159235613),(637,13490266272),(638,106389641527148872808505361),(639,1085494519158989007),(640,9445746396616157946057),(645,15436906723),(647,874023451131908411224008335416),(649,633900866870027045895014727834),(651,107599010140684363212816420),(652,77380144641767090760868002),(653,126455112474664),(654,37783101282012172315336733),(656,139104395829405),(657,76473450461726246140805320),(658,64987511364648762835615913),(659,8449455562004655816817),(663,1153054006630932637),(664,9445818437715373605024),(665,9445557213542279782545),(667,140200551743609),(669,9150598491986426708088),(670,9408924972109151125670),(677,9445588745336875384989),(680,9371981927318366920809),(682,8486430125394151063735),(688,309519165813126859627061223453),(693,117110606307506),(699,963850594338021462),(700,7637744768020833730696),(702,616566985794377865346520776836),(704,14295834757),(708,77380661375778386210979984),(715,9335079439123485098071),(716,125908377215139),(717,279805582297411222430007156758),(718,70126220901799928511668391),(720,139100503318685),(721,1139543212245614780),(722,131404391702703),(723,14647097636781151133702),(732,1153060609002799277),(737,1135039063399366828),(738,17047404665),(739,1135039063399170220),(742,111225344837137533896097839),(744,16980385975),(746,140204712779959),(747,100617462030498),(748,1148557009375387855),(749,1148557009375174818),(753,1144046262788341966),(754,1080995317645164718),(755,99517749108905),(756,1144045712428351662),(762,140203907473567),(763,1117015866312695895),(764,9445818432213989630004),(767,9445881522749269713084),(768,5192923329041194570895913798467746),(771,77380144857960215047700649),(772,9335137994714801209506),(779,11342733384),(792,15570641059),(793,12282355881),(796,37783101282034715055530057),(799,95117487751301),(802,76473118411317473239965865),(803,70427788251393435224154260),(806,106389051208812818512216095),(808,4612172455571360227357),(810,9482765988852080984242),(811,140202833797328),(812,1080995317645107374),(816,1153061707440677047),(819,2150098843603716459575852614696964),(823,1153061706769506511),(830,136901278269492),(831,9408979020803647176866),(834,5030607094576655003351121006968968),(835,250093207855174735694440038473),(840,1040453574143000708),(841,1148557009375518882),(843,9408843898519966613556),(845,117659824758836),(846,136905372737737),(851,549707644132965457774102315142),(852,8191210140627843129491),(853,14352044320389790793794),(854,1787965337157812228),(855,4612100382582213353492),(856,1842008532686258180),(857,1878051628054650948),(858,1878034033720860692),(859,1715930838636208164),(860,3547445),(861,1085494518957596873),(862,3547409),(863,12148162717),(864,3547421),(865,12080308276),(867,3481897),(869,3547433),(870,8523251549349388484753),(871,1783483730447679532),(872,9408839379524223492253),(873,15385147562959034818633),(874,15099961385),(875,31133566403655155121987604),(877,122060220833990),(878,9408807865873045651508),(882,132506252460233),(883,1148550411634614491),(884,122060220645559),(887,2810185),(889,2576145825245727450618361171550216),(890,3481929),(891,3514697),(893,756685010740740136),(894,14610298737421724516418),(895,262470492037476332793191841836),(896,1153054010859282633),(897,9335169516062693638264),(898,17047683159),(899,37783101282031965873807433),(901,3514709),(902,279805582297442755326731616278),(903,900800198816596040),(904,118209782030471),(908,3514721),(909,153824911779821020458324547491185597644808),(911,70126147137343280272277672),(912,1896074823731028036),(913,37782658488106155097006109),(916,111225344864155832655675433),(917,37783101282034714652876873),(918,2040033),(921,3481969),(922,1040435979809603759),(924,132506252435657),(926,8855419053362740609158),(927,1116982327584538756),(931,954843394345042004),(933,1878069771674361948),(934,812120101089506725772176728081),(939,1144045712428294318),(940,12987512183940916576288),(941,968362990125498500),(945,100067638714420),(949,139654621364296),(950,633902378027508749007809142960),(956,9408924948467704733817),(957,12282380460),(962,631419243840446821342454792354),(963,126458267238547),(964,77078356133923176916361426),(966,9445876949321391718428),(968,9335083936124767641736),(969,1143994578694602878),(976,126035128889807458126962729),(977,999917328870219911),(982,1040457422434017446),(984,1139543212245262498),(986,9445881522745243041965),(988,10537304200),(989,1144031963700273247),(992,819735405523927161),(997,64986478234349958526271542),(999,141300466098309),(1001,17114259634),(1003,103366241058949),(1004,102266461036706),(1005,963850593599782998),(1006,1148550408278655136),(1008,1148557009375109289),(1009,106390084249006641569767504),(1010,30528513220555479965835293),(1012,9408979025751919280290),(1014,1148557009375109282),(1015,138553901179004),(1016,1031448024424554697),(1017,38093241262727706014243065101012853215571116204073),(1018,9408924972109419585698),(1019,139652339015766),(1020,122060220588198),(1021,14295670947),(1022,16912449623),(1023,1035953266741813289),(1025,138555176239228),(1026,936845489248239752),(1027,37782510954696409776521276),(1031,72241878047169870420320452),(1032,819735405523927094),(1038,140750106321055),(1039,77380661308245834894655648),(1040,1148550411634647238),(1045,1144037465621373086),(1046,29319919509904114892136477),(1047,810728206269186100),(1053,1148550411634589886),(1054,1148555360108077278),(1055,14610330271413866733609),(1060,1491011),(1061,9408924963310440538269),(1068,1013428127752904905),(1069,119688268305299409180672066),(1074,8191250689517231005831),(1075,1008886589873487968),(1076,77078245372382394145046687),(1077,1035946126091026566),(1078,1013429776953188487),(1079,12544330959009425367060),(1081,1153061704151875741),(1082,1035937876733272169),(1083,107598382910851808959569961),(1084,77380587633858430155210914),(1085,1085494518890438791),(1086,14362771508),(1087,963880279541031001),(1088,15385039454025237831721),(1089,927845989125062799),(1090,1117012568181407864),(1092,139651399213128),(1093,140202431144134),(1094,1950091627758788644),(1095,106389051217824415410806801),(1096,37783101282014371540017193),(1100,1080989268317118505),(1102,1148557009375502524),(1103,140204712902839),(1112,1153054008040243357),(1113,9408979013656820613174),(1121,5192928280801130306443337251930246),(1122,17114816695),(1130,1148557008570015906),(1136,9445746392767196111008),(1137,1148541612319907997),(1142,1335399),(1143,1148550411634647206),(1148,16979877940),(1151,812120101089538250969568321543),(1152,17114259603),(1153,1035917534291869828),(1154,1116972980930379831),(1155,9445867971813179711644),(1162,954873080286290009),(1163,1008923978503233625),(1164,1148522920622260386),(1165,12752183477),(1166,257519336712220040576608272392),(1167,37783101282034714451451940),(1168,140200551743650),(1169,1843348),(1170,140202833838288),(1171,122060220588191),(1172,76775645059170552631640265),(1173,1148536116574019782),(1174,9371648620261259255829),(1175,12138380987250208456726),(1176,3416445),(1177,14056855885013754445856),(1178,194072191795292),(1179,72846377778403339872559238),(1180,936859236700815495),(1181,1153060606586691772),(1182,1711436583582269469),(1183,9408924972660920287408),(1184,29319919509904114892144669),(1185,123709488226505),(1186,1661896989560578108),(1187,37783101322573159686963280),(1188,626467786025566774630070681732),(1189,950370033166598281),(1190,105014904504479),(1191,1302664),(1192,140204712886460),(1193,1085481869137510536),(1194,141303955308668),(1195,8892344054061624213664),(1196,140198404112526),(1197,120960574365829),(1198,140204712886453),(1199,118211795296391),(1200,896316943308701845),(1201,4361238031037259375555527426965512),(1202,140202162667679),(1203,140202162692255),(1204,999917328266281095),(1205,141295700902008),(1206,9445881521099398504638),(1208,140200014823583),(1209,1148557009375371469),(1210,9445552686847001804840),(1211,1153061707239055519),(1212,3416405),(1213,29319919527920164816945172),(1214,8449626711986313396357),(1215,8707894651363880632489),(1216,111225344855152483302187025),(1217,9445881522747390787746),(1219,15827743316089871400992),(1220,127008023134409),(1221,1080989266169765993),(1222,990909030104408265),(1223,77078356169914583492591688),(1224,23386869869015719981317701364006960530239127888034),(1225,122060220735623),(1226,131957436235919),(1227,9445872497403912011936),(1228,9445818456959310438560),(1229,819737051435286580),(1230,16711753897),(1232,9445872508951536042172),(1233,1144046262788145343),(1234,69823878766432928002285700),(1235,77078245336349749439611014),(1236,4612082381927867654173),(1237,100617260703879),(1238,732891939054749636707565772838),(1240,7933005284632488460420),(1241,1153060609606779061),(1242,140754602557599),(1243,120960709206164),(1246,12752183443),(1247,139654620708951),(1248,250091696476507745731731595284),(1249,103366375415956),(1250,1044947826982305928),(1253,1116972980930379896),(1254,16644882519),(1256,103064911087296949554421801),(1257,240188176162224716726678061085),(1258,8523301086195570983044),(1261,131403921899695),(1262,240188176162224716727684694036),(1264,116559037857876),(1265,117658549485654),(1266,1085495064887853192),(1267,126456052047926),(1268,3449209),(1270,14161469606),(1271,7010483411371183726734),(1272,141299526549665),(1273,103915996954786),(1274,1044934630963486856),(1275,1148550408412930208),(1276,12147990664),(1277,1335350),(1279,140754468339869),(1280,9445579743085422968977),(1281,169882935853116),(1282,1148541612319850653),(1283,959379434061930644),(1284,136904701436071),(1286,13490192529),(1289,7822320307240392400950),(1290,11363649245956555579433),(1291,1157562007659987028),(1293,1884323),(1294,87971467427973),(1296,4612122898381125484573),(1297,3449161),(1298,2109610787560546446077945300156424),(1299,2109610786955935926285395525107720),(1301,1153061709319880926),(1302,103915527094429),(1305,37782916796577930048897104),(1306,229256563753020),(1308,37782510945687010961489952),(1309,100617461989524),(1311,9335097462319832735945),(1313,1126024165750956215),(1315,10805313564),(1316,136350247354464),(1317,14161526967),(1320,8855464076159572877366),(1321,9408924972660920082594),(1322,37782510954696409776357408),(1323,1148555905367113890),(1324,9445818436614452674719),(1325,106389641527148872540086289),(1326,12544240884268300673097),(1327,1866199586675493380595453123526664),(1330,208919893876828),(1332,8412616117598292582454),(1333,1153061709319733421),(1334,103366375415972),(1335,127005875339426),(1336,16845881527),(1337,812122821504678280811744927752),(1339,140204712583328),(1340,812122821762973238486863757380),(1341,4612100397977322356756),(1342,4612172457770585071636),(1343,8523413689380193239175),(1344,9445818436615861977248),(1345,2292184663456931943283924251574304),(1346,812122821652252239999162458182),(1348,139653412798585),(1350,900799097895395409),(1351,1139536062601142440),(1353,106389936675054051691593757),(1356,139654083772503),(1357,6715317457704702353462),(1358,8560320698775009263749),(1359,9408965508355497320607),(1360,732891031327367257607480066056),(1361,16712081637),(1362,1031445275242299525),(1363,9371909852130196578344),(1365,1927573629621936148),(1366,849261022683239689058718654472),(1367,126458870620256),(1369,139102651064477),(1370,37782326446705681700921373),(1371,562996686424023069),(1373,139652204494903),(1375,1531305793096974421),(1376,4612100382582011887636),(1377,1286292),(1378,106390158035981836895911967),(1379,1711436585461653596),(1380,14899929301),(1381,139100905914530),(1382,139650191573113),(1383,37782510954694208873799697),(1385,118211795779732),(1386,1697887849401319444),(1387,1715902247910801428),(1388,4612100397977322422332),(1389,6715317451105015078933),(1390,9445818464106941358256),(1391,113260906135695),(1392,9445588749185166082193),(1393,77380587633869427754893516),(1394,9445881487009235861649),(1395,1026924081684324520),(1397,99516540919941),(1399,1080973868241920017),(1401,3121509),(1402,1040455223679312073),(1403,14430027923),(1404,77380144848956314797605031),(1405,1148555359034204343),(1406,1148518522441531554),(1407,1062975421308764229),(1408,4612082381927867457556),(1409,132503634845858),(1413,16711999689),(1414,139652204798036),(1415,8486470663287281696936),(1416,12148015251),(1417,11208491143),(1418,99517749002373),(1419,1153045214430617760),(1421,15643401971191922327581),(1422,1148518522240204962),(1423,9445818433865673605277),(1428,9445818456958974943392),(1429,9445746396066401747101),(1430,110511657296005),(1432,125358687903844),(1434,139653412601943),(1437,3481957),(1438,1310853),(1439,16711999717),(1440,140754200436967),(1442,139100368961693),(1443,102266460979345),(1444,1031423831812767891),(1445,140204713033911),(1446,140200014921894),(1447,1135011022027219100),(1448,103366240837765),(1449,5131994375935777747448446611333268),(1451,136351656697976),(1452,139654621216888),(1453,139650191532086),(1454,1148550412103983266),(1455,68916815457832183499653268),(1456,1035937873579024425),(1457,841874186793267153695102664789),(1458,139654620708919),(1459,124807187701924),(1460,136353804181624),(1461,136354877923448),(1462,136351656640599),(1463,136353804632184),(1464,1843336),(1465,139654621610104),(1467,117661972242516),(1468,1044962122310688903),(1469,9445872475961690423444),(1470,309519165997544756919495245870),(1471,136351656640615),(1472,136354878374008),(1473,12282405030),(1474,117112082825397),(1475,100617260531847),(1476,37783101313563760603562032),(1477,136353804124215),(1478,812120101421584147895967621137),(1479,139653413601376),(1480,118211795779765),(1481,9445881521095975510191),(1482,1148550411030200482),(1483,141295566651479),(1484,127005875388551),(1485,136354877866071),(1486,136354878636152),(1487,140202833797318),(1488,1085494519158849702),(1489,12282405039),(1490,1153054007906115744),(1492,1116992775226073129),(1493,9372026932528314458153),(1494,7895855044022208176169),(1495,139654621479032),(1496,8560329696077853819015),(1498,1148555358832672879),(1500,999899734335553695),(1501,140749770711200),(1502,1148550411634221218),(1503,17114259637),(1504,1139543209158131872),(1509,6494006103054195196039),(1510,9445579741985777082516),(1511,1499299),(1512,14362632313),(1513,139653412798519),(1514,959359089606967336),(1516,9445881514498905792678),(1517,139650057314356),(1520,111225344855152483302244369),(1521,1116992766971650089),(1522,1013431426018943123),(1523,1148557008569884834),(1524,846773498512949407),(1525,1080973869852729385),(1526,1130533264211607716),(1529,125355601207437),(1530,9408956494009484279928),(1531,9371972920119111884869),(1532,9371972920119112179817),(1533,139653413257342),(1534,5192923331761425261497770068058322),(1538,17047142521),(1539,55314924080981030422544519),(1540,103366241173637),(1541,77078245444448234050519202),(1543,1878060425221546020),(1544,812122821762973238486863740936),(1546,118211594469471),(1547,1153061709319749822),(1549,16846086342),(1550,30528513220555479965835284),(1551,138550679928953),(1552,1116994974048518160),(1553,12282380447),(1554,12282405023),(1555,1116992221443702814),(1556,1117018059497611305),(1557,105011816611870),(1558,1878051628054650900),(1559,1589821251902939156),(1560,29319919527920164816551956),(1561,77078171589914098054824056),(1562,633902378470284645573112332408),(1563,126035128835760413435666505),(1564,7674777890300112208007),(1565,7379508363184359145493),(1566,1148536116574019785),(1567,633902378470284644474674446456),(1569,9150589481488032718968),(1571,140204712902846),(1572,1531345375247114260),(1573,37782510954694208873816093),(1574,14362787961),(1576,110511657222279),(1577,15385147569556574478372),(1578,17114095670),(1579,118211393142943),(1580,13134550210373489336356),(1581,140204713017532),(1582,1148557009375166637),(1583,9150233644883486449693),(1586,1148557009375445182),(1587,9408965504507206557855),(1588,139100503318676),(1589,9298163434072474353694),(1591,1153061709319864501),(1593,16644751542),(1594,141295700902000),(1596,981897982156128310),(1597,9408924972111030313161),(1598,990910129817288852),(1599,8228216230858358964254),(1601,812120101421584151194838286344),(1603,139653010104416),(1604,127008023158985),(1605,12282282131),(1607,76170591758968490734878868),(1608,123159664599136),(1610,1148544910854889641),(1612,1148557009375109293),(1613,981902380337037398),(1615,87970863521925),(1616,118211594494087),(1617,14430150854),(1618,118211795820679),(1619,89466672332408328242364424),(1620,9335169515514481582200),(1621,1148522921024987298),(1624,8892371093253386739848),(1625,9150670547930928717944),(1626,8412674679794329354372),(1630,122060220457095),(1631,9445881483161414942880),(1632,8228216247351033626654),(1633,8228216240753963761694),(1634,314466089824209517642955071508),(1636,111225787599528250737033264),(1641,138000857333908),(1643,9297978721614351212598),(1644,127008023134343),(1645,1148557008704086178),(1646,15385147560759407583300),(1647,29319919509904113415725076),(1648,13614134027244725207072),(1649,2292179711696774801765023678332960),(1650,8265145769249046364316),(1651,127008492937417),(1652,70126110207819738898301060),(1654,1044949476249747589),(1655,70126110207823587592184006),(1656,1035943925054242950),(1657,9335178522162772680869),(1658,77380661420845722727334094),(1659,77380661434356521609445582),(1660,38386973837478274483331092),(1661,122060220211335),(1662,12987449133546267705376),(1663,66498484090639526938181777),(1664,9445881521099398168751),(1666,15053002578593220976646),(1668,141299526451336),(1669,797230053851398292),(1671,118209782218887),(1672,9408924972110828871878),(1673,8486204891529061244949),(1674,106389641527148872808988745),(1675,981897982156013608),(1676,16712081639),(1677,16712081609),(1678,2072825),(1681,314474553079800153585719410768),(1684,1482909),(1685,136350716583976),(1686,309514329740854972839673200669),(1687,1950149352387682324),(1689,127008023060627),(1690,1085497268072390820),(1691,968384433085546643),(1692,110513066606725),(1693,87971467501701),(1696,117659019452456),(1697,9445872513900143747292),(1699,9150287688079015387221),(1700,140204713033918),(1702,8597151127729539006632),(1703,235303877705788),(1705,309519165813126859626725482516),(1706,1008892638194090080),(1707,2089209),(1708,126455112523816),(1710,16711983305),(1712,8486515702034146590857),(1714,1044961020786016365),(1716,136350716846120),(1717,37782510954694208404062237),(1718,299615645240557876847810379808),(1719,13023838213587014688797),(1720,140749770711199),(1721,981897982156275784),(1723,38388006895680449608409117),(1724,1008923424519667808),(1725,103366958029716727928528918),(1726,1607853793696514108),(1727,2292184663456931934276724996833312),(1729,10738606215),(1730,2040049),(1731,1121524411662123108),(1732,17248526484),(1733,756693258620698640),(1734,1116979029250982008),(1735,9371954918371362455710),(1736,1589839395522650204),(1737,140204712829085),(1739,116010624778388),(1741,1031445275242807497),(1743,1071983720276877513),(1744,99136086568917154631327761),(1745,102762421346446116274118676),(1747,9445818456959444656288),(1749,120960574963845),(1750,92919471251589),(1753,887312492832915590),(1754,1121506819946389668),(1755,123709353427077),(1756,9445579743085892747424),(1757,16712081577),(1759,1031427680908943508),(1762,11363577188362517651485),(1763,981888634763567250),(1764,119857573224594),(1766,1302676),(1767,13490266260),(1768,105015642783906),(1769,1031441426750709908),(1773,111225344864159682557190192),(1774,1613957),(1775,11342708871),(1777,5071162016309453935514758474547380),(1778,14430126287),(1779,117112082899092),(1780,1148544913002610895),(1781,1286277),(1783,1080994217999245484),(1784,1008926177124515936),(1785,122060220784775),(1789,120960574890117),(1791,13490184327),(1792,1387190602873372725),(1795,1927607167948095544),(1796,12138502598184109940792),(1797,12544348973408136634388),(1798,1139528917520589001),(1800,1153060607593439420),(1801,92919471177863),(1802,4543769844176793034921651578470536),(1803,8560329692229227577479),(1804,16846143703),(1806,812120101089538254818597478468),(1808,1031445275242733716),(1809,1031445275242733749),(1810,140752589652176),(1811,118209647952019),(1812,125908377215123),(1814,14899929235),(1815,140752589668560),(1817,17047535737),(1818,936859236700815493),(1819,14899962071),(1821,16711999657),(1822,125906632220841),(1824,77380661380308926490812592),(1825,7933032307332180639879),(1826,9408852888124954845344),(1827,8707908163811694452869),(1830,120960709206197),(1831,140204712886429),(1832,140202833797303),(1834,1085495618804056136),(1835,8117526773515532419205),(1836,309519165702428380786294431785),(1837,1071983720074371111),(1838,70126147096801536703266948),(1839,127005875339411),(1840,8892375602350102446216),(1841,140750240481425),(1842,13490192519),(1845,118211594215559),(1848,9371648620262064889941),(1851,106390084249006641502658592),(1852,127005875413161),(1854,106390158035981836896362576),(1855,1148550411768438946),(1856,17114259622),(1858,812122821504678280811744927761),(1859,12544348973408136634436),(1861,1153061709319626942),(1864,633901470742785174533928779980),(1868,8301958181607116439685),(1871,15100870713),(1872,12282282143),(1873,14295498899),(1874,14295498909),(1876,12282405012),(1879,1040455223410442399),(1880,1035941177416278159),(1881,1153018273308360861),(1882,102763306808175503287689289),(1884,140204712411293),(1885,8707894637619850805385),(1886,1080995317645164711),(1887,1148555356684542047),(1889,1139540462795194525),(1893,614081130122143145027645145104),(1894,855787295105851537),(1898,70126184003803232857030790),(1899,851279296895164548),(1902,1157562008465047639),(1903,16711983273),(1905,86321596080264),(1906,1004404982089474194),(1908,1013429776953188485),(1911,77380587588826833874542796),(1912,9335047913926496157736),(1914,1148557008704340130),(1916,62871005538427247334113420),(1919,9335169515514951745656),(1920,65894242622850079749456006),(1921,1031444175731146949),(1925,1139543209158131871),(1926,131953610137712),(1928,1144019320927789214),(1929,92362802389045),(1932,123157517115488),(1933,65894242622850078675615876),(1935,5192923328738667914020240177209365),(1938,4807210881949974788137229211664401),(1939,8523242539399945379985),(1940,120960574849181),(1941,9371657643955940237345),(1943,1031441426616492201),(1945,8449626716386238996644),(1946,8855337975369738035254),(1949,136354877866039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2302174c2b70f69 0x28c41a43bd805a 0x114622b84511066 0x16161f2812b09ed) (w 0x1c642768ebf0be1 0x162e3a087330e86 0x1a6a301c62d09b1 0x1d8641987498146)) (q (w 0x3a7c41b88310352 0x1ed63018843034e 0x23ee30187611085 0x33c24b7c14b1419) (w 0x11144c9844106aa 0x1d9c1f284ed096a 0x11f419d893512de 0x2ea42d587b511f6))) (q (q (w 0x69c74f883708a2 0x211a3dac6031086 0x1ca430c85c91696 0x8846d086f70e6e) (w 0x1cde254883108a2 0x1d9c0a58a7717b5 0x20c4419831f0e6e 0x211434d84a90146)) (q (w 0x180c4218ba90f6a 0x1cde0d38e9f106e 0x52c06f80ab0845 0x25e437b8c11008a) (w 0x20cc39d8743063e 0x20dc22880a30c5e 0x1cdc2ac850d0ba2 0x210c34d84a91062)))) (q (q (q (w 0x210a211c8450cfa 0x368234dc67d0e92 0x20cc18f84591c12 0x1cdc21187670d36) (w 0x12a4418867d1086 0x19f44218763108a 0x12a636e8bda8847 0x28c41984d908fa)) (q (w 0x2b1c21186c3106a 0x12a233ec3d30846 0x1d3c4f4862f08ae 0x1cdc2ac83d30cfa) (w 0x20d4051883309b2 0x106c56344a98d86 0x24c44f487210c5e 0x16ac2ac872f0e62))) (q (q (w 0x106c25485f28837 0x1b0c41a80a31066 0x13642d587370ab2 0x11845ed441b8846) (w 0x106c11087670296 0xcee26c862d0676 0x114423e82930c5d 0x1cdc2ac833b106e)) (q (w 0x1d8421184d90b56 0xd14641429389b2 0x106e19a84388677 0x210a211c19d105d) (w 0x3a04228c60317b6 0x1a3c3304461832a 0x78c52b8a428953 0x111c29a867a89b3))))) (q (q (q (q (w 0x14d44be86968a6b 0x3a04537860f02f2 0x11443e887d31496 0x210414988390a12) (w 0xa4e43e84611016 0xa4c332868d0bf1 0x21f422880a31066 0x3a0412384228147)) (q (w 0xb5c05184510fa6 0xb5c37440a388a2 0x108e16b8bd88527 0x180c42180a30931) (w 0x87e2d7821e8147 0xf42152c68d0549 0xe5c238445185ba 0x210c051876288c3))) (q (q (w 0xf2c75840a38c06 0x11c625a8c308797 0xea420083c1010d 0x1fc02580990126) (w 0x90c05a8264810f 0x2641d4807c8933 0x1f60e982270426 0xacc3d88ae71605)) (q (w 0x186c1de4099846e 0x203a113c8c918e6 0xb5c1848b5d0bf6 0xef63ee80a28753) (w 0x28a2d7c5b30a51 0x38f405145b393e6 0x17ee15980a28bf3 0x180e26584d31935)))) (q (q (q (w 0x141424483ed1935 0x9aa33ec1830a06 0xb644a689f302ee 0x964147800e85b3) (w 0x1a5e3208676851f 0x225234dc47f1171 0x137461946c38c3a 0x1c8666c84168dbb)) (q (w 0x274a398c4950835 0x2cfc3cf473788fa 0x1cdc3d5879d0c42 0xf7c27b87130da6) (w 0x355c0a1812508fa 0x1e946bb87c28da7 0x4e46ab86d3121a 0x346c45346d38286))) (q (q (w 0x36144504749921a 0x18d417b891a8e9f 0x188458588f08ec3 0x1d3c68d8d570e92) (w 0xf7405a84168e93 0x1d3e3fe88ca87bb 0x26615980990615 0x13ba159c4d708c1)) (q (w 0x2b5c32547639ade 0xd5449c84168c97 0x14420b47679a66 0x1f4626b8e368f6b) (w 0x1f7614f84871405 0xc9a405c48905c5 0x399420b4327892a 0x2b4a407cd391622)))))) (q (q (q (q (q (w 0x2d46e7482f9b66 0x20ce3e88c8e9063 0x20d63a4861f1211 0x1f4c41bc6191219) (w 0x20e648480a3047e 0x23c2420c61d118d 0x1d2441c48438c36 0x243241cc83510ba)) (q (w 0x211625a84c50526 0x105a423c4571059 0x2c3c650887d848e 0x23ee2068c890b02) (w 0x211447d88471169 0x50c3d2861d118e 0x217445087491212 0x20e641c88d7106a))) (q (q (w 0x2424052842d1085 0x217445087491072 0x34dc20b442d906a 0x13ee73284fb167a) (w 0x1d2448488399082 0x10b441a885d1142 0x242409c8838885b 0x21f643e8274908b)) (q (w 0x10b43e1884510b9 0x10b641a88a10e92 0x211602080390705 0x2174216814f1071) (w 0x1d2448488a1106a 0x9e448381b8885b 0x9d241acdd11236 0x9d2145c2c30516)))) (q (q (q (w 0xc3c41a45198a32 0x20e62e886a3000e 0x174413a823f0515 0x15cc1aa8cec8517) (w 0x140436d84b09143 0x1d5c1c68397099a 0x53c54045018bd2 0x181236dc0070d46)) (q (w 0xb4c17781f90a02 0xff435185d11ba2 0xbe617c853085df 0x181414581d30a01) (w 0xa2e35183fd0ba2 0xa2a280c1f91071 0xc3c35182ef05f2 0x394400385190a02))) (q (q (w 0xa2e35183fd1142 0x394414582ef0db5 0xff44508007061e 0x187430d88c08517) (w 0xbe6119836e85df 0x16c73089371d31 0xcae195838d0006 0x15cc73045018516)) (q (w 0x395c21c8367003e 0xc1fe80090912 0xd441dd401f865e 0xc08486e486a3) (w 0x38d4197801f06a2 0x12c200fc3fd065e 0x1ce40a78507061e 0x174400383fd0d46))))) (q (q (q (q (w 0x10b41458501003e 0x1c042588998803f 0x1a8c2e8814f061e 0xa2e30e87988213) (w 0x9e2084cbd10211 0xe5407143518072 0x326c3f3814f1cca 0x10b4084861d0e72)) (q (w 0x2bdc12c84668213 0x9644a1800e8777 0x14041dd875a8a03 0x42600f8109179e) (w 0x15cc3028e510bd1 0x74c119836f0b76 0x1a8c2e8830f106a 0xdbe5e7838d07fa))) (q (q (w 0x181c17c81190bd1 0x8dc2c689d50c66 0xea217cc38d0d46 0x266427483ab0fea) (w 0xff4351814f0dca 0xea65e88391071a 0xe3c1198e5f0345 0x39946b8830904f2)) (q (w 0x4fc16a82f90d46 0x4241b78bd10752 0x60a00fc42d003e 0x3582084c6a3029e) (w 0x105464583f715f2 0x1d6c6b9823303f2 0x2cf40738259106a 0xc3c6878b291502)))) (q (q (q (w 0x1f7c30e8895029e 0x10b42e886a3003e 0x4fe30c88a6803f 0x29ea17cc30305ae) (w 0xadc15788a51876 0x115c11982f9052e 0x4fa17cc79508fe 0x29bc17c836f8d1a)) (q (w 0x186c44d42f98fbe 0x1daa17cc2f90753 0xbe40a18b1f0d1a 0xc0217cc7df112e) (w 0xb7e16a82df0466 0x1d24216801f05f1 0xdbe1b7842c85f3 0x4fc1ddc46d14a5))) (q (q (w 0xdbe3ef842d06de 0x18343078d4d10fd 0x12d41678675093e 0x20ec2e98a53114a) (w 0x229c16b81550d1a 0x50c3ca87df0c32 0x1cd2167c14b0ede 0x8fc2b589f305e2)) (q (w 0x11b416780a288db 0x225c3ef842d06de 0xea417c8893003e 0xbe669981a2859f) (w 0x1e5a0bac1750fad 0x1d6a1b7c47d0906 0x2efc71942f985f2 0x56c4f98dd10e6a))))))) (q (q (q (q (q (q (w 0x9ca0adc2af047e 0xabc0ad8b4d1012 0x5d417c415b847e 0x38cc2e28e791732) (w 0x20241698dd1047e 0xb3c0ad8b831236 0x56e0518619177e 0x22fa139c2290605)) (q (w 0x155c4e842cf8c3a 0x206416085ab063e 0xb0644b88bd119e 0x303a236c4cb0d2d) (w 0xd6c23144e982ca 0x12438d44638bba 0x1cac68e88608a03 0x213439688531426))) (q (q (w 0x215442e84191616 0x2dc3ad4531967e 0x2b4a2f4c40d196a 0x33642f48ddd018a) (w 0x2942068b0b167e 0x181e298884f0bd3 0x303c43187131cf9 0x5943c784831aae)) (q (w 0x213c2ac899b0182 0x2b0c3c746338b56 0x218c25e8a330906 0x18cc22783df1aae) (w 0x165c22788610b56 0x2cfc42a860710a2 0x214c1ef8e3b101a 0x213c585884d10ba)))) (q (q (q (w 0x52298c72d0a62 0x8fc06180b51732 0x21dc59d8b1a8c0f 0x30c754463382ca) (w 0x1b6e11f8b9907ba 0x2a62372cb0b0b2d 0x2cec62c47019aae 0x231a36cc6d90e37)) (q (w 0x2bda39ac7010bd2 0x11420b83710686 0x2cf40738d0f0de2 0x242c23e86d306ee) (w 0x22d422a831f1a3a 0x231c216855f0e6a 0x1b6c05188d70e02 0x2cfc47285310e5a))) (q (q (w 0x322a369ce3b1046 0x27b2380caf71412 0x1c863908015033a 0x18d2343c4550d0d) (w 0x2824221861513e2 0x1cd63808721167a 0x1cd413c82f70c69 0x14c43808721167a)) (q (w 0xb5c17447018da6 0x22546ab888885d3 0x1a42cb80ec8e6b 0x3040a080e28b2f) (w 0x86c28087728e73 0x14060a189ff0a66 0x1a5428087e50f31 0x396418f874f00d2))))) (q (q (q (q (w 0x17ca280c16508aa 0x1e643978739175a 0x16ac448829f09d2 0x1d5e0768d1d1196) (w 0x173c3c187390f55 0x120423b821d0dfe 0x13b41cc85f30bda 0x13a4389872f111e)) (q (w 0xa742d583df1aae 0x2a4448829f0532 0x1d5c25f844f01da 0xe661ef80a50a02) (w 0xe643168b970c69 0xf7c05285010eae 0x355c31187c88733 0x9e40ce80148b9f))) (q (q (w 0x4e43b5c9bd167a 0x1d5c1cc85cf05aa 0xf7c44c80a50a02 0x1c043a743998e6a) (w 0x2cfc71d85310b2e 0x165e60787128a03 0x49409c87bb09ea 0x5942cb45cf8b56)) (q (w 0x1ce45d545978b56 0x16ac2f986230f56 0xf7c2cb84ed0906 0x16ac0b282c5089e) (w 0x12fc615876a858b 0x355c2e782c5097a 0x3b422783df1132 0xe640b285010352)))) (q (q (q (w 0x2cfc36987010e6a 0x7b411e41a98a62 0x28b4180806d0222 0x2e22036c0cb014a) (w 0x16ac2bb8483175a 0x232c0738799016e 0x7b668e81e101c6 0x1dcc3dd80491449)) (q (w 0x265c500881d08e6 0xc7c4658695056e 0x7b407684551cb2 0x13e20f6c3df14de) (w 0x347446542c58b56 0x1dcc3cc8221058a 0x355c0f6814b0286 0xf7c44c80a50352))) (q (q (w 0x2cfc29887010e6a 0x355c47541a98da6 0x1c0459f81a91662 0x1b9413441a99616) (w 0x7843c541ed902e 0x355c5538a330906 0x205c22783df0b56 0x7b44138b0b1026)) (q (w 0x6a440d86d30e02 0x204a162ce3b167e 0x2054224872b1616 0x205c0f68827058a) (w 0x38ec59f81a91036 0x28a0d4c7010da6 0x38ec59f81a90db6 0x2e641ee41a98a62)))))) (q (q (q (q (q (w 0x355456141ed847e 0xb16523879b1a1e 0x12141c583d71c39 0x23fc20e8eb5003a) (w 0xb1445e82c10896 0x145c39286f70e16 0x21c41b4831f0c66 0x16ac0b2855911a6)) (q (w 0x225a160c8cf1032 0x1b6c05182c11616 0xb0468e88da8583 0x18d476e88bc8583) (w 0x1b4c16088ab0bd2 0x1cb459f8e3b0a62 0x1a7c5a081a98352 0x18ac46641a98352))) (q (q (w 0x1cac4aa42c18352 0x2cfc2b888eb121a 0x237422a86350c6e 0xb1658588a70e5a) (w 0xa1a1ccc62b0351 0x233420689b71b56 0xa1e16288bb0732 0x20121ccc7cf0145)) (q (w 0x2eac0e183a30802 0xf7c39785f30436 0x20a446e874b0b56 0x38ec34a86a112d6) (w 0x32d42ab80230052 0x2c2c453862d11d6 0x22ec217842908e6 0x243414383ab058a)))) (q (q (q (w 0xa631a8b3f1a32 0x2dc0628cd90f25 0x22ec0148ad3081a 0x106a014c2c1058a) (w 0x10f20e1c009057a 0x201a143c0d90696 0x138434842bd88ee 0xa631280288583)) (q (w 0xa2162c5ab0ca1 0xa631a81a90d12 0x28a0d4cd83082d 0xa740f44401905e) (w 0x1caa0f4c26d1092 0xddc378429d88aa 0x105c01b811a8837 0x2cf44a78b111b8e))) (q (q (w 0x2dc00a441d8272 0x4e466c8b3d01c6 0x32ac5704429881a 0x2c40f4442f95ca) (w 0x2de45d841e9815a 0x99613280a2887b 0x3c0223bcee919d9 0x12161f883e710da)) (q (w 0xd661ac8b790709 0x1cf227cc0091e35 0x2f942468501801e 0x4c280448d893a) (w 0x177426e8a2a8a03 0x15c6577877c8a63 0x12ec1a2892f0675 0xd1600784f88677))))) (q (q (q (q (w 0x13e624984a70a01 0x165e24784a10a01 0x118e05284631dea 0x14022e7c3f10a01) (w 0x141c28183f90996 0x1884453415182a2 0x3a42283c0291136 0x10922eec397071a)) (q (w 0x188446f45e98636 0x194631288568c67 0x3a1a34ac21b1b69 0xa46ac46d38892) (w 0x123c05084328db7 0x3bc432f40a18c7a 0xac615880a28dcb 0x10c2380c4d71a2d))) (q (q (w 0x103442c47359e06 0x1cf61c88eee8e73 0x20a23a5c66f0919 0x117433146db8db6) (w 0x98a22ec47308fe 0x1b6a3abc177055e 0x117c56446db9aae 0x123e247873c8ed7)) (q (w 0x28aa165c5cb0595 0xf2626e892b0792 0x176c26b8f031bdd 0x41c4c18a6b0862) (w 0x10341e48ef10dca 0x1a0c31d861d102e 0x1cf636d88250f9a 0x12ee1ec84bb09d9)))) (q (q (q (w 0x86c1f28d8b060d 0x281a2f7c5ef0bda 0x1384354476f8182 0xcd463e46a985ba) (w 0x11cc23e88150196 0x1df636d8d2a866b 0x1b401c813d00c9 0x2ee406f86d1145a)) (q (w 0x4d41ce80c112e2 0xb5c3e684bf0f5e 0x2054241878b08e6 0x12d444f882708fa) (w 0xcd437d406d901a 0xf440908d17007e 0xb5c35480f3088e 0x205420684830f16))) (q (q (w 0x4d444f882708fa 0x227c41384830f16 0xc5c529887481e7 0xa4c40b413d8a82) (w 0x1b640684b500da 0x209c23e8ea51029 0x494094878b14ee 0x8ec7314335901a)) (q (w 0xcd46b688230d1a 0x1b416b888f0eca 0x4f431787430e32 0x116c04887cd101a) (w 0x1b636d88251026 0x1b6c412847b1a81 0xe7636d8d68866b 0xe7440b84e101e5)))))))) (q (q (q (q (q (q (q (w 0x1b6406806d0f5e 0x1b942db870104d1 0x1a0c3e685db0cc6 0x1ccc2f740f38c76) (w 0xae44c5862f0e82 0x11743c585a90b7a 0x383440a845708fe 0x209404884d71a2e)) (q (w 0x350441186830db6 0x227c6a485c901e6 0xb5c36d88250baa 0x78440a40f388e6) (w 0x209c241878b08fa 0x1b6406806d01e6 0x3284079c2d71495 0x9a448086fa84d3))) (q (q (w 0x14ca134c80d1bd6 0xf7c3b288230d1a 0xa4c25a84ed111e 0x1d0c38c806d0286) (w 0x1f34406813d0c5e 0x9a4409845b0122 0xa4a09ec6db104a 0x4f4134c7af09c2)) (q (w 0x211c051413d901a 0x12841d8881518de 0x1ebc34186db104a 0x1cf440a439d866a) (w 0xe744ae80a3108e 0x12d426b87af1a2e 0x20942ea889f066a 0x2f5424d43358db6)))) (q (q (q (w 0x103474087d31cd6 0x206c016851a873b 0x2adc54980a30a1e 0x12d41ce881508ae) (w 0x209419a88270122 0xcd63c582930db6 0x1e2c19a812904d1 0x135c26e8d1684d3)) (q (w 0x203409e82690526 0x3024051406d80da 0x20940368d40827b 0x138c434406d8db6) (w 0x20a43be806c84d3 0xcd6347850480db 0x1b440c81491052 0xf462678d40873b))) (q (q (w 0x1b440c8829073a 0x20a21cec6db104a 0x2094036881907a2 0x1d2c28143d18db6) (w 0xe741e8861d102e 0x20a434786db104a 0x1b440c81490bd6 0x1b432b88188293)) (q (w 0x1b6c4128d411052 0x2adc21780a2873b 0xacc4138af5080a 0xe943378d170916) (w 0x17ac34787cd0122 0x205c1ce81490f16 0x209403688190c3a 0x133c28188290db6))))) (q (q (q (q (w 0x1b6c412861d102e 0x20a403688190d1e 0x19bc1d785028123 0x20a43478d41099e) (w 0x1b6c0368819104a 0x53c1ce8091102a 0x345a048c06d1032 0x195c59483f71c6e)) (q (w 0x187440b84cf029e 0x206434786db104a 0x244411882900da 0x1b636d88250c32) (w 0x28a048c34f18ad 0xd3c721414996f6 0xebe196871e873b 0x1fe4222804119e1))) (q (q (w 0x2fc05143d18882 0x10be48d80a2817f 0x28a09bc137193d 0x31439842438486) (w 0x122e34c85b888bb 0x126e32b868f0cdd 0x28a0b4c1690145 0xa8c051426384c6)) (q (w 0xabe15780a28547 0x28a063c0c70145 0x92c067426b84d6 0x2d605a80a2819f) (w 0x28a061c0c30145 0x8fc051416f82de 0xb0e12582c2847f 0x28a12fc25f0145)))) (q (q (q (w 0x904051426184c2 0x5c60b880a28483 0x28a0bbc1770145 0xafc051417b82f6) (w 0x138e4fc80a2857f 0x28a287c9f50145 0x28ec051451b94da 0x16e65d280a28b6f)) (q (w 0x28a2f7cbbf0145 0x2e14051466f96a2 0x1b465c880a28d53 0x28a36dcb630145) (w 0x2c5405146e595fa 0x1c0657080a28df7 0x2d3a38fcb670145 0x309c05147318496))) (q (q (w 0x1d2e5a480a28e7b 0x28a3b2c7cb0145 0x3264051477d98d2 0x1ebe4e180a28f17) (w 0x28a3e5cc250145 0x1fb405147cd92ba 0x21604280a28f9f 0x28a3efce230145)) (q (w 0x36cc05147e59b7e 0x1fe65e680a28fdb 0x28a402c9b30145 0x55c05148099c4e) (w 0x43608680a282af 0x28a406c24b1cb9 0x63c05148139c9a 0x205658880a2831f)))))) (q (q (q (q (q (w 0x28a40ccaeb0145 0x1684051481b9746 0x100e20180a28b43 0x28a35fc6bf0145) (w 0x325405142e585ca 0x208e73c80a2903b 0x28a04fc09f0145 0x255c0514827997e)) (q (w 0x1ee03d80a29053 0x28a15dc2bb0145 0xaa405147e18fc2 0x20be5a280a28553) (w 0x25220e4c1c90145 0x2e405148358496 0x20e654780a28173 0x378a2b5c56b0145))) (q (q (w 0x179c05148498496 0x1e463c880a28bcf 0x28a342c6850145 0x92c2be45d78bae) (w 0x1fee3fd80a28afb 0x3b5a323c6470145 0x92c19b48698496 0x32606480a2866f)) (q (w 0x28a0dfc24b037d 0xb405145278a4e 0x21c65c180a2805b 0x28a08ec11d0145) (w 0x365c051487599a6 0x1f5e3eb80a290ef 0x28a444c9610145 0x203c05146078c0e)))) (q (q (q (w 0x89e11380a2901f 0x28a3b0c7610145 0x7b405140998132 0xb6616c80a283db) (w 0x28a0bac1750145 0x126405143dd87ba 0x20c641880a28933 0x28a20ec41d0145)) (q (w 0x1d5c05148999a52 0x92e12583ae8147 0xebe45b8029115d 0x17123abc5d11899) (w 0x3a7c40ec2ef103a 0x1cc44c882c291a7 0xb5c4fb8db90612 0x17143478a051c8a))) (q (q (w 0x53c3ab87e711a6 0x432469cc4d1d3e 0x14dc182410d8ff2 0x152e5dd854a8ff3) (w 0x1c0616b87010b11 0x1c0455b8a050515 0x1d3c45487e70d1e 0x3134469814f0eae)) (q (w 0x396c1b947018bd6 0x1c042e241b38366 0x207440b4701834e 0x171240ecc4d0e02) (w 0x207455b828b11c6 0x1d3c4548701102e 0x1c0662688d30eae 0x20a455b830f0515))))) (q (q (q (q (w 0x234c6268701118e 0x22a43ab874f029e 0x180c3fb428b8fce 0x1a8c145814f0cfa) (w 0x42614588c70212 0x1402187c14f1051 0x207a248c4910946 0x128e26982d70d1e)) (q (w 0x12540a881190b11 0xc2433081eb0a02 0xb5c34784a3060a 0xa2c08485eb0fee) (w 0x4263f388bd13c6 0x23046ab86211199 0x42408cc8c90052 0x5461f385ce8213))) (q (q (w 0x3e22c4c9db0bc9 0x2bd4230446588ca 0x133c2828da702a2 0xf4c1f28eca88c3) (w 0x1414078877e8a0b 0x3c609a880107ca 0x4d61aa8e350ecd 0x243c4b58cdb0cc5)) (q (w 0x16ac282c6651002 0x173e095822119c6 0x1a42301c4e10889 0x1f142e784b50fae) (w 0x5840b282970c06 0x1cbc4988c0f0ca6 0x200428285ab0be6 0x173e1aa82210ab2)))) (q (q (q (w 0x17ce24189330521 0x14a2288cd7d0a21 0x10e430880c510d2 0x31455246618862) (w 0xe7c2f585008cc7 0x19f630f8856873f 0x263439c8181073d 0x23b418a4181881a)) (q (w 0xe3a380cdfb016e 0x32946fd80b711da 0x328a193c181064e 0xc9c206828f0e02) (w 0x23b418947018302 0xa3c21c832f0302 0x606193840d0e02 0x21640c082590025))) (q (q (w 0x14020c0c40d064e 0x60424a84891286 0x14ec30d839e851f 0x1254147869d0e72) (w 0x13f20c0c1810912 0xbdc33d428f9b22 0xa5c13543278ce6 0x1d1c498816f0ca6)) (q (w 0x17b44b4872f02ae 0x386419385c9132a 0xf9445d828f096a 0x52c1b787710c42) (w 0x22d440785ab13c2 0x138c3cb88310a5a 0x267445b854500c6 0xd5c6744157915a))))))) (q (q (q (q (q (q (w 0x73c0b78747064f 0x20c40ab82370b1a 0x52c1de415780c6 0x190426b8672865f) (w 0x3b4314884e873f 0x10e675d843e81db 0x24f2034c0690ff9 0xf9c2ee453b853e)) (q (w 0x151652989be87cf 0xb44168ac30f4d 0x239c4bd88f30156 0x242431c83df0c4e) (w 0x12fc034847d0896 0x20042b485448bbb 0x1a341dd454591e6 0x188c73b8911024a))) (q (q (w 0x25e438988f31002 0x1a423e844b14ba 0x177425f854511ce 0x281438245458c4e) (w 0x17762a288d91002 0x1a431cc29f1351 0x17743d386738896 0x1f4c31089108bbb)) (q (w 0xb611f802d11e6 0x100c3d345dd8bba 0x1c0623984870d3b 0x24242ab82e10e0e) (w 0x200422580691052 0x2422170c8e7029e 0x1c8c162882513ee 0x53c4008a050f4e)))) (q (q (q (w 0xb84034844b0e0a 0x151446c85dd11ce 0x10ba162c61d10be 0xb442f42e18192) (w 0x112e40085d6805b 0x109c74f847d11b1 0x1c94365870b0362 0x23622a2c1a70e4e)) (q (w 0x2444487808319f2 0x33122ebc23f0fa6 0xc3c46c45dd890e 0x1d4c56389090bba) (w 0x175c24384270e16 0x1f4c48888e71002 0x151462c430f847e 0x47406f8161008a))) (q (q (w 0x16840a180bf0552 0x206c18f830f0f4e 0x157c43881851002 0x4a4562418591ce) (w 0xaa449188d88553 0x1acc3898ac30f4e 0x2ac3be811d0e02 0x239c18f81a7030a)) (q (w 0x23243e98911005a 0xb642f823f058a 0x5a44e580b5013d 0x5d401688251356) (w 0x200440d877b0b66 0x272a016c85f047e 0x53c40a8d0f167a 0x217c016845511b2))))) (q (q (q (q (w 0x3be2016c2c51192 0x61603283f900ea 0x234292888503aa 0x37946b0819b0ef6) (w 0x272c20a8c8b048e 0x39c6878b3d04b2 0xda422a88d9029e 0x614442430f9002)) (q (w 0x39c6f2808d0a4a 0x1054400814f04b2 0x91c3bd81d503a6 0x337c3d341859396) (w 0x131407180ab1b1a 0x2444089818511b2 0xc3c4e582470fa6 0x1e9a292c3690226))) (q (q (w 0x149409281431282 0x24440c288d9098a 0xda44e582470fa6 0x1d8a0c2c113061e) (w 0x149623f83e1098a 0xa4c25a8c2f09dd 0x44c18785251222 0x52c3bf83e1024a)) (q (w 0x50c3d3847f015e 0x614687814f11b2 0x1132149cb3d030b 0x2fb432e852905ee) (w 0xc6c47381790b7e 0x1c4c4bc84271b46 0x13146bb84ef121e 0x5e623f80af024a)))) (q (q (q (w 0x243a174c68305d1 0x244417484278e6e 0x50c3d3812502f2 0x23640a5877f07c2) (w 0xadc2134179829e 0x1dfc1f0812502f2 0x23640a187a70296 0x1cdc4b54179829e)) (q (w 0x183c29289110cea 0x6e43bd82790422 0x1e9c1f081791ba2 0x52c0a188d90efe) (w 0x6141498125029e 0x2324089830f1002 0x2c5a0bcc2c510be 0x6161c683970962))) (q (q (w 0x133c32b83a505c5 0x2f4059838e8527 0x205c2b38b8c858b 0xc3e025804f0ee6) (w 0x1b2c3168127118d 0x1ccc3a186f70e8a 0x89a213c5670e82 0x1a3413942279aae)) (q (w 0x2324323863684e7 0x18546e98619018e 0x89c46680c704ca 0x17141bf88c88963) (w 0x89e2588227018e 0x18545c38d5d18e5 0xdfe7148dd30fb6 0x34743dd85f31195)))))) (q (q (q (q (q (w 0x2e1c63984b19aae 0x1e6409c81250c2a 0x52c3b983e10286 0x392292c89501c6) (w 0x13dc38a8a23061e 0x38c092889510fe 0xc3c25888c8861f 0x10cc21a84730636)) (q (w 0x1e643b983e10a4a 0x4e40a189e30296 0x225411380e3024a 0x1dcc1f084b0861f) (w 0x50c4f1814b0f32 0x12c611381250272 0x14961bf889501c6 0x91c2a2c7d30b89))) (q (q (w 0x1494464861f10a2 0xc3e1bf830f0fb6 0xce421a86150a89 0x14a21bfc30f189a) (w 0x251c07485a90042 0x172c25888bd07be 0x232c3508541118e 0x2a8c46088cd112a)) (q (w 0x357468e86350c6e 0xdfc46480291aae 0xce423984350c22 0x1582187c30f0cc6) (w 0x2cec28a437f8a9a 0x12c625a8762886b 0x115418f841b0e99 0x2fc132441b87c2)))) (q (q (q (w 0x187c08c42bf857e 0xc0c14b82668a2b 0x12d42b981250286 0x294c1dd8bbd02aa) (w 0x46434687e71076 0x231c17782d70212 0x99e08c8c4d0232 0xc3a1ddc0c11ba5)) (q (w 0x15b42c1840d139a 0xe0c1a983950712 0xcb471485991296 0x252c06380e4861f) (w 0x3921a9ce290b32 0x38a42cc894b0856 0x1e3c14f8860872b 0x151620682ee8a4b))) (q (q (w 0x9dc2a6cbe304ad 0x120c32987550d72 0x243c14f8b7111b2 0x16f42a288250f4e) (w 0x6fc79480ab0b52 0x21141a983951c42 0x15b4187834506ce 0x3cbc1c483830b06)) (q (w 0x103c3088615065a 0x38a42cc894b081a 0x1ae43e9854c837f 0x194c69187551222) (w 0xd4e5f18a20861f 0xd4c3e986230175 0xc3c2d4852902c2 0x23cc484829f0906))))) (q (q (q (q (w 0x209448788d90f4e 0x31440685830afe 0x185419684190156 0x6fc24283d30c22) (w 0x464714840f0b32 0xe94257430f881a 0xd9e4c38aaa86a7 0x3884125856d061d)) (q (w 0x103c0df848506a6 0x171a187c5991c52 0x25fc0b68cb3074e 0x18441968f33133a) (w 0x1ee21cac1bf081e 0x16644a5830f0182 0x22187c3951c52 0x20341d28545877e))) (q (q (w 0xc3c2a0824b070a 0x252c207832d072a 0xc3e0df8e290b32 0xd4c215894b0f71) (w 0x38a42078599090a 0x8742e64395837e 0x153614f86b48857 0xe54125856d05dd)) (q (w 0xd12125c30f081a 0x25fc1c283a7077e 0x103c308832d0b0e 0x6fc71485991296) (w 0x203451f8544861f 0x29a1cac611070a 0xd142cb83a70cc2 0x17c2053c40f0c1a)))) (q (q (q (w 0x8842e584bd19c2 0x23cc3bf87a7025a 0x46441288d91212 0x24444b58a2a8a8b) (w 0xbbc47986210ac3 0x15b405383c30782 0x19241ca85830afe 0x252c206832d0496)) (q (w 0x38a42078599037e 0x15142b040a7861e 0x92e2398649094a 0xf4c12586bf06a5) (w 0x92c30e82268497 0xf041c285410ada 0xfa41e183eb077e 0x1f7c1d28d5d068a))) (q (q (w 0x6fc242830f014e 0x1854207840d1296 0x29e714832d0b32 0x6fe3cc854d1195) (w 0x12544368c390a01 0x1446cd832d0fe2 0x29c1508e29082e 0x92e2b68e16844f)) (q (w 0xe0c2cb845f06a5 0x1441ab839d088a 0x101a1a2c2ef061f 0xfa61d2839592de) (w 0x161c3228f2f0746 0x1441258344880f 0xa847148417044e 0xcb405383bb1b36))))))))) (q (q (q (q (q (q (q (q (w 0x89c1878406868b 0x366c1508e29082e 0x101e19680a70776 0xe9411383bf0729) (w 0x48a1cac0a71b36 0x48e54f81a103b6 0x10ac033829718b5 0x1c5c2d486c10e66)) (q (w 0x12fc2798ce30e3a 0x19e096822111fa 0x19c3e281230085 0x1dfc2a289110c76) (w 0xf041d183c3078a 0xfa41cb83b907d6 0x242447987a7104a 0xe142a0858311b2))) (q (q (w 0x2ac05483d3072a 0x14412584731ba6 0x89c18783450232 0x366c1508e29082e) (w 0x101c19680a70776 0xe242c189cc80cf 0xc3c1a2811900ce 0x105c02882270496)) (q (w 0xa841dd832d1c52 0xc52033c0a71b36 0x48e1c4838100a2 0xc641c280630af9) (w 0x38a42cc83151396 0x29c150832d0d52 0x19a187c0670afe 0xe141ab8b9d1a36)))) (q (q (q (w 0x15fc18780510496 0xbba187c067065a 0x144125838506ae 0xcb418780670afe) (w 0x12bc0318834861f 0xc541cd8319070a 0x48c1d283fd061e 0x366c15080670afe)) (q (w 0x38a405386a90776 0x3402033c32d0b32 0x2fd419a40a78d1a 0xce01986b08247) (w 0x382187c3df0fc5 0x5ec3eb40e18096 0xc562d3842082f7 0xc664518d7b1191))) (q (q (w 0x187c041862b0231 0xcd62648884865b 0x14021a2c16f04d5 0x10d438443818b7a) (w 0xe266d1831f0a8e 0x3f21cac9931145 0x3f6087809300fe 0xdd41b680190065)) (q (w 0xce52b858a8033 0x1ea2087ccd7109d 0x213a1bac36f0d36 0x4b439b439b9536) (w 0xee655d884e8747 0xeee1c683970955 0xcb619685d110a1 0xbba01ac03506e1))))) (q (q (q (q (w 0x31ca1b8c7e719b6 0xdc44a885970baa 0xdc6133862d0bd6 0x22a445e886f0f31) (w 0x245c317873b12f2 0x99c2b1832d06e2 0x312472743bf8506 0x1cec4bc88a9077e)) (q (w 0xcb41b889170c5e 0xcb614182670ac6 0x50c53b851510a1 0x22a419680af0f32) (w 0x17bc639432d86e2 0x186408c88cd0c5a 0x187c46c43718232 0xa8c2328808877f))) (q (q (w 0x1fec3f683130562 0x31c6e686d11026 0x31c4af80e48627 0xfae312885287d3) (w 0x392203c61b11a1 0x73c036440f8186 0xfae2db83ea839f 0x19d42f085df02bd)) (q (w 0xfac46e89211b12 0x21dc43a82af0b66 0x103c010866f00b6 0x57e1b880c3000e) (w 0x57a1f5c625114d 0x240a0afc0c31246 0x133c1de85371076 0x1a8c2dc872d1396)))) (q (q (q (w 0x103e0a78815082e 0x272c20786190f25 0x103e396814f102a 0x9aa0a4c6990291) (w 0x17ec132442b8562 0x23742f78f18886b 0x57c207845f8c32 0xbf440a446586e2)) (q (w 0x119446c86350932 0xdc40af840f10ce 0xa46ab8b8e82bf 0xe1c28f8340881f) (w 0x111400183c1073a 0x3394402446580a2 0x12162228c1b1056 0x3852252c3410739))) (q (q (w 0xc3c88341073a 0x316a1a0c05106ae 0xe762fd87cd0762 0xec61d683a70705) (w 0x19d410882170085 0x3742d982fd05e2 0x1854006887704c6 0x103c22f88d88423)) (q (w 0xbc63088a7e842f 0x2d62207c8750ce9 0x343c67d84cf0e5a 0x133c602814f01ce) (w 0x53c0738d0f19f6 0x57e1b8815f042e 0x305210bc61504c9 0x542768343082a)))))) (q (q (q (q (q (w 0x1c6437b83df14e6 0x10ae05f842a88bf 0x158c2b3815b1099 0x1941978c048993) (w 0x4b451c451f8faa 0x1da41b7878f07c2 0x14c21582970da2 0x116c010866f0046)) (q (w 0xa5c22f8d4e8a8b 0x217439588550a4e 0x147c087884f016a 0x116c2a283131022) (w 0x1b40228649109a 0x1c240b0871a88bf 0x23ac05a8a5d013e 0x245430c87931176))) (q (q (w 0x2d43ad409f8992 0x11cc15d83748a3f 0x17ac0ad851f013e 0x1940a58a010d4a) (w 0x324157866f0ad6 0x10bc6e882d305ae 0x13ac22f8bcf047e 0x27e324806d0c5a)) (q (w 0xaee4268a691239 0x2fc16c8c7f0241 0x4ac3c787b30c32 0x8846bf8125025a) (w 0x2e8429f885d0b92 0xb661f088710a12 0xb6422fc61b10ad 0x213c3b483e10576)))) (q (q (q (w 0x2454438884d021e 0x12c01c80370076 0x132404f800d07d2 0xe6022864900da) (w 0x16c4088d3308bd 0xb4c17c409f80a2 0x27c5e78871085e 0x187c01c805b00a2)) (q (w 0x33a201cc15f06e2 0x31c44486070b26 0x39406485eb0186 0x18b45e7842f02b6) (w 0x11c4222409f86d2 0x266c3ad845706ae 0x39405580c3016a 0xabc0ba42d98faa))) (q (q (w 0x120c09482d882eb 0x253c271878f0f66 0x57c1b8809f0c3e 0x382c457409f8072) (w 0xb6638989790c36 0x186c71985ef10ad 0x17bc42742f98c3e 0x31c30c861f1176)) (q (w 0x20442f7879288e3 0x31fa28fc0b50186 0x7740948c2b085e 0x30bc278861f0c32) (w 0x2ac1b884b508e2 0x31c1b7809f122a 0xbe2238c15f017e 0x30c1b8800d0d22))))) (q (q (q (q (w 0x149c30c851e8a4f 0xbd4090451f8c3e 0x147a03fc07f010e 0xb5c58642f588e2) (w 0x323a238c84f085e 0x204c20684e30ed6 0x187c32484eb08e2 0x138e546857088e3)) (q (w 0x147e271814b01bd 0x4041108049011d 0x19942f781dd0ed2 0x1c7461786bd10ba) (w 0x50c0a584f71472 0x115c28f80e9024a 0x23e2f7884d08fa 0x12415d83e3144d))) (q (q (w 0xcbc092876907c2 0x213442b808f077a 0x115c62a861b0bde 0x187c264847108fa) (w 0x4e406f408f80da 0xf84024891c8203 0x11f422b878317ee 0x3240a5813f0c32)) (q (w 0x2d6c5e7842f01be 0x11c430f84c9011e 0xdc401c809f05ea 0x121201cc06d02be) (w 0x1ebc444842f05ee 0xbe2047c8f90bf6 0x4f40478bc103da 0x17ec2758371047e)))) (q (q (q (w 0x106401c811d11f2 0x301204fcc0502be 0x19204fc09f0f96 0x40426f866f0f46) (w 0x2fcc27c810b01b6 0x20bc20181490c2a 0x2fc0a180b9057e 0x17ec1b88839013e)) (q (w 0x27e01c811d11f2 0x5dc6028dd1085d 0x2e428d8c048173 0x27c05cc8f90bf6) (w 0x26204fc039023a 0x52c03f40998d32 0x2d4121843480ff 0xe405c811c8193))) (q (q (w 0x2fcc60383dc8173 0x36e11f851b027a 0x21c176808100f9 0x1f60a580030096) (w 0x9c040c21303c5 0x105c33781750fae 0x2d1c18080db00fa 0x57c27580b91072)) (q (w 0x52c04c80c90bf6 0xe408e88f9013e 0x9c040830080fb 0x105c5a3866f02ea) (w 0xafc41780e10482 0x52c04c807d017e 0x32447c85fb013e 0x100203ec039023a))))))) (q (q (q (q (q (q (w 0x2c34040c0c707d2 0x264407409f8bf6 0x27c1b8409991f2 0x301204fc039023a) (w 0x2640a18139011e 0x1f42fd808109d6 0xe408e815f013e 0x5d4348407d86e2)) (q (w 0xacc60b8537011f 0x3ae41dd850119ca 0x1f3c34187cd073a 0x17ec47c808100fa) (w 0x13ac1b88039023a 0x339471b403982be 0xe7475c83bb0a02 0x1f6052818f0f9a))) (q (q (w 0x5a44908d0b0601 0x2fc15881430856 0x17841b2409f814a 0x2e633d84470bbe) (w 0x12d4270840b14a9 0x3e4228850081b7 0xedc06d80b908de 0x16cc17980790b86)) (q (w 0x29414b82af0546 0x10542758409023a 0x1e640784171012 0x5a40e089210601) (w 0x1d2c19f807904d6 0x13c02c805f082e 0x27c1b784ad01be 0x294413807d023a)))) (q (q (q (w 0x13ac0c7880f122a 0x138426b80f680f3 0x2d46ef84168173 0x213a03cc0790186) (w 0x25e409ec61f0842 0x245427184f70e26 0x70616c84f08293 0x70422b8157115d)) (q (w 0xb944d28445096a 0x294275818f1362 0x28e20abc0e50156 0x29420e0c125052e) (w 0x7043f289350c3e 0x138c27b81490156 0x55a0a4c125122a 0x18c41881250186))) (q (q (w 0x1e40a581491b9e 0x1f408e809f06de 0x1e62f784eb031e 0xb940b789b119d1) (w 0x18c2c6861713ca 0x36a03ec3691062 0x27e5ca836f052e 0x5a419782a50ef2)) (q (w 0x24543f0811d02b2 0x13ac0c7807900fa 0x27942ba82f881b7 0xe41b8807901b6) (w 0x190c4b640db82be 0x379407c836505a2 0x20241528af70fa2 0x13c3e08011082a))))) (q (q (q (q (w 0x8dc4da85ef01b6 0x63c03c807d0d1a 0xdc401c815f09d6 0xcbc152809e81b7) (w 0x1c0618175068a 0x47403e891501b6 0x63c1b880790fc2 0x1e60af84eb0072)) (q (w 0x2fc15881430219 0x11cc27586a506ea 0x1ee05f807a813f 0x17ec1a28e13082d) (w 0x65c2c840db8192 0x2fa40b4850f038e 0x1112086c04f014a 0x105c4d883411056))) (q (q (w 0x253c6e7814b0186 0x2940c7809900c6 0x8d404340998192 0x1c7c0ef81fc810f) (w 0x2fa408681690b7e 0x38ca086c5fb014a 0xe403c8c051046 0x1dfc262828e8073)) (q (w 0x239c08e809f0f4e 0x2264488814b0f8a 0x253c1728099085a 0xda44ce880f00c6) (w 0x1e605284eb031e 0x22ba04cc5071145 0xf7c2d5829d1a46 0xa4275818f0c66)))) (q (q (q (w 0x23aa04fc6370a82 0x18d404f8a17053a 0x1c1a04fc4eb031e 0x27c45b88e708aa) (w 0x1e4275818f0132 0x2661b8815f0072 0x27e59e804f082d 0x1f0c09c894f102a)) (q (w 0x33743d287130552 0x243422a831f1132 0x24243a488b511ca 0x13ac0c780390132) (w 0x112c5ab409982be 0xe404c8edf1222 0x1f1409482ca8133 0x10ac20b87a7021a))) (q (q (w 0x5c40bd88f30fb2 0x17ec05281c90bf2 0x63c45b84550192 0x242445183df09d6) (w 0x1e9c0438c5e821b 0x1f1406180bf082e 0x13b409284c501b6 0x239c1bb871309ee)) (q (w 0x11541ef885f021a 0x244448488a30896 0x47468e80c9116e 0x1e4275818f0132) (w 0x1e61b8815f0072 0x11fc3d3814300f5 0x13ac0c78d1d116e 0x22641ba407b88e6)))))) (q (q (q (q (q (w 0x63c01c807900f6 0xb203cc15f09d6 0x1ee3e2802d8c4a 0xb4043c6250e79) (w 0x228c275818f116e 0x1e403e8dbb1222 0x13ac0c7803906e2 0x44c043407982be)) (q (w 0x1fe03f808480fb 0x21640082e116b1 0x21e73288151395 0x21601c808511cd) (w 0x39204cc3e90625 0x206c42f40c980b6 0x200406dc5b30c4a 0xb406488a2821b))) (q (q (w 0x19bc45b81010f8a 0xe41b8810d0102 0x26c4221402d8186 0x2772064c8011146) (w 0x40622a831f07c2 0x404064861504c5 0x2ac05a847f025a 0x57c215826b0f4e)) (q (w 0xe41b88099116e 0x20ac2328206821b 0x228c1ca89b1129e 0x272c23f812d0202) (w 0x2ac05f80b50f4e 0x22dc400815f09d6 0xb43bf83710132 0x39404280391222)))) (q (q (q (w 0x2444016877f021a 0x1a72080c0850072 0x106a0a4c47308fe 0x11ac22041578abe) (w 0x4e407a41599b9a 0x272c20a880902b2 0x228c04380510286 0x5fc0ea810102ae)) (q (w 0x22dc0a4806d021a 0xdc4488802d0132 0x57c03c80850a1a 0x200406d80390efe) (w 0x2442042c0391222 0x228c03d803900fa 0x22dc042814b010e 0xdc4488802d0132))) (q (q (w 0x20640d4402d8072 0x18d434f814b102a 0x11541f58a1280f7 0xdd420583b91862) (w 0x2fa418880fa80fb 0x1f44a6841d0236 0x185420984b50146 0x2ac01b837b19f6)) (q (w 0x105c17080e301ce 0x286c40788150b2a 0xa52042c0991132 0x18541bd40db8482) (w 0x18dc014826501ca 0x86405181e281eb 0x372430a80db007e 0x32f470c84450bc6))))) (q (q (q (q (w 0x12d46f98e370882 0xa450d8d5d00fa 0x26403d88991a3a 0xbdc17f87610272) (w 0x126420b80f50156 0x1f631a82fd0d3e 0x1114103882b0949 0x105c03e85951362)) (q (w 0x21409c82fd0932 0x18dc68e84eb0132 0x18d434f80291436 0x30c07a407b80f6) (w 0x20ac1b284c680fb 0x97c29485c7071a 0x203c37d85950c26 0xe646e6807d05fa))) (q (q (w 0x1ec00180c302ea 0x347431a86370d3e 0xdc403c802d0052 0x862016c15f09d6) (w 0x19a40738b13006e 0x2e0201bc2fb05fa 0x103a03ccd570bde 0x2cf407282fd0042)) (q (w 0x177c15789210186 0x355c40085b300f2 0xdc30686748043 0x2024010838f19b2) (w 0x138426b86dd01f2 0xabc49082a30562 0x20042d980790bbe 0xbf437d40219aae)))) (q (q (q (w 0x1a4433d86790c1e 0x16cc03c85df0042 0x355c40082af1242 0x8601c8371005a) (w 0x4b43e2807f0efd 0x277401bc4b50252 0x2ac40084eb083e 0x1b6a03cc0bf0f4e)) (q (w 0xdc27b407b92f2 0xf7c40084eb061e 0x1c4a01bc7a71212 0x1f3408e407d80f6) (w 0x33da03fc47308fa 0xeec36e8921011e 0x1f341ce87cf186a 0x2004332811d12d6))) (q (q (w 0x21644c80811aae 0x9ac38f8aff00f1 0xa7447381770b82 0x22dc1b4845507be) (w 0x5d44e589090102 0x173c47340798932 0xf94021806d0342 0x1dfc04585e70146)) (q (w 0x25bc4d883b10c2a 0x1e445180c900a2 0x17bc021c4dd0dba 0x242444c8649095a) (w 0x20445b807f010a 0xb7416d815f09d6 0x200449081751396 0xe41b8802d1aae)))))))) (q (q (q (q (q (q (w 0x2212045c0210932 0x1e66f9839500f2 0x5d44e587d10116 0x1fc04288011242) (w 0xb46ab8081116e 0xdc40af84eb0072 0x272a045c0210932 0x1e624c817500f2)) (q (w 0x1f4403c84e10085 0x17bc0e981751396 0x226432484ad1002 0x22dc03f80851212) (w 0xe40168d570102 0x12640af837109d6 0x6c0d740438042 0x1b4192818b0442))) (q (q (w 0x92c4bf86eb11e6 0x9fc473831b03a2 0x24c462984250536 0x1c4c0ff86cb12f2) (w 0x2ac27e81e30e3a 0x1dfc2a080db02c2 0x1834308821101ca 0x25bc4d883b1138a)) (q (w 0x228c064808700a2 0x17bc42f880111fa 0x12d427580850f4e 0x1fc44c84990172) (w 0x57c0108081116e 0x355c01c86dd0742 0x6e1b88003005a 0x258a03cc14b1b05)))) (q (q (q (w 0x99402283170c2a 0x1c4c03d80e50fca 0xf7c14e803711ce 0x242400d836908aa) (w 0x10c04584eb010a 0x1e9c27087c50252 0x20445b807f1132 0xb46ab815f0042)) (q (w 0x33f200dc03906e2 0x156462983b70e26 0x239c2e1816100da 0x1f5c1a28027005e) (w 0x6c1c780c302f6 0x138436e87c50252 0x12b43d38801096a 0x21448488990c92))) (q (q (w 0x355c04088b700fe 0xdc42758039005a 0x10c010849902be 0x1cbc4c0877e8037) (w 0x15642d58c530296 0x239c0b080e900da 0x5ec3eb866f068a 0x1f407240278186)) (q (w 0x33ec4d88455006e 0x6c4e58445072a 0x9c44c88010932 0x1fc27580851212) (w 0x57c0108081116e 0xdc401c802d1aae 0x355c24c89ca8037 0x9c33780e4804f))))) (q (q (q (q (w 0x30c05a89ca804f 0x1db2013cd57004e 0xe1c28983b11cfe 0x26c4659860d0dba) (w 0x200445180c9072a 0x1f44001800b0d1a 0x12d403e84ee805f 0x295c2894037888a)) (q (w 0x239c0bb892104e6 0xdc1b088f30712 0x984017845507c2 0x1a34275808502c2) (w 0x3dc197877f024a 0x9c00588990fa2 0x8404088b700fe 0x374055813902be))) (q (q (w 0x355c400801b077a 0x10e01c8371005a 0xc6c18f85af11cd 0x1a14036804914be) (w 0xd741b08041110a 0x11541f080370686 0xde055880106d2 0xdc0648615005d)) (q (w 0x21406e80430e3e 0xcbc3bf812509d6 0x22643e880f70006 0x22dc03f80270016) (w 0x4e40af80210102 0x355c400801b077a 0x6e01c8371005a 0x39401d82170885)))) (q (q (q (w 0xb401080270036 0x1a200dc3710072 0x17bc5b640218da6 0x78c5c98302804f) (w 0x187c427402d9242 0x1ecc2c28768805f 0x189c00d403790a6 0xee027806c8073)) (q (w 0x1c1400d861d004d 0x355c59a40278036 0xe401380290036 0x9e02486f28037) (w 0xe63cf86210f55 0x355c01486271669 0xa46ab8bd28087 0x1f746e2404f8c4a))) (q (q (w 0x229c27d886280f7 0xa7c057828080fb 0x5659e801480ff 0x1f401484fb13cd) (w 0x1d242f5804f1aae 0x1f631680430232 0x5668787870029 0x464014807d109a)) (q (w 0x13c3a4862d0086 0x20626285f280fb 0x1edc2718d57114e 0x17ac00d88970f2a) (w 0x18843bb40858e92 0x1e7a043c5f307ca 0x21c557408b8c42 0x26741e884b50116)))))) (q (q (q (q (w 0x2143a480290036 0x53c0a181390296 0x10c08c807d024a 0x1a545f040878c5a) (w 0x5840b2873300da 0xa7c329807f0ea2 0x1eac2d5854308fa 0x23dc475878311ba)) (q (w 0xa400d8d57010e 0x52c0428d5d0e92 0x4940a781430272 0x1a244ba407f80fa) (w 0x1884140886302ca 0x215c42a852515b6 0x52c0428d5d00fe 0x4940a781430272))) (q (q (w 0x6c3a4804f00fa 0x13e31686490052 0x355c3d583a30f05 0x56014801480fb) (w 0x50c00a8d5717f5 0xa400d83df00fa 0xda431680430232 0x23aa03ec04f08aa)) (q (w 0x36ec551806d02ae 0x355c23e804f121a 0x355c3c1407d80fa 0x1e420b407d80fa) (w 0x52c0148787167a 0x1f4027836900ff 0x361431680430232 0x26c1e2808c80fb)))) (q (q (q (w 0x52c0e982310c7e 0x1a2446e408580a6 0x1f431a80878d42 0x12741fb8e2480fb) (w 0x69c2ca86368117 0x361402783690052 0x189403e408d8a1a 0x253c3c3809e811f)) (q (w 0x1e1a04cc0290272 0x344c6a9409f8052 0x377c20b8dad0072 0xa400d814f0c42) (w 0x27c6c2807d0cca 0x18b4021811906d2 0x155c046806d063e 0x291c00a4039809e))) (q (w 0xe4468885306fe 0x464014801b053a 0x13c1b4862d0086 0x138c3434039811e) (w 0x23e1b4847d098a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,25691666153878105062809606),(2,69823915677937124003561619),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,9187446932590686371953),(12,67963434172371949241304661630266810386),(13,52),(14,15089819494550180372486),(15,1013410529593393224),(16,1531277205459083332),(18,66800826099900788803485832),(19,2576145825245727450618361171746833),(20,2040039),(22,77380661420817132471812258),(23,116560447348820),(25,34439475933265725722422002384165080676787466928176),(26,812120101089475197824059637767),(27,7139962832634942451765981850828854),(28,1121465034276118613),(29,9195020328),(33,2039895),(39,136897586962504),(43,923348437818286213),(51,15369674953),(52,8322211925),(53,14315015698960621871108),(54,1376296),(60,1187975),(61,4612068857384821760029),(62,136897654399061),(63,1121528263040630929),(64,314474552489378214395135647773),(65,16980386007),(66,6383285097968618750085),(67,141303955308640),(69,1153054010859167901),(70,1121465033470681129),(71,4868134869995722004966309324464159),(72,118211393167519),(76,9187559530828848767135),(80,626464763342024317485643481222),(82,1966243),(83,1148555360107741359),(84,67),(93,139649050722388),(99,14295408692),(100,74961333861894898894962760),(102,140203907219615),(103,7822122130718134927413),(112,87970863521927),(117,2150128559605231334346751075393563),(118,136903425581140),(120,5030431294093684923812992464461905),(121,17114489015),(126,2453378729302954468844127950761006718730174599),(131,1153061709319864540),(132,117660025880662),(135,9298113876332685008950),(140,14362280022),(142,16912449588),(143,631424380963487401181684383864),(145,77078171598917448884289656),(147,33618195383758859511485751713352106152208703496209),(151,262460819450183661710485979152),(153,13872496527367905673257),(154,8855477605105967636676),(155,87421107708037),(157,8302003220352303644831),(158,102766516906452391509557268),(159,139651399491656),(168,1080987620258488521),(169,76775645027646455489609894),(170,1148557009375518910),(171,30528956027997586175893521),(173,824225259779063860),(174,139103590490275),(188,74957828417530803249389599),(190,31435797858558812415664148),(192,123709488275657),(193,9445818456958840709280),(194,77380550627775895078961308),(207,819750800968704134),(209,1035923583082487942),(210,1035927981531652230),(213,1711436585461522509),(217,29964084399560091706594281572719591840813959946248),(219,72846304058987637320040653),(220,100616992293026),(222,13577312602189103489072),(223,1032518162986551943276192505876),(225,8043739796118229385349),(226,139652070695033),(231,1044931881580167208),(235,14295392392),(236,9445746396066402181280),(240,1745053),(241,102266259734690),(243,15385147558008480768045),(244,2535563669436711720926666868187157),(253,5192923328738667914020240177209492),(258,1035927981732978822),(259,9371954913972309246110),(260,515045321926098099812703469702),(261,8560329705974398378119),(271,111225787599515054718165033),(275,1080989819751538889),(292,5030631864864080937448332884230327),(296,1032473428561955796014758043701),(300,15101288663),(302,14698602655),(307,140202094755926),(308,9408965491310919418015),(312,7181353014),(313,1148550408882847919),(320,309519165776233357734404456468),(322,30225949719762040749342724),(323,103366625961301252696891399),(325,1013427578130604118),(328,1711436584387518493),(329,140202833797325),(336,117112082866309),(341,1148521271354851488),(342,76473782525628771802038429),(345,9445881515601102069975),(350,37782510954695860020707388),(352,9408879927314166833284),(353,9298010295745312423989),(354,923326994590113926),(359,125358687854692),(367,8892371078408301707423),(369,140202833854684),(372,140204712583341),(373,311994441502579288907440308268),(375,15436791929),(376,8523346135385782681735),(390,9408884439714182652111),(391,871547570758171732195859406921),(394,983027153281856454813194559494),(396,6937198167393267421107041015103510),(398,262470492295739760873408970758),(400,1031448572636569773),(403,574473094933189306742308135044),(405,8892344071105665376389),(406,77078356016770753403199529),(409,1031448024021835924),(410,74961702855361106359713912),(411,76171477175631088907124789),(413,257520847869503565512575205384),(414,628942456993836971214880620676),(422,54504960150234700260387877024921362500),(424,104465886683271),(425,9298167940976811319452),(428,8560329705973458960519),(431,1139547059529613432),(433,36573843421024009725747256),(435,1967626492089843283049596481437716),(437,6003850756274581760990178428919846),(439,954848891298914397),(442,1135023664799686749),(443,15385039471619571621961),(444,1085491219550281888),(445,1049465171444646025),(446,1116972980930379863),(448,9335133495515099644110),(452,255046177048816334215395442708),(453,15053020595190753755202),(457,140204712902815),(458,9150584977883774517320),(461,7822239228153448603702),(462,140204712763444),(463,1153061708313092311),(468,126457259958344),(471,116556286443604),(474,1148550411634647175),(477,1008927826794635420),(479,136354475016247),(484,9445881522746920943823),(485,126457260597391),(487,69823399128548118870745222),(499,77380550627781392973029577),(505,9445818459157327061168),(506,860288146155643045),(515,126458870571104),(517,711654512695975969),(523,131951194325124),(529,1153061708312797350),(531,513185690801850424525255749709701545533457),(532,1040449725718061169),(534,16107044936),(540,584376917737195185381775278217),(542,8560329705973928763527),(550,15235268791),(552,1148536116372308127),(553,1008916275814670423),(558,123709353992325),(559,126456051998774),(560,9445881507353758081184),(561,77380661434356521676497109),(563,8043748802220925706402),(566,1153061707440677054),(570,9335178527112722612397),(571,8560302679977648242821),(572,1711436583985127484),(573,140204712845471),(581,139104395952301),(582,1080987620459790493),(583,9445872508401713111253),(584,1080985420899664029),(589,140202833797327),(591,37782510954694208404037649),(593,1148541613930635424),(596,140202833830071),(600,4523217529790484729256963714842653),(601,299612925157454736733382311968),(605,106389641527147773028917327),(609,106389051208817216626221087),(611,122060220711091),(618,1153061707440382111),(620,77077359874610465344946338),(621,633902378470284645024900022392),(625,1080973871396167761),(628,15385071003414905135145),(636,1139542661952815261),(637,1080982121559285920),(639,1085494519158989007),(640,131956026753228),(642,77078171648469690242531448),(645,15436906723),(648,37782916828106975731023932),(650,14362001463),(651,107599010140684363212816420),(652,9445818437715709321378),(654,37783101282012172315336733),(656,139104395829405),(657,76473450461726246140805320),(663,1153054006630932637),(664,9445881522747994726607),(665,9445557213542279782545),(666,631424986422665533904655990951),(667,140200551743609),(669,1711436583582212125),(670,9408924972109151125670),(677,9445588750284677709981),(678,15385147538217069944852),(680,9371981927318366920809),(682,8486430125394151063735),(699,963850594338021462),(700,7637744768020833730696),(704,14295834757),(708,8855513642149189443762),(709,513188183530213699380055531128780455804976),(715,1139542661952872654),(717,279805582297411222430007156758),(718,70126220901799928511668391),(721,1139543212245614780),(722,131404391702703),(723,14647097636781151133702),(738,17047404665),(746,140204712779959),(748,1148557009375387855),(749,1148557009375174818),(754,1080995317645164718),(756,1531332181376016404),(761,37782510954689810357551133),(762,140203907473567),(763,1117015866312695895),(767,9445881522749269713084),(768,5192923329041194570895913798467746),(769,140202162569375),(772,9335137994714801209506),(792,15570641059),(796,562998337637621789),(799,95117487751301),(805,37782916774039038573445140),(806,106389051208812818512216095),(808,126456052047974),(810,9482765988852080984242),(811,140202833797328),(812,1080995317645107374),(817,125908847075461),(819,2150098843603716459575852614696964),(825,391859901724794909),(830,126456051998822),(831,9408979020803647176866),(835,30528956037008634526957641),(840,1040453574143000708),(841,1148557009375518882),(843,1153061707239350462),(851,549707644132965457774102315142),(853,14352044320389790793794),(854,1787965337157812228),(855,4612100382582213353492),(859,1715930838636208164),(860,3547445),(861,1085494518957596873),(864,3547421),(865,117661166936136),(867,3481897),(869,3547433),(870,8523251549349388484753),(871,1783483730447679532),(874,15099961385),(875,31133566403655155121987604),(876,11400556267444791484452),(878,9408956492909435781240),(882,1148518521837469748),(883,1148550411634614491),(884,122060220645559),(887,2810185),(890,3481929),(891,3514697),(894,14610298737421724516418),(895,262470492037476332793191841836),(897,9335169516062693638264),(898,17047683159),(901,3514709),(902,279805582297442755326731616278),(903,900800198816596040),(904,118209782030471),(908,3514721),(912,72544072541014339292790897),(916,111225344864155832655675433),(918,2040033),(920,1135011021691519029),(921,3481969),(922,8449599697538059485390),(923,309514329519480530407497400349),(927,1116982327584538756),(935,16913186940),(940,12987512183940916576288),(941,968362990125498500),(946,64986477986650878703484980),(949,121510733471957),(951,117111747322013),(957,12282380460),(962,631419243840446821342454792354),(964,77078356133923176916361426),(965,1148557009375043636),(966,9445876949321391718428),(969,1143994578694602878),(976,126035128889807458126962729),(982,1040457422434017446),(984,1139543212245262498),(986,1080974421286527108),(998,140204712886324),(1000,17114554583),(1001,17114259634),(1005,963850593599782998),(1012,9408979025751919280290),(1015,138553901179004),(1017,38093241262727706014243065101012853215571116204073),(1018,9408924972109419585698),(1019,139652339015766),(1020,9445881487009906950265),(1023,1035953266741813289),(1025,138555176239228),(1027,37782510954696409776521276),(1029,1148541614937563349),(1032,819735405523927094),(1040,1148550411634647238),(1046,29319919509904114892136477),(1049,631425590627289397890406121620),(1051,139654083846256),(1053,1148550411634589886),(1054,1148555360108077278),(1055,14610330271413866733609),(1056,131955757621360),(1057,131956831363184),(1059,36573585135077929961906205),(1060,5071162016309453935514758474547253),(1061,9408924963310440538269),(1069,119688268305299409180672066),(1074,8191250689517231005831),(1077,1035946126091026566),(1081,1153061704151875741),(1084,77380587633858430155210914),(1085,1085494518890438791),(1086,1080968376455577732),(1087,963880279541031001),(1088,15385039454025237831721),(1089,927845989125062799),(1090,1117012568181407864),(1093,140202431144134),(1094,1950091627758788644),(1095,106389051217824415410806801),(1096,37783101282014371540017193),(1102,1148557009375502524),(1103,140204712902839),(1104,8892371093253386739845),(1112,1153054008040243357),(1113,9408979013656820613174),(1121,5192928280801130306443337251930246),(1122,17114816695),(1130,1148557008570015906),(1136,9445746392767196111008),(1143,1148550411634647206),(1149,8855405546411948171432),(1152,17114259603),(1154,1116972980930379831),(1162,954873080286290009),(1163,1008923978503233625),(1164,1148522920622260386),(1167,37783101282034714451451940),(1168,140200551743650),(1170,140202833838288),(1171,122060220588191),(1172,76775645059170552631640265),(1174,9371648620261259255829),(1176,3416445),(1177,14056855885013754445856),(1178,194072191795292),(1181,1153060606586691772),(1183,9408924972660920287408),(1186,1661896989560578108),(1189,950370033166598281),(1191,1302664),(1193,1085481869137510536),(1196,140198404112526),(1197,120960574365829),(1202,140202162667679),(1203,140202162692255),(1205,141295700902008),(1206,9445881521099398504638),(1207,1646737),(1209,1148557009375371469),(1211,1153061707239055519),(1212,3416405),(1213,29319919527920164816945172),(1220,127008023134409),(1223,77078356169914583492591688),(1232,9445872508951536042172),(1233,1144046262788145343),(1235,77078245336349749439611014),(1238,732891939054749636707565772838),(1240,7933005284632488460420),(1242,140754602557599),(1247,139654620708951),(1248,250091696476507745731731595284),(1250,1044947826982305928),(1253,1116972980930379896),(1254,16644882519),(1262,240188176162224716727684694036),(1268,3449209),(1270,14161469606),(1271,7010483411371183726734),(1277,1335350),(1279,140754468339869),(1290,11363649245956555579433),(1293,1884323),(1294,87971467427973),(1296,4612122898381125484573),(1301,1153061709319880926),(1302,103915527094429),(1305,37782916796577930048897104),(1306,229256563753020),(1308,37782510945687010961489952),(1315,10805313564),(1316,136350247354464),(1317,14161526967),(1321,9408924972660920082594),(1322,37782510954696409776357408),(1323,1148555905367113890),(1324,9445818436614452674719),(1325,106389641527148872540086289),(1326,12544240884268300673097),(1330,208919893876828),(1332,8412616117598292582454),(1333,1153061709319733421),(1335,127005875339426),(1336,16845881527),(1339,140204712583328),(1340,812122821762973238486863757380),(1342,4612172457770585071636),(1345,2292184663456931943283924251574304),(1346,812122821652252239999162458182),(1348,139653412798585),(1358,8560320698775009263749),(1360,732891031327367257607480066056),(1366,849261022683239689058718654472),(1369,139102651064477),(1370,37782326446705681700921373),(1371,562996686424023069),(1375,1531305793096974421),(1376,4612100382582011887636),(1377,1286292),(1379,1711436585461653596),(1380,14899929301),(1381,139100905914530),(1382,139650191573113),(1383,37782510954694208873799697),(1385,118211795779732),(1386,1697887849401319444),(1388,4612100397977322422332),(1389,6715317451105015078933),(1390,9445818464106941358256),(1391,113260906135695),(1393,77380587633869427754893516),(1401,3121509),(1402,1040455223679312073),(1403,14430027923),(1405,1148555359034204343),(1408,4612082381927867457556),(1409,132503634845858),(1414,139652204798036),(1422,1148518522240204962),(1423,9445818433865673605277),(1428,9445818456958974943392),(1429,9445746396066401747101),(1430,110511657296005),(1438,1310853),(1443,102266460979345),(1445,140204713033911),(1446,140200014921894),(1449,5131994375935777747448446611333268),(1451,136351656697976),(1452,139654621216888),(1454,1148550412103983266),(1455,68916815457832183499653268),(1456,1035937873579024425),(1458,139654620708919),(1460,136353804181624),(1461,136354877923448),(1462,136351656640599),(1463,136353804632184),(1465,139654621610104),(1467,117661972242516),(1470,309519165997544756919495245870),(1471,136351656640615),(1472,136354878374008),(1477,136353804124215),(1482,1148550411030200482),(1485,136354877866071),(1486,136354878636152),(1487,140202833797318),(1495,139654621479032),(1498,1148555358832672879),(1502,1148550411634221218),(1504,1139543209158131872),(1509,6494006103054195196039),(1511,1499299),(1521,1116992766971650089),(1523,1148557008569884834),(1525,1080973869852729385),(1530,9408956494009484279928),(1531,9371972920119111884869),(1532,9371972920119112179817),(1534,5192923331761425261497770068058322),(1538,17047142521),(1541,77078245444448234050519202),(1543,1878060425221546020),(1544,812122821762973238486863740936),(1550,30528513220555479965835284),(1551,138550679928953),(1552,1116994974048518160),(1553,12282380447),(1556,1117018059497611305),(1557,105011816611870),(1558,1878051628054650900),(1560,29319919527920164816551956),(1563,126035128835760413435666505),(1566,1148536116574019785),(1567,633902378470284644474674446456),(1569,9150589481488032718968),(1571,140204712902846),(1573,37782510954694208873816093),(1574,14362787961),(1576,110511657222279),(1577,15385147569556574478372),(1582,1148557009375166637),(1583,9150233644883486449693),(1586,1148557009375445182),(1587,9408965504507206557855),(1589,9298163434072474353694),(1593,16644751542),(1594,141295700902000),(1596,981897982156128310),(1597,9408924972111030313161),(1598,990910129817288852),(1599,8228216230858358964254),(1603,139653010104416),(1605,12282282131),(1607,76170591758968490734878868),(1608,123159664599136),(1616,118211594494087),(1617,14430150854),(1618,118211795820679),(1619,89466672332408328242364424),(1620,9335169515514481582200),(1624,8892371093253386739848),(1625,9150670547930928717944),(1632,8228216247351033626654),(1633,8228216240753963761694),(1636,111225787599528250737033264),(1644,127008023134343),(1645,1148557008704086178),(1646,15385147560759407583300),(1651,127008492937417),(1654,1044949476249747589),(1655,70126110207823587592184006),(1657,9335178522162772680869),(1658,77380661420845722727334094),(1659,77380661434356521609445582),(1661,122060220211335),(1663,66498484090639526938181777),(1666,15053002578593220976646),(1668,141299526451336),(1671,118209782218887),(1672,9408924972110828871878),(1674,106389641527148872808988745),(1678,2072825),(1686,309514329740854972839673200669),(1687,1950149352387682324),(1689,127008023060627),(1690,1085497268072390820),(1693,87971467501701),(1697,9445872513900143747292),(1699,9150287688079015387221),(1700,140204713033918),(1706,1008892638194090080),(1707,2089209),(1714,1044961020786016365),(1717,37782510954694208404062237),(1718,299615645240557876847810379808),(1723,38388006895680449608409117),(1724,1008923424519667808),(1727,2292184663456931934276724996833312),(1730,2040049),(1731,1121524411662123108),(1734,1116979029250982008),(1735,9371954918371362455710),(1736,1589839395522650204),(1737,140204712829085),(1743,1071983720276877513),(1744,99136086568917154631327761),(1745,102762421346446116274118676),(1747,9445818456959444656288),(1749,120960574963845),(1755,123709353427077),(1762,11363577188362517651485),(1766,1302676),(1768,105015642783906),(1773,111225344864159682557190192),(1774,1613957),(1778,14430126287),(1779,117112082899092),(1780,1148544913002610895),(1784,1008926177124515936),(1791,13490184327),(1792,1387190602873372725),(1795,1927607167948095544),(1797,12544348973408136634388),(1798,1139528917520589001),(1800,1153060607593439420),(1804,16846143703),(1814,14899929235),(1815,140752589668560),(1817,17047535737),(1824,77380661380308926490812592),(1827,8707908163811694452869),(1831,140204712886429),(1834,1085495618804056136),(1841,140750240481425),(1842,13490192519),(1845,118211594215559),(1848,9371648620262064889941),(1856,17114259622),(1858,812122821504678280811744927761),(1861,1153061709319626942),(1872,12282282143),(1873,14295498899),(1879,1040455223410442399),(1881,1153018273308360861),(1886,1080995317645164711),(1889,1139540462795194525),(1894,855787295105851537),(1898,70126184003803232857030790),(1903,16711983273),(1905,86321596080264),(1906,1004404982089474194),(1914,1148557008704340130),(1919,9335169515514951745656),(1921,1031444175731146949),(1925,1139543209158131871),(1926,131953610137712),(1928,1144019320927789214),(1929,92362802389045),(1935,5192923328738667914020240177209365),(1938,4807210881949974788137229211664401),(1939,8523242539399945379985),(1941,9371657643955940237345),(1946,8855337975369738035254),(1949,136354877866039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc047872d11ad 0x1b404c80390f86 0x18b40218119011a 0x361403e804f06d2) (w 0x23c4310807c8073 0x25ea046cd850052 0x18843df8dcd0156 0x11f422a807d0052)) (q (w 0x23e027808d07be 0x253c59e8cfb00c9 0x884013409f8272 0xd0c04f87bf0ebe) (w 0x1b41b48029088a 0x3b7c04c87bc804f 0x26403f80268133 0x10c08c808f096a))) (q (q (w 0xe46c283690c5a 0x13c22a807d011a 0x215c0a18014804f 0x35dc31286210f3e) (w 0xa400d8455004e 0xda431680430232 0x9e046807d009e 0x1884014872d11a1)) (q (w 0x1fba013c07d004e 0x9c68e80398052 0x9e0138d1d1006 0x13e014837b129d) (w 0x342203ec40d06f5 0x1fe206886b1cd6 0xe66ab80391225 0xe2046cbfd0cb5)))) (q (q (q (w 0x3b41d740399a3a 0x1fa047c62d004e 0x18d401488fb06f6 0x1fe0478637081a) (w 0x49422780150231 0x18b424185f31466 0x226c1ef80390036 0xa4310872d11a2)) (q (w 0x540f0879e802b 0xe40148d870b56 0x5604786370c42 0x5403f86230231) (w 0x46200ac5eb0c5a 0x1fe25a84bd1592 0xa4204cc1e1011d 0x59404c879f0d6e))) (q (q (w 0x163c46f806d0b56 0x234403f801500ce 0xa431b872d0a82 0xe4047801b0c5a) (w 0xa431086510c42 0x10340278636802b 0x546c288f0809f 0x343c43540158052)) (q (w 0x5631080148133 0x194a027c04f011d 0x153204fc29f0906 0x13cc0e387131e26) (w 0xbfc05584e30906 0x26c43d58f2b096a 0x39c03c80e51cd6 0x1e4c65181e11592))))) (q (q (q (q (w 0x2ec01c8a1b0036 0x1a7c027840d004e 0x1f40eb8635010e 0xa46ab80150c6e) (w 0x23c31680430232 0x50c3b584ae804f 0x3146d580e91bce 0x103439680390c92)) (q (w 0x10c08c863700fa 0xe6014808f0c5a 0x9c7358d0910c5 0x1f40eb80390f26) (w 0x46431a840d0c6e 0x23c6ab80150086 0x217a00ac0290c5a 0x547358e8108be))) (q (q (w 0x243a013ca1b0eb6 0x9e42f982d310f2 0x1dfc46c83e11a12 0x7143d380c910be) (w 0x12d42738d8f08d2 0x6c2208e6b1bca 0x78403c8027002a 0x1d6c0738125029e)) (q (w 0x9e4a781d71436 0xe64088bcf0eb5 0x75c01c8cd9004d 0x5430f8f3a804f) (w 0x1b2021ccd9004e 0xa41df404f8396 0xc34305883c80f3 0x1e4429407d89ba)))) (q (q (q (w 0x1e2043c2d700f3 0x174c346867514e2 0x2842334079810e 0x21e1ab840d1c1a) (w 0x23e3468921060d 0x1402050c63b0bfd 0x31e2051c4d709ba 0x18c205ac4a70926)) (q (w 0x241205cca1b0aea 0xe63ed8039002a 0xe601c801506f9 0x1cfa05cc0b900d9) (w 0x163403640bb802a 0x30e3158514817f 0x2ea064c3fd02a1 0x57430440118022))) (q (q (w 0x36e09c84508177 0x70a076c1411a75 0xe340db40cb8196 0x3de26e8ce681eb) (w 0x29a07cc2db04e5 0x116c6b640a785b6 0x4060a3853281f7 0xb7a086c63b0fd1)) (q (w 0x2f3c0dc41198272 0x51e227833a8237 0xbaa0a4c0a50d21 0xc04241518b3e) (w 0x5660148248810b 0x5f20aec55b06c5 0x1154187415f84fa 0x5be490869682d3)))))) (q (q (q (q (q (w 0x5c613689fb1639 0x1b20bac22b00d9 0x8bc0364177845a 0x5ae0b5806c82f7) (w 0x1b20bec22300d9 0x8dc036417f846a 0x63e2b7806c8317 0x1b20d0c58700d9)) (q (w 0x15ec03641a98aea 0x6de11c806c835f 0x1b20dcc22500d9 0x17c03641bb8376) (w 0x18e031806c80bf 0x1b202cc05900d9 0x134036405580aa 0x6360c6806c809b))) (q (q (w 0x1b20c8c19100d9 0x6540364197832e 0x5b60b6806c832b 0x1b20b9c17300d9) (w 0x64c036405d80ba 0x7060e3806c8327 0x67a036c1cd00d9 0x69c0d1419f834e)) (q (w 0x70e0d3823c8347 0x1920e2c1a70b25 0x2c07e4065834e 0x3f62f581268017) (w 0xe12093c2830035 0x3740e741a780c6 0x71e16b851881bb 0xb0a0e4c68d0845)))) (q (q (q (w 0x8340cf41cb8512 0x7460ca8278839b 0x9e4180818d1459 0x77613682d513f6) (w 0x77e02c8c8b0071 0x1bc0bb80550135 0x7b60c980388137 0x3a043e9860f0a69)) (q (w 0x6e40f141ff9496 0xd40d8417b82f6 0xd637886c5008e 0xcd20dcc3d90c99) (w 0x6545a64211899a 0x85e02c8db68427 0x86607383510071 0x3a8c073803b0071))) (q (q (w 0x85413c4217842e 0x65428481530a72 0x343c059803882a7 0x8560a180e3167a) (w 0x10a111c16b0381 0x64c13c42258076 0x328c6f285548457 0x2dc01c422d881a)) (q (w 0x10f46768038845f 0x15b428489290786 0x4d211ac3551b3e 0x1cea11bc3c11bba) (w 0xb9c0d142398f42 0x34cc1238c8b04ea 0x16c03180510072 0x50c732423d81ca))))) (q (q (q (q (w 0x234211fcac31aaa 0x379a120c61b00f2 0x114c45e80c1081a 0x90e44b84591156) (w 0x101c6f487d11be1 0x22f4455840d0486 0x8fc44b845308b2 0x90e00a88d8847f)) (q (w 0x1a0c231423f847e 0x35e403c88330493 0x324403cc40d19b2 0x2362125c02911b2) (w 0x97e46880150c36 0x262211fc23f0496 0x187c42980f381e6 0x116444b802911b2))) (q (q (w 0x22ac01488d9122e 0xa61218407047e 0x3a020dbc1b7039d 0x5cc54e423f8326) (w 0x2b4a121c18f0a12 0x1c44021424b8672 0x892021c40d0006 0x27b2112c003081a)) (q (w 0x5ea130c989032a 0x5ee13b806d048a 0x81a11acd330469 0x98e66c836105e2) (w 0x68a0efc19503bd 0x91c6458275041a 0x73c102804e841b 0x9dc1fa806c840b)))) (q (q (q (w 0x6340f1426584f2 0x2c7448c824504f2 0x52c03280e484d7 0x212139c0391d46) (w 0x164111406f80de 0x91c26c803902ea 0x8fc0ca86130c2a 0x6bc4d340858426)) (q (w 0x183c30987850a72 0x6540e981db0bbe 0xb5c0428213047e 0x76e132804e810b) (w 0x37c202ac055036d 0x14c444f80a109ae 0x6de64887eb19b6 0x2272109c18b13fd))) (q (q (w 0x3400842238bb6 0x11fc4e04007800e 0x3622b8283015e 0x22ca008c5db038d) (w 0x8fc60f427f8c3e 0x23a4006811c8513 0xa5630d88f4851f 0x1ea4144828f076a)) (q (w 0xa3e30e82668513 0x174c16b88c50ce9 0xa7616e883a8537 0xa5614a829b183d) (w 0x29c33a85d30345 0xb5c13c87d30c1e 0x3e639880f8814f 0x18044d080bb0a45))))))) (q (q (q (q (q (q (w 0x2ee3d885690b62 0x106400688eb1512 0x135c44f8f0c8537 0x28466d88428547) (w 0x41a151c2a30a02 0x4342cb84d70702 0x165c04642a591aa 0xa94206863b0baa)) (q (w 0xeb415388488553 0x1f3457181070cbe 0x4c01c41078c76 0x1402004c009001e) (w 0x1ba007c2b30526 0x1014236816f05ba 0x195c14981490a02 0x4e26780a50936))) (q (q (w 0x1402007c49b001d 0x2404251821908ba 0x1be25482d7029e 0x220b7c14f0615) (w 0xa4e149849b0fa2 0x22153c6410011 0x62c49f8add07da 0xabe2e986e70352)) (q (w 0x3712158c5bb0c09 0x60c00442bb853e 0xfb42448008857f 0x53c71781830a06) (w 0x85e0a782168307 0x76659481d9057d 0x2ca4595808b0011 0x1224064408b829e)))) (q (q (q (w 0x2215fce2f0a06 0x238415f84d30996 0xd543078588857f 0xb5c5cf8afb0cf2) (w 0x16401c42cb899e 0x2b7c04940598076 0x73c03681f30af2 0xa2049c05f02ee)) (q (w 0x5ac0f64177922a 0x1340e041ed84ca 0x13844bb404d8326 0x7ce70c86768327) (w 0x3372132ca350e5d 0xf5426142d38636 0xb7e0ba87f885b3 0x1a0c43982b90286))) (q (q (w 0xb5c2d285e485c3 0x215c2ea82e59696 0x187c30d88f505d7 0xe402c8a1c85db) (w 0xbc60a1823f1202 0x18e430d88570f3e 0x5f401942f38036 0xce180821b02ea)) (q (w 0x5dc176861f05e5 0x236c008885285db 0x4442b42f38d1a 0x2e4346861b11ea) (w 0x73a17ac61f05da 0x230a17bc26b03da 0x8fc0948d2d096a 0x215c3df879f05ae))))) (q (q (q (q (w 0x2e443989b50036 0x187c30d868d0316 0x90417a82ed02ee 0x1a3c00740b985da) (w 0x2e614980b8801f 0x5f46ed8a571769 0x5de180821b02ea 0x2e4176c61b115d)) (q (w 0x115c01440b985de 0x1bf42d6865285eb 0x382a17cc85b08f2 0x10410242fb92f2) (w 0x186c33e4041809e 0xacc0508008809f 0xace052868311aa 0x9ac0f6817501b9))) (q (q (w 0x18c48084fb047a 0x5fc76640dd814a 0x97c1ba8c3083db 0x12d405585e51696) (w 0x8f46f2818d024a 0x292c13c84fb0dd2 0xbd416b80b905e2 0xd3c165425f809e)) (q (w 0x2e412f868f173e 0x3b5212fc2ef009e 0x1874145426b8662 0x97e12f82ec8517) (w 0x8fc06e826b0071 0x3760d080631202 0x8fe6608a5b0ee1 0x9ae374896f096a)))) (q (q (q (w 0x5b42da8439039d 0x2426b8413172a 0x2fc0c58e4107e6 0x240417b42cb8d1a) (w 0x62c05f82f180c6 0x13c12f80b9000e 0x6540ef81da809f 0x2e60c785090416)) (q (w 0x222c07b89c50a01 0x76e1aa81af00c6 0x214c534810f15b1 0x4a44ee41df8c92) (w 0x2b6c3c7839b0f66 0x21841ef82e108f6 0x1c42e884d14d2 0x86c0948d7e84bf))) (q (q (w 0x1e3c1cd87b30b92 0x2f9c66d8d490606 0xf7c34182e108f6 0x213479a886104be) (w 0xbd4027800710ba 0x97e16b81d08437 0x6da10dc04f0436 0x86c42988db0d06)) (q (w 0x93448f41b7809e 0x11f442a81df02ba 0x4f20aec84d10ba 0x1cbc1328979049e) (w 0x1c334866b02ee 0x5dc16f887282ef 0x13c00385df145a 0x6ec07341778286)))))) (q (q (q (q (q (w 0xb4c6b241bb8602 0x24c01b8713126a 0xbd429b82dd02da 0x13c0c7814308fa) (w 0x64451681ba8127 0x18ba0b6c1430a72 0x177c0bb8a2d0066 0x14240c7809302da)) (q (w 0x18e43c7814302ba 0x21744268f3507be 0x11f417a804f000e 0xce027825f036e) (w 0x13c019825f10a5 0x242c29882a28067 0xca049c66518ea 0x13e425540338c3e))) (q (q (w 0x43477a80a109ae 0x1a0c298800719b6 0x13c0ed803282bb 0x18b40428c728067) (w 0xce019804f000e 0x1a341cf807d0011 0x17ac147407d8ba6 0x174c3468add00fa)) (q (w 0x13c019818b0352 0xabc0ed80128067 0xcc145816d8d1e 0x2b7403e4033809e) (w 0x1a342e981a900fb 0xcc00d41778316 0x13c12f802e8067 0x1c52940338066)))) (q (q (q (w 0xb9c2d28c0a809f 0x1964263419183a6 0x6460c882750cf6 0x33ba0dbc61b05d5) (w 0x7141c6834f0786 0x1c0868cf71456 0x187c0db41bb8d06 0x31ac0b48cc2836f)) (q (w 0xa5c15541c5896a 0x38c1228e01168e 0x74e0a180070fa6 0x1dcc11083e50b15) (w 0x1ae43e981d30c1e 0xa0c2b1862f0e8a 0x5a20e9c2d70066 0x183c44d8191096a))) (q (q (w 0xb5c0a187d309f6 0x230447a8ab70f3e 0x6dc003861b10ae 0x18bc3a187190c3a) (w 0x187c01982830ac6 0x3c0dbc4071086 0x83e10781a283bf 0x6de0db81df0515)) (q (w 0xa2c0db800f05e9 0x1fca007c1b705ea 0x343c78143016a 0x57434188550a62) (w 0x1cec007800719b6 0xa0c17a85630c5e 0xda0dbc8530066 0x524301800900ae))))) (q (q (q (q (w 0xde1aa888b01ee 0x1bfc023821d0369 0xb6425c86fd062a 0x80c0a840a98152) (w 0x54639481bd035a 0x54410e8221025d 0x193c14c82530152 0x5a409e821f0966)) (q (w 0xdc42683df0356 0x1d14365852d0cca 0x1c6439d893112f2 0x18bc3a087330e86) (w 0x2adc21d82710ac6 0x43c17a828310c2 0xcc00781b710a6 0xf4c1698134806f))) (q (q (w 0x12d40b484ed109a 0x6dc430810f006e 0x1c6439d800f10a6 0xbd42b1862f0e86) (w 0x227c01bc0330506 0x4be0a08cfe821f 0x28209ec14b14ed 0x135c0048cdb0d06)) (q (w 0x3c003810f09ba 0x54616b81fe821f 0x3a04076819d0071 0x211c3c087a91202) (w 0x54425a8c6b14b6 0x3c332810f11b6 0x158c31787430e32 0xdc019828305ea)))) (q (q (q (w 0xa6412980a8821f 0xf7c10f864f1c16 0x1d1436581ab02d2 0x1c6439d893112f2) (w 0x18bc3a087330e86 0x2a623e82830ac6 0xf5c023834706e5 0x138c31f870e836b)) (q (w 0x29bc27d819d15be 0x13c409289011d02 0x6de23e816909da 0x1dc6aa8ee50215) (w 0x29bc0ce8245056a 0x291c4808e810fa6 0x135c00481b70f36 0x54425a84dd09c2))) (q (q (w 0x1c01b810f156e 0x18bc3a18719001e 0xcc14182f50ac6 0x1c04940378c3e) (w 0x42a049c037001e 0x247728077058a 0x135c12282b5033a 0x50c5378e8109ba)) (q (w 0x1c0a889010fa6 0x24c55b87a5001e 0x44c01b80330506 0x54203bc0371e1a) (w 0x1dc3e18f0d09c2 0x4a01bc037001e 0x4e347814f08c2 0xcb4007c037001e)))))))) (q (q (q (q (q (q (q (w 0x74a01bc0330c3a 0x22f455b879908fa 0xcc30e828305ea 0x18b401b874f18e6) (w 0x2104007828b001e 0x1a9a007c01b001e 0x4f43b8403798ce 0x18bc3a1871914b6)) (q (w 0x12d400788b50ac6 0xcc1ce8283113e 0x292c4c482e480ef 0x33040518077122a) (w 0x3c332889f0baa 0x5440c8407785ae 0x24e3e9860f05ae 0x3b45a38bcb0071))) (q (q (w 0x4941b7823f00e6 0x12d405180fb09da 0x9ac44983df0126 0x18bc12287430e32) (w 0x240413c82830fa6 0x158c00386650036 0x22e416b8033116a 0x3c455800f00ee)) (q (w 0x292c4c482ec80e7 0x22ac16b8073122a 0x24a039c00f109e 0x213c2678077800e) (w 0xaca039c073001e 0x177c0cf409382ba 0x1eb42b6850906b2 0x1ca085c3291b3e)))) (q (q (q (w 0x2cf410c40738c3e 0x1cc0078b76821f 0x1ce01e820e801f 0x2292089c2d71cc5) (w 0x159c0078b6102aa 0x55447441518066 0xcc2ae800f0ffe 0x148428c878e82ab)) (q (w 0x135c42380090bb6 0x1c63285d9096a 0x17ac133866518ea 0xa220c8c069001e) (w 0x9e40cc81c7145a 0x1c0c88861014e 0x17ac3328c750066 0x3c00382f3001e))) (q (q (w 0x31ec11188f48323 0x1c2a9815102aa 0x1b920a8c00f0066 0x1c3b2811d0f16) (w 0x17ac332806904ce 0x64c3e3411d801e 0x215c63d885482ab 0x29941834193909a)) (q (w 0x1a344584199977a 0x6440aa419f8f3e 0x17ac3328c7510c2 0x31fa0aac11d001e) (w 0x319408e86650322 0x554008800f02aa 0x17ac003866518ea 0x67c42b4011801e))))) (q (q (q (q (w 0x1c1418ab70c36 0x6c007883b0066 0x186c0cf41558022 0xa0c55b800f000e) (w 0x4940cc845f0066 0x1d0c498871909e2 0x1c141862f0e76 0x3c34684b50066)) (q (w 0x554120801b08fa 0x187c17a800f0022 0x1e3c05a848a8023 0x9fc00682d7172a) (w 0xcc00385d90446 0x2182006c11d001e 0x211c3c740b585ae 0x2416b8c2b0a42))) (q (q (w 0x199400684b509ae 0x3c05a85d9023a 0x3416b8852801b 0x11c18e400d8022) (w 0x1e3c1198eb2823b 0x1a3416b8b9505b6 0xcc0038283156e 0xac20aac01b001e)) (q (w 0x13b41e9853716ba 0x19b425a800f000e 0x135c26e80090ce2 0x27a4093862e8323) (w 0x11f40aa81910e2a 0x3c00682410066 0x732006c01105ea 0x32008c8ef076a)))) (q (q (q (w 0x3c2f582670c3e 0xa4c133400d8c3a 0x3430e800f0bd6 0xa0c55b819e801b) (w 0xb5c0ad8151024f 0x17ac003819314a6 0x159c2a98541001e 0x56a0a8c0330aba)) (q (w 0x154c0038857024e 0x99c03480330ace 0x1a600785eb02a2 0x20844b683c7054d) (w 0x2154346883b0fea 0x294c42a8011109a 0x1504007800700d2 0xcc006855d0ace))) (q (q (w 0xa64327400d8c3e 0x1a600682ec8023 0x29a006c00d005d 0xcc00681c9033a) (w 0x3c03485d30d1a 0x29c5258ca0801b 0x10fa007c68d05ae 0x103470680a3010e)) (q (w 0x2b24006402f814a 0x116c11c81328067 0xa0c42e884d10aa 0x7ca034c61f17d6) (w 0x232043c68d05ae 0x30409740a3854a 0x128434180a2814b 0x1c206863b12e6)))))) (q (q (q (q (q (w 0x49e06280388147 0x307a097c1d701d2 0x135c004800d0146 0x41a099c03309ba) (w 0x1a0c12482a50a16 0x1c20689730942 0x1c34182a8820f 0x135c004800d12e6)) (q (w 0x8b20a8c03309ba 0x3c0c63e415583a2 0x54405a815482b7 0xda4006813304da) (w 0x35ac0f0878e816b 0xcc2678853096a 0x32c0134133801a 0x4a43b4878f00be))) (q (q (w 0x31fc22d81330256 0x34206866510a6 0xcc26b84dd099e 0x17c0974027816a) (w 0x9a05ac1250816 0xb5c0aa40278c3e 0x9e0138369001a 0x31e20680c71bcd)) (q (w 0xcc26e84d70012 0x41a013c027001a 0x13d448584e3027a 0x2425a800d01f6) (w 0xda401984dd09ae 0x159c31787430e32 0x23a2065c45b004e 0x2940ad82971102)))) (q (q (q (w 0x1e043d484910182 0x28c635888f0252 0x135c00484b50cca 0xcc00680cb09ba) (w 0x18bc3a187190e76 0x116c01385670506 0xa5c44088e48197 0x1e9406080a502b6)) (q (w 0x13c46b584e308e6 0x12d400680fb09ea 0xcc26e84d70012 0x1d0c38c873b06d2) (w 0x9c2b382830c5e 0x1a2052c0cb08b6 0x85424880c102b6 0xda401984d709ba))) (q (q (w 0x1a600680cb004e 0x13b43ce84730e69 0x3ee3d283df0f42 0x4a42418d150f85) (w 0x103403480fa820f 0x1cec26b84dd001a 0x1c6406580a5020e 0x159c141862f0e86)) (q (w 0x12d4270845b004e 0x2400680c70066 0x1a601984dd09ae 0x25cc2f58c750529) (w 0xcc26e84d70012 0x2960348665001a 0x1e3a065c0c11bcd 0x1d7411d81130c3e))))) (q (q (q (q (w 0x24006840d0196 0xf846b584dd09ae 0x18bc3a1871909ea 0x116c01385670506) (w 0x1a43468033096a 0x16a427440a5814a 0x174c07a86050f3a 0x4a43c786290f3e)) (q (w 0xa0c317873b001a 0x31fa07dc45b0ace 0x8ec08980fb0c3e 0x1994065840b07f6) (w 0x24270800d081a 0x9c01984dd09ae 0x31c05280690d1a 0x137426b8009001a))) (q (q (w 0xf2c22140698066 0x52c03c804b004a 0x1dd40608d7906a6 0x3c0c07e8de70862) (w 0x90446b87a1119e 0x103431680a311b6 0x1d14365873b06d2 0x1d0439987430dee)) (q (w 0x2406382830c5e 0x159c00684dd09ae 0x133c0348029004e 0xd5c1d440258066) (w 0x31401c8cd90886 0x94006840d016e 0x9e0b28a20804b 0x2420680251bcd)))) (q (q (q (w 0x3401984dd09ae 0x702014ce33004b 0x322c0ba805919e6 0x187c431819514de) (w 0x244c31e84f90572 0x18640038397004a 0x2e447540338052 0x13dc6028d9100d3)) (q (w 0x186401288bb08fa 0xa4019883707be 0x22ea019c915004a 0x2e45fb40799ce2) (w 0x1e449689dd180a 0x28e48a80251176 0x28a052c1951d41 0x20dc01483df0c32))) (q (q (w 0x1e4a019c0250066 0x14fa051c0b3017a 0x27b43098447079a 0x31e1ad819504ee) (w 0x240128029180a 0xce012813f0066 0x1bc437b82511c0d 0x2fdc223834314f2)) (q (w 0x65405c89ed11d6 0x3ee0128c051c66 0x38cc07d80a509cd 0x13ac01288bb180a) (w 0xcc1c8838d122a 0x29616a822a8067 0x9441b86190065 0x162019c025027e))))))) (q (q (q (q (q (q (w 0x6a40ca817b1916 0x946028e33020f 0xce0198113800e 0x4fa097c6990425) (w 0x945864133804a 0x9407d890c827b 0x2a07dc113096a 0x13403881f51d86)) (q (w 0x5fc02f8dd1059a 0x2b3400382b903da 0x1e0c02f80df0146 0x244c23981250256) (w 0x2d4a005c02508fa 0x2940ba817d0146 0x1f24602800703ba 0x11cc23e89130016))) (q (q (w 0x1a2005c025024a 0x187c4318e3314ba 0x2c276871312f2 0x44c012890d07be) (w 0x2454019861901f6 0x945868025027e 0xc040c68aca8017 0x30ac0bf804d84f2)) (q (w 0x4a409689130f06 0x943d588630c72 0x2c30c8007024a 0x2e30f89150066) (w 0xce00382d50099 0x2e012800b1619 0x154443180b917f1 0x187c0058619004a)))) (q (q (q (w 0x7f40b08ad48017 0x29bc11885bf00e2 0x1ccc07e87830572 0x1d0c37b890d0e82) (w 0x1d14365862d114e 0x1c01282830c5e 0x10541238654809b 0x38403887930222)) (q (w 0xae4537810101da 0x14240a0804d0156 0x1d0439980fd0f06 0x229c3a186f7121a) (w 0x18bc3a286cb0c5a 0x218c00380250506 0x30ac2a5404d804a 0x11f405484f7024a))) (q (q (w 0x13ac31689130d4a 0xa0c31787430e32 0x10ec13889150016 0x229c48683df10c6) (w 0x3b8a02fc007004a 0x30440558783008a 0x23ac5fb8c1d1b42 0x229c486805f009a)) (q (w 0x18bc3a186f7004a 0xa448a800b0506 0x24b4616404d8c32 0x9430c873b00f2) (w 0x245400582830c5e 0x114653404d809a 0x28c3c980df1916 0x391c295820b02c2))))) (q (q (q (q (w 0x29bc28485690b6a 0x30dc16988eb0052 0x1b2c0a1878d18ea 0x17ac317873b0e8a) (w 0xa0c026886301fe 0x1c01289150016 0x4741b9405f8c32 0x17c099406986da)) (q (w 0x244c63a829a80bf 0x1c2f587ab0c72 0x2c026805f0c32 0x4f430f8025122a) (w 0x13609880e68017 0x1b7202fc007020d 0x1e6003867f12e6 0x103405b8cd90071))) (q (q (w 0x13fc07a88848147 0xfbc1fc80088153 0x183c75e86748173 0x2e52070c27504f2) (w 0x1c24585210dba 0x3d6432844681db 0x239a07dc18f02a5 0x1bd40d940fd9122)) (q (w 0x89411741018d8e 0x22dc20684331b56 0x4463128178820f 0x5d401682d10609) (w 0x24444b588730c76 0x373401d8d8c805b 0xae4016404d809a 0xb60038143121e)))) (q (q (q (w 0x363401d819704c5 0xb43328b6b01c6 0x11fc3d38143009a 0xb646c8473020e) (w 0x1894488896b0549 0x217c5f186d711ce 0xc6c01c88f30086 0x10c405580b70146)) (q (w 0x22dc20684331b56 0xee003890f08e6 0x2d5a026c21516fd 0x11fc3d38113842a) (w 0x243c2398e4f1222 0xb401d847f0f4e 0x351c083402d91b2 0x3c0a01dc473025e))) (q (q (w 0x11fc45b84311bca 0xae4306863d0f4e 0x1a6423985a31a86 0x15240af885e823b) (w 0xe418d88f30086 0x10c405580b70146 0x22dc20684331b56 0x2c7c5ac412f88e6)) (q (w 0x11fc3d3814301da 0xec08e88e7025e 0x11cc487802d0d32 0x22da016c00711b2) (w 0x120c3d3847d03c2 0xb646c802d0077 0x28c479809916fd 0x22dc0c0814f018a)))))) (q (q (q (q (q (w 0xb4041890f090e 0x121c45b840d0866 0xb4041890f08e6 0x22e351808a8133) (w 0x2d9208ec29316e5 0x134479412f8026 0x4c604c87a7009b 0x4c2099c0071d5d)) (q (w 0x85442f808b025e 0x5401680990f4e 0x17602e81ce805b 0xf84355806b0209) (w 0x12dc26086c107b6 0xa446b587551472 0x1384043406b853e 0xb4451806b1222))) (q (q (w 0x172035c88711fa 0x5ac0f2806b017e 0x63401c81e3002e 0x308c13c8247048a) (w 0x1c0c580a505aa 0x176477f8078802f 0x1854039827a80bb 0xf3a035c3cb088e)) (q (w 0x249a039c12101ea 0x1c490407989a2 0x2660038a58810f 0x2c0a07ac0071595) (w 0x1c5de4105800e 0x4c60038bc0825f 0x336a09ec0070d25 0x1c5f3413f800e)))) (q (q (q (w 0x5460038ef48283 0x3c2a0a9c0070bb5 0x1c5374155800e 0x57e0038f2682b7) (w 0x1a420b0c00710e5 0x1c002417b800e 0x436003810c800b 0x4ea0bfc0071295)) (q (w 0x1c156413b800e 0x63e00382c0831b 0x23a0c8c0070a5d 0x1c042408f800e) (w 0x64e00382f0810b 0xb2a0cbc0070549 0x1c4254199800e 0x1e00380ba833f))) (q (q (w 0x41c2cb840d1bc9 0x5f408d40bb916e 0x1f1409c803302ea 0x3cea019c26d02f2) (w 0x10645ab891102ba 0x228c05d803310be 0x384405084aa820f 0x21c15b843f0826)) (q (w 0x4a427784b5188e 0x24444b5847b0f8a 0x1c4c54283430c4a 0x368c38489790dea) (w 0xcc42f810711ce 0x2ec20c80af08aa 0x228c1ef87a7005a 0x28632488d91212))))) (q (q (q (q (w 0x379412e85970e69 0x1401c40bb881a 0x165c2738663000b 0x103466c8de50882) (w 0x217c02180bb10d6 0x2ee45b86650c4a 0x165c5af8dab0145 0x41e2068de504ba)) (q (w 0x41c6d5833d0861 0x10c6f2886b0b2e 0x2ec312885f1592 0x2ee33288b7081a) (w 0x1cc19083ab1885 0xadc23a86cd0602 0xb54226815b0336 0x482039cc230c1e))) (q (q (w 0x1cc5b5406b80d6 0x4e416a8a4b04f2 0x189442f81790f8a 0xadc0af40739146) (w 0x1dfc262815b0f8a 0x55c3438be311e6 0x239c0b28c1d0712 0xb405d80af00e6)) (q (w 0x228c48488d907be 0x2341e4859680e7 0x23631d840d032e 0x307447384b10219) (w 0x2bc22a817904fa 0x1f14094808d116e 0x1cc488896b08f6 0x1e9c01686490142)))) (q (q (q (w 0x236448488a307be 0x373405b805880e7 0x28c419408d929e 0x103443582430143) (w 0x13cc25a84408147 0x16ac04f87530e32 0x20448880a311ce 0x89404687c5016a)) (q (w 0xf7c3d3802d081a 0x242446c890f1146 0x243c22a8638811b 0x228c04688b711b2) (w 0x2daa046c0730f4e 0x4a404040a38852 0x20405187c48103 0x236445183df121e))) (q (q (w 0x115458040a38f4e 0xa7c05188b7015e 0x228c46c890f0f4e 0x2f8c25a83668147) (w 0x323c02184410156 0xa7c01687d110d6 0x1f14094840d121e 0x2d63d388d912ce)) (q (w 0x28405dc0c50495 0x2b22050c40d016a 0x16ac60787130eb2 0x4a405088e702ca) (w 0x1e9c01689670f8a 0x159446c890f07be 0x28605189111146 0x1c4c5f181c500ed))))))))) (q (q (q (q (q (q (q (q (w 0x1cdc17d8ab70252 0x28445b80af08aa 0x243c04680a31222 0x1e9c45183df00e6) (w 0xe2039c8d91212 0x103411281d70542 0x28603188b7011b 0xd540d785e9034d)) (q (w 0x1c4c4bc862111e6 0x1314050802d09e6 0x28e031894f0f8a 0x2d61f2896f0efd) (w 0xeec61e82b71c21 0x18ec6238cf5010e 0x41e0ed8f3a818b 0x217a086c2d701c1))) (q (q (w 0x31426e810d020e 0x28c488896b03b6 0x28420c80af016a 0x18c4a787c50252) (w 0x1cc46c89090f4e 0x26245b540a18c92 0x22dc206802f1222 0x13740868b7e805f)) (q (w 0x1884488896b0376 0xbc20c864911e6 0xe2017c0730142 0x28609c8dff167a) (w 0x1c846738237040d 0x2d5c051cd3306aa 0x34cc48486650142 0x1412062c073005e)))) (q (q (q (w 0x24ec09a83a7074a 0x3dc09f888b110a 0xd54062891112d6 0xbe0398649005e) (w 0xe2046c0630119 0xe5410281731c5a 0x3160d0806306d2 0x271438e8d2f0081)) (q (w 0x31425a86dd09e6 0x18c01680dd0342 0x3aa020c909016a 0x33242f681b90402) (w 0x1b0439987190206 0x1d543a887530646 0xa0404f851102ce 0x10447385ab0a86))) (q (q (w 0x244404688b7015e 0x253c3e281290102 0x23f40168063016a 0x23cc484829f110e) (w 0x2f8c055823c8083 0xa7c0b2851d0502 0xa7c5f18ab4811b 0xca47928528818b)) (q (w 0x494067802b0efe 0x25bc25a86dd089a 0x240416b84fb047a 0x19c45b80c500ee) (w 0x1884488808d11ce 0xb447980410a9e 0x1f12015c9090f4e 0x2d405089110102))))) (q (q (q (q (w 0x106699890903b6 0x14745f180a10145 0x34cc484823511ce 0x2f8c08580fc80ef) (w 0x3dc445888501e6 0xac1aa804100ee 0x1cc017890f053e 0xae46c89090f4e)) (q (w 0x22da017c16d16c9 0x1f140178179042e 0x106451811d0266 0x2ec19982110291) (w 0xaec12b88b70156 0x239c3aa86b9053e 0x1b5408e88910c9e 0x20c487829f0082))) (q (q (w 0xac3d38909005a 0x1ce34784608083 0xaec47986d5005d 0x13ec35c885f0c42) (w 0x1cc488853b0eaa 0x22dc041814f121e 0x1e9c01580410302 0xac0bb8b648057)) (q (w 0x22dc02e8b64805f 0x307447340418056 0x10420c80af000e 0x228c01587a70d32) (w 0x2a405d8004800f 0x239a002c40d19b2 0xac3d38005004e 0x22da013c90f11b2)))) (q (q (q (w 0x1c4878027156e 0x217c5c0802f17c6 0x10c43540078f4e 0x26c2fe8054804f) (w 0xe4161877f02d6 0x5c1808309025a 0x62c019890f014a 0x11543d380af0056)) (q (w 0x91412382d50272 0x9b40bc87c51846 0x68c0fb8bca802f 0x127c39882c30efe) (w 0x41448784b50602 0x91400b815500d6 0x4e416a8c2304f2 0x22dc22a81790f8a))) (q (q (w 0x228c01587a7004e 0x3bfc245401784da 0x3946c7895a804f 0x96c05582731b9a) (w 0x236414887550d72 0x2b242068de50086 0x1a34053402f853e 0x594013890f005e)) (q (w 0x10c0028de511ce 0xac02f87a7081a 0x1646c801702b6 0x34d447381651581) (w 0x243c14b81f903e2 0x5e43e281550232 0x56c00288b7015e 0x1c136801700be)))))) (q (q (q (q (q (w 0xac3d3802d11b2 0x3c440e540059146 0x62c184813b02de 0x1a8c0a78b290106) (w 0x1c36a807a800f 0x76445b87a7053e 0xa4c0a7802b0d46 0x1e0028083121e)) (q (w 0x1e400bc1790f89 0x76445b800704da 0xac002814f0d46 0x317404340059146) (w 0x1e34681530606 0x6940018ca5064d 0x6640c9800701f2 0x62c031806d16e6))) (q (q (w 0x1e002802b017e 0x1c5b9800f16fd 0x1e47980050056 0x2624659817f1961) (w 0x1aea007cd3304ba 0xd544c482070c22 0x1c007c00f004f 0x1672017c02b000a)) (q (w 0x14f444586111966 0xd5401780339a22 0x1401580070ae6 0x21ec45089ca805f) (w 0xbc1fe80071a66 0x22da002c02b000a 0x2cc02c4007802e 0x1200bc0e701c6)))) (q (q (q (w 0x50c00b402b809a 0x32a40764017800a 0x344356402f8bb2 0x6ac37f404181aa) (w 0x3072026c9310022 0x14c447384f91e3e 0xac09f868302ba 0x15645b80050286)) (q (w 0x1a410e836b0031 0xb6425c86ff0716 0x1b1c37a871902d2 0x15941ef86e10dc6) (w 0x5a408a84f68033 0x94c0d686c90e32 0x9bc020864f107e 0x2c405686670032))) (q (q (w 0x79c00881ab185a 0x9f42b283df1262 0x29f414c8b7c8023 0x341403440198d5e) (w 0x62400c80ad003a 0x12e408a826f030e 0x1c4c0b482d909ee 0x15941ef86df0de2)) (q (w 0xb421d801104fa 0xac29688fd110e 0x5c45b88d91146 0x12e40264011921e) (w 0x1bdc38c81b502d2 0x193c12981b10d92 0x2b42d38667008e 0x79c36784210162))))) (q (q (q (q (w 0x9f42b289791262 0x5a408b84f68033 0xb1c16480190e26 0x23f4443802d0022) (w 0x228c46c83df002e 0x10ca008c90f116e 0x18944888de90922 0xac00cc0c1081a)) (q (w 0x106002821510be 0x85442f847b16c9 0x4dc01b4047800a 0x36c16e860d0006) (w 0x24444b2818f09c2 0xb44bc8abf0c4a 0x1410a885f0286 0x3a143bf40038056))) (q (q (w 0x111405e81370686 0x1c4c0b484b502f6 0x11c48780030de2 0xe484802b000a) (w 0x44400880551221 0x10445b80030f8a 0x217c48488d91146 0x5c002821517c6)) (q (w 0x115400c88b68007 0x1410a885f0006 0xe46c88a30056 0x4638b85c90201) (w 0x67c00cc1131221 0x2d6201bc003000a 0x140a18131005e 0x32c1cf8884805f)))) (q (q (q (w 0x10342e9868d1bd2 0x854020c85f16ca 0x11e00180050056 0x4bc34685d300f9) (w 0x1141e98952809b 0x23c550834d00e2 0xa5c0f482d90dda 0x1c4c01a801d0efe)) (q (w 0x1b6412a86c50de2 0xc7c1bb8c1d02ae 0x15042b488e702ca 0x1894488812f009a) (w 0x23f4443802d0876 0x140a1802b0a5a 0x5e413e802f121e 0xdc3e28047116e))) (q (q (w 0x228c46c80170006 0x85402088b6803b 0xac002801d08aa 0xe00188d91146) (w 0xc01580130031 0x14001808b000a 0x50c27d8b588007 0x363200cc003000a)) (q (w 0x13e40fd8e1119b2 0x6407b80930d06 0xc0158ab30572 0x192a00ec0050286) (w 0x15c3bf402f82ca 0x31444d689cb0442 0x1b1401780ab03d2 0x5942d5889118a6))))))) (q (q (q (q (q (q (w 0x1dbc4738c29116e 0x3dc44588850216 0x2f8c00e890f0032 0xb40a184fb10be) (w 0xd54699800511fa 0x5c484802b0006 0x5945798516800b 0x8d44738c29158e)) (q (w 0xb40418013121e 0x4d418d80171212 0xac0028af50192 0xac00780058006) (w 0xd54019400f8006 0x11dc4e540138ae6 0x4c0078af510f6 0x34cc1aa80050ae6))) (q (q (w 0xe00a802b0006 0xd2c14386ef14f1 0x3e0018bae800b 0xb740be80f50609) (w 0x4e34189b50272 0x166c479825f16d9 0x243c00780130f8a 0x4e45180031192)) (q (w 0x12d425f83930f89 0x239a00bc0031192 0x3bfc7458a150282 0x23cc38e81510d72) (w 0x1a0c00b870d09ea 0x243c1af8013001e 0x13ac00188c90bee 0x242200bc8a307be)))) (q (q (q (w 0x1fc38140138026 0x4fc61f4019896a 0x23cc38286830baa 0x4c5f180190e1a) (w 0x2324487835f002e 0x4e48488a30006 0x30a00bc00316d1 0xc5c540198006)) (q (w 0x63409687a6803b 0x183c18081ef1842 0x66c13a81d5056e 0x9e431088f302b6) (w 0x217c53b82d51222 0xc487835f003a 0x26fa015c013024a 0x1f1409487a71b26))) (q (q (w 0xd7c46480130056 0x1392009c003121e 0x227c2ea848f0272 0x5c488896b14ee) (w 0x4c033801910be 0xc487835f09d6 0x244409e89cc8027 0x4c00188c9002e)) (q (w 0xc5ce4013921e 0xc31388c8802f 0x27c1f289328057 0x52c3d3877f0906) (w 0x12fc07381250286 0x253c47387c50b56 0xb600188c900ce 0x2e6a017c00318e5))))) (q (q (q (q (w 0x23245d7802f010a 0x4454140338006 0x124110812b14b6 0x43a008c56507be) (w 0xb7400c885f1202 0x201a01ac00f0272 0x2ab418c403787be 0x23242fb88a30692)) (q (w 0x304074404189d6 0x1e9c0a1847d116e 0x1f1425f80370906 0x242445184eb0bee) (w 0x2232023c0031192 0x304435686f902c6 0x104421b831b000a 0x12c0298417013a))) (q (q (w 0x239c28480110efe 0x1594443827d1122 0xc46484bf1212 0x256c20b4005808a) (w 0x217c48082d706a2 0x10437e88f3000a 0x3040238045028e 0x11f424188b70f4e)) (q (w 0xaf401b84730902 0x3c01a87c5097e 0x228c2fb83df0aca 0x4c27588fd110e) (w 0xc46489090066 0x25ec01e80f0800b 0x3c4808b6e8023 0x16c02884170006)))) (q (q (q (w 0x6744e6403d929e 0x2cb413c89cb0083 0x24043d381251192 0x1c144168a5505ae) (w 0x22dc224847d005e 0xc46484bf005a 0xec52a40458f8a 0x3322023c12b097e)) (q (w 0x19c4738c29128a 0x8840238449116e 0x114030877f07ca 0x2424002803d0f8a) (w 0xcc00980031192 0x12f414e8910800b 0xc4648b9b096a 0x1e9c567877e807b))) (q (q (w 0x1a3406681910476 0x23242fb803d001e 0x1e9a01ec4eb0006 0x23cc09781611896) (w 0x17dc007868d0056 0xf43e284bf09d6 0x272a01ec0031192 0x253c6ff805b1d46)) (q (w 0x13c5b640458272 0xda400780171caa 0x23240098005007a 0x74400b40058006) (w 0x4e00c885f05aa 0xac479825f0e09 0x35c42f80031192 0xc46480130f8a)))))) (q (q (q (q (q (w 0x12ec17c4013800a 0x337438587130ea6 0x5e23e84490042 0xba42ea815b05c9) (w 0x243c00e885f001e 0xd44011887c803b 0x50c06080df086e 0x11f424188b70f4e)) (q (w 0x1f4c30a82d708e6 0x17dc25f80368043 0x8e451890909d6 0x8c3e28139021d) (w 0x3c48082d70042 0x232400e801910be 0x4bc5cd401d8006 0x35c3e28b65019a))) (q (q (w 0x2e6a010c0031192 0x1f4c16b860f12da 0x8442f800f0d1a 0x1400188c9003a) (w 0x17540ad80e0803b 0x35c42f82d705d2 0x25ac1af80450f8a 0x8633288c9121e)) (q (w 0xa1407783a1023d 0x2cb462880171396 0xcdc05585a70162 0x239c03388b70d5e) (w 0x1f14448813905ba 0x35c13e80d301b2 0xc46488fd110e 0x5e1b4803b0c92)))) (q (q (q (w 0x242401685810f69 0x220c030894e8047 0x1f1409c812104d2 0xc46484b5097e) (w 0xae3e9860f05ae 0x253c696806118bd 0xc46484490f4e 0x1440008010805b)) (q (w 0xb459684170062 0xec48487c50272 0x232401188b70892 0x10420b40018006) (w 0x20b43d38143165a 0x22dc224802b0002 0x217c4808e810046 0x23244848021002e))) (q (q (w 0x7400980050006 0x39940444001801e 0x414114828d12b2 0x3342fa80990476) (w 0x2732008c68d0272 0x1f4c16b860f12da 0x443e280d710be 0x7400780010d1a)) (q (w 0x600188c9000a 0xa5c332896b09b5 0x243c001835f0002 0x50c0874005801e) (w 0x6442f82d71202 0x1414f87a7001e 0x2dc09340018002 0x18545358170800b))))) (q (q (q (q (w 0x89c24b87890d02 0x12541fc89248023 0x2fd440580b88027 0x4e0a780130246) (w 0x53c1bc8bf50305 0x1bc00740178d16 0xbc00088d9116e 0x9b40bc88a28033)) (q (w 0x2cc087401d805e 0x743e280e305aa 0x236433987a7028a 0x228c00c802f0002) (w 0x292200cc0031192 0x1354003401d8002 0xbc13688a3002e 0x446c80190d16))) (q (q (w 0x27bc0874007801e 0x5e16a80e31106 0x4646c801106bd 0xc1439881eb0385) (w 0x53c16b868f0612 0x2364001802f0022 0x3c00380330002 0x25401f83828023)) (q (w 0x6141d983ab0412 0x4c34789250246 0xd40a6806107fe 0x2364008814d131e) (w 0x3c00383690002 0xb8c1f3848c8023 0x4e0a2868f057e 0x2fd41f8849d1249)))) (q (q (q (w 0x440a2898f0026 0x446c800706d2 0xb5c10c4011801e 0x2fd4195802f1202) (w 0x1a2c001801d1b4e 0x2364003800f0022 0x187c000c0150002 0x1e30c80008007)) (q (w 0x218a007c2671199 0x1dea008c851004a 0x944534013848e 0x946024015912a) (w 0xd840b580388033 0x1640ba81590382 0x322c0ad86131346 0x984063827704f2))) (q (q (w 0x760008025032a 0x72010c61d0001 0x97c02f88cd01f6 0x400180210022) (w 0x1712001c0010c32 0xc1774011801a 0x400180290002 0x6600c80008007)) (q (w 0x53c00f85eb09f5 0x200ec3690002 0x28c216401f8052 0x6400e801f004e) (w 0x761b48001004a 0x24400c896f002d 0x10ca00bc01d0272 0x10c6f28d8f000a)))))))) (q (q (q (q (w 0x13ac005840d1592 0x6400b8001004a 0x40128c86800b 0x1d404b4005800a) (w 0xd6c1188adf0012 0x2bdc10680131916 0x343c03280390172 0x53c12c8b3d01ce)) (q (w 0x6400b8003000a 0x308c123810e800b 0x6400282d50272 0x159c30c8014800b) (w 0xc21d8017000a 0xcb446640058002 0x1462680008013 0x14003800e8017))) (q (q (w 0x4e03382ce801f 0x400180070011 0x37a003c0051196 0x7843cc40098aee) (w 0x343fb4015800a 0x360028001002a 0x240409280ab0011 0x233425981bf0ee6)) (q (w 0x18641ef873b084e 0x19c43f88950c5e 0x3c2f58891117e 0xc14181090906) (w 0x192400580050002 0x1c006829f01fe 0x187400280010022 0x4c36140078002)))) (q (w 0x1c2ae8567000a 0x1400880030002 0x1b0002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h58 h59 h64 h75 h76 h92 h96 h108 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4012,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1133 21),Z2058,Z2907⟩,⟨⟨Z332,Z4094,Z332,Z332⟩,Z1403,Z2343,Z3293⟩,⟨⟨Z688,Z4158,Z688,Z688⟩,(R u96 (R Z1653 u92 92) 96),(R Z2482 u108 108),Z3670⟩,⟨Z933,(R Z1865 u108 108),Z2686,Z3916⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4029,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1201,(R (R Z2140 u41 41) u58 58),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R u65 Z437 65),Z4110,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1520,Z2372,(R u96 Z3309 96)⟩,⟨(R Z775 u75 75),Z1727,Z2586,Z3778⟩,⟨Z984,Z1905,(R u101 (R u85 Z2736 85) 101),Z3955⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1268 121),(R (R (R Z2219 u75 75) u108 108) u123 123),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z498 76),Z4126,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1546,Z2390,Z3458⟩,⟨(R u76 Z814 76),Z1763,Z2647,Z3862⟩,⟨Z1027,(R u101 Z1986 101),Z2798,Z3976⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4063,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1322,(R u101 Z2307 101),(R Z3209 u122 122)⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z4142,(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,Z1592,Z2427,Z3577⟩,⟨Z883,Z1811,Z2664,Z3898⟩,⟨(R u85 Z1073 85),Z2029,Z2852,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4016,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1158 85),Z2062,Z2911⟩,⟨⟨(R Z349 u69 69),Z4098,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1475 85),Z2356,(R u96 Z3297 96)⟩,⟨⟨Z715,Z4162,Z715,Z715⟩,(R u96 (R Z1657 u92 92) 96),(R u121 Z2516 121),Z3712⟩,⟨Z944,(R Z1870 u108 108),Z2690,Z3942⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4033,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1217 96),Z2148,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R Z455 u75 75),Z4114,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1532,Z2376,Z3318⟩,⟨Z781,Z1750,(R Z2592 u122 122),Z3786⟩,⟨Z1000,(R u101 Z1935 101),Z2753,Z3959⟩⟩,⟨⟨⟨Z160,Z4051,Z160,Z160⟩,Z1282,Z2224,Z3158⟩,⟨⟨Z502,Z4130,Z502,Z502⟩,Z1570,Z2409,Z3514⟩,⟨(R u96 Z819 96),Z1773,Z2651,Z3868⟩,⟨(R Z1037 u92 92),(R u101 Z1996 101),Z2806,Z3980⟩⟩,⟨⟨⟨Z262,Z4081,Z262,Z262⟩,(R Z1339 u122 122),(R u101 Z2316 101),Z3245⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4146,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,Z1598,Z2434,Z3620⟩,⟨Z920,Z1818,Z2674,Z3902⟩,⟨(R u85 Z1103 85),Z2043,Z2858,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1168 85),(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨⟨Z398,Z4102,Z398,Z398⟩,(R u85 Z1487 85),Z2362,Z3301⟩,⟨⟨Z723,Z4166,Z723,Z723⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u49 49) u58 58),Z3758⟩,⟨Z969,(R u101 Z1891 101),Z2694,Z3947⟩⟩,⟨⟨⟨Z88,Z4038,Z88,Z88⟩,(R u96 Z1222 96),(R (R Z2164 u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z479,Z4118,Z479,Z479⟩,(R u96 Z1538 96),Z2380,Z3327⟩,⟨(R u76 Z804 76),Z1754,Z2627,Z3828⟩,⟨Z1013,(R u101 Z1939 101),Z2790,Z3964⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4055,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1302,Z2229,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z524,Z4134,Z524,Z524⟩,(R u96 Z1583 96),Z2415,Z3524⟩,⟨(R u96 Z823 96),Z1797,Z2655,Z3877⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),Z2832,Z3984⟩⟩,⟨⟨⟨Z287,Z4085,Z287,Z287⟩,Z1378,Z2325,Z3257⟩,⟨⟨Z647,Z4150,Z647,Z647⟩,(R u96 Z1635 96),(R Z2458 u64 64),Z3653⟩,⟨Z924,Z1842,Z2678,Z3907⟩,⟨(R u85 Z1107 85),Z2048,(R Z2884 u64 64),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4025,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1180,Z2117,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z404,Z4106,Z404,Z404⟩,Z1507,Z2368,(R u96 Z3305 96)⟩,⟨Z760,(R u101 (R u65 Z1704 65) 101),Z2574,Z3762⟩,⟨Z979,(R u101 Z1896 101),Z2698,Z3951⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1227,(R (R Z2169 u108 108) u122 122),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z491,Z4122,Z491,Z491⟩,(R u96 Z1542 96),Z2386,Z3339⟩,⟨(R u96 (R u76 Z809 76) 96),Z1758,(R Z2642 u123 123),Z3832⟩,⟨Z1019,Z1958,Z2794,Z3970⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4059,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R Z1312 u25 25) u58 58),Z2237,Z3200⟩,⟨⟨Z532,Z4138,Z532,Z532⟩,(R u96 Z1587 96),Z2421,Z3568⟩,⟨(R u85 (R u65 Z862 65) 85),Z1801,Z2660,Z3881⟩,⟨(R u85 Z1065 85),Z2019,Z2840,Z3991⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4089,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R Z1392 u75 75) u92 92) u123 123),Z2335,(R Z3262 u123 123)⟩,⟨⟨(R Z668 u69 69),Z4154,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u96 Z1646 96),Z2463,Z3660⟩,⟨Z928,Z1848,Z2682,Z3912⟩,⟨(R u85 Z1111 85),Z2052,Z2889,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4013,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1142 21),Z2059,Z2908⟩,⟨⟨Z333,Z4095,Z333,Z333⟩,Z1409,Z2345,(R u96 Z3294 96)⟩,⟨⟨Z694,Z4159,Z694,Z694⟩,(R u96 (R Z1654 u92 92) 96),(R Z2484 u108 108),Z3707⟩,⟨Z934,(R Z1866 u108 108),Z2687,Z3917⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4030,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1213 96),(R (R Z2141 u41 41) u58 58),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R u65 Z440 65),Z4111,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1527 96),Z2373,(R u96 Z3310 96)⟩,⟨(R Z776 u75 75),Z1729,(R Z2588 u122 122),Z3780⟩,⟨Z985,(R u101 Z1932 101),(R u101 (R u85 Z2742 85) 101),Z3956⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4047,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u121 Z1271 121),(R (R (R Z2220 u75 75) u108 108) u123 123),(R u121 Z3144 121)⟩,⟨⟨(R u76 Z499 76),Z4127,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1551,Z2391,Z3473⟩,⟨(R u96 (R u76 Z815 76) 96),Z1765,Z2648,Z3863⟩,⟨Z1028,(R u101 Z1987 101),Z2801,Z3977⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4064,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2310 101),(R Z3210 u122 122)⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),Z4143,(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,Z1595,Z2428,Z3578⟩,⟨Z897,Z1813,Z2665,Z3899⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2030,Z2853,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1159 85),Z2063,(R u121 Z2939 121)⟩,⟨⟨(R Z350 u69 69),Z4099,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1478 85),Z2358,Z3298⟩,⟨⟨Z718,Z4163,Z718,Z718⟩,(R u96 (R Z1658 u92 92) 96),Z2537,Z3713⟩,⟨Z945,(R u37 (R Z1888 u5 5) 37),Z2691,Z3943⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4034,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1219 96),Z2150,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z459,Z4115,Z459,Z459⟩,Z1533,Z2377,Z3319⟩,⟨Z786,Z1751,(R Z2593 u122 122),Z3825⟩,⟨Z1001,(R u101 Z1936 101),Z2764,Z3960⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4052,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1288,Z2225,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z503,Z4131,Z503,Z503⟩,Z1572,Z2411,Z3515⟩,⟨(R u96 (R u76 Z820 76) 96),Z1774,Z2652,Z3874⟩,⟨(R Z1039 u92 92),(R u101 Z1997 101),Z2811,Z3981⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4082,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2317 101),Z3246⟩,⟨⟨Z621,Z4147,Z621,Z621⟩,Z1599,Z2435,Z3632⟩,⟨Z921,Z1822,Z2675,Z3904⟩,⟨(R u85 Z1104 85),Z2044,Z2859,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4022,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1169 85),(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨⟨Z400,Z4103,Z400,Z400⟩,(R u85 Z1488 85),Z2365,Z3302⟩,⟨⟨Z724,Z4167,Z724,Z724⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u49 49) u58 58),Z3759⟩,⟨Z970,(R u101 Z1892 101),Z2695,Z3948⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4039,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1223 96),(R (R Z2166 u108 108) u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u76 Z486 76),Z4119,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u96 Z1539 96),Z2381,Z3328⟩,⟨Z805,Z1755,Z2630,Z3829⟩,⟨Z1014,(R u101 Z1940 101),Z2791,Z3965⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4056,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1305,Z2231,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z528,Z4135,Z528,Z528⟩,(R u96 Z1584 96),Z2416,Z3525⟩,⟨Z830,Z1798,Z2656,Z3878⟩,⟨(R u85 Z1060 85),Z2011,Z2837,Z3985⟩⟩,⟨⟨⟨Z288,Z4086,Z288,Z288⟩,(R (R Z1389 u92 92) u123 123),Z2329,(R Z3258 u123 123)⟩,⟨⟨Z648,Z4151,Z648,Z648⟩,(R u96 Z1636 96),(R Z2459 u64 64),Z3654⟩,⟨Z925,Z1843,Z2679,Z3908⟩,⟨(R u85 Z1108 85),Z2049,(R Z2885 u64 64),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4026,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,Z2128,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z405,Z4107,Z405,Z405⟩,Z1510,Z2369,(R u96 Z3306 96)⟩,⟨(R Z771 u75 75),Z1712,Z2577,Z3763⟩,⟨Z980,(R u101 Z1898 101),Z2699,Z3952⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1228 96),Z2170,(R u121 Z3132 121)⟩,⟨⟨Z495,Z4123,Z495,Z495⟩,Z1543,Z2387,Z3372⟩,⟨(R u76 Z810 76),Z1760,(R Z2644 u123 123),Z3859⟩,⟨Z1021,(R u37 Z1960 37),Z2795,Z3971⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4060,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R Z1313 u25 25) u58 58),Z2240,(R Z3205 u122 122)⟩,⟨⟨(R Z533 u12 12),Z4139,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u96 Z1588 96),Z2424,Z3569⟩,⟨(R u85 (R u65 Z868 65) 85),Z1808,Z2661,Z3882⟩,⟨(R u85 Z1066 85),Z2022,Z2841,Z3992⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4090,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1393 u75 75) u123 123),Z2340,(R Z3263 u123 123)⟩,⟨⟨(R Z669 u69 69),Z4155,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1647 96),Z2471,Z3661⟩,⟨Z929,Z1854,Z2683,Z3913⟩,⟨(R u85 Z1112 85),Z2053,Z2892,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4014,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1156 85),Z2060,Z2909⟩,⟨⟨Z334,Z4096,Z334,Z334⟩,(R (R Z1419 u12 12) u32 32),Z2346,Z3295⟩,⟨⟨Z697,Z4160,Z697,Z697⟩,(R u96 (R Z1655 u92 92) 96),(R Z2486 u108 108),Z3708⟩,⟨Z936,(R Z1868 u108 108),Z2688,Z3940⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4031,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1215,(R (R Z2142 u41 41) u58 58),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R u65 Z441 65),Z4112,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1529 96),Z2374,Z3311⟩,⟨Z777,Z1735,(R Z2589 u122 122),Z3782⟩,⟨Z988,(R u101 Z1933 101),(R u101 (R u85 Z2745 85) 101),Z3957⟩⟩,⟨⟨⟨Z141,Z4048,Z141,Z141⟩,(R u121 Z1274 121),(R (R (R Z2221 u75 75) u108 108) u123 123),(R u121 Z3150 121)⟩,⟨⟨(R u76 Z500 76),Z4128,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1553,Z2392,Z3509⟩,⟨(R u76 Z816 76),Z1770,Z2649,Z3864⟩,⟨Z1031,(R u101 Z1988 101),Z2802,Z3978⟩⟩,⟨⟨⟨Z190,Z4079,Z190,Z190⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2311 101),Z3211⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),Z4144,(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,Z1596,Z2430,Z3587⟩,⟨Z898,Z1814,Z2666,Z3900⟩,⟨Z1076,Z2031,Z2855,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1166 85),(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨⟨(R Z352 u69 69),Z4100,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1481 85),Z2359,(R u96 Z3299 96)⟩,⟨⟨Z720,Z4164,Z720,Z720⟩,Z1659,Z2541,Z3716⟩,⟨Z967,(R u101 Z1889 101),Z2692,Z3944⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4036,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1220,Z2152,Z3052⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,Z1536,Z2378,Z3321⟩,⟨Z792,Z1752,Z2594,Z3826⟩,⟨Z1011,(R u101 Z1937 101),Z2767,Z3962⟩⟩,⟨⟨⟨Z173,Z4053,Z173,Z173⟩,Z1299,Z2226,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z505,Z4132,Z505,Z505⟩,(R u96 Z1580 96),Z2413,Z3517⟩,⟨(R u76 Z821 76),Z1791,Z2653,Z3875⟩,⟨(R Z1040 u92 92),(R u101 Z1998 101),Z2813,Z3982⟩⟩,⟨⟨⟨Z284,Z4083,Z284,Z284⟩,Z1341,(R u101 Z2320 101),Z3247⟩,⟨⟨Z622,Z4148,Z622,Z622⟩,Z1605,(R Z2456 u64 64),Z3651⟩,⟨Z922,Z1839,Z2676,Z3905⟩,⟨(R u85 Z1105 85),Z2045,(R Z2880 u64 64),Z4001⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4023,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1170 85),(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨⟨Z401,Z4104,Z401,Z401⟩,Z1496,Z2366,(R u96 Z3303 96)⟩,⟨Z731,(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u49 49) u58 58),Z3760⟩,⟨Z971,(R u101 Z1894 101),Z2696,Z3949⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4040,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1225 96),(R (R Z2167 u108 108) u122 122),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u76 Z488 76),Z4120,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u96 Z1540 96),Z2382,Z3331⟩,⟨(R u96 Z806 96),Z1756,Z2639,Z3830⟩,⟨Z1015,(R u101 Z1941 101),Z2792,Z3967⟩⟩,⟨⟨⟨Z179,Z4057,Z179,Z179⟩,(R (R Z1310 u25 25) u58 58),Z2234,Z3187⟩,⟨⟨Z529,Z4136,Z529,Z529⟩,(R u96 Z1585 96),Z2418,Z3564⟩,⟨(R u21 (R u1 Z836 1) 21),Z1799,Z2658,Z3879⟩,⟨(R u85 Z1062 85),Z2016,Z2838,Z3986⟩⟩,⟨⟨⟨Z289,Z4087,Z289,Z289⟩,(R (R (R Z1390 u75 75) u92 92) u123 123),Z2330,(R Z3259 u123 123)⟩,⟨⟨(R Z665 u69 69),Z4152,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u96 Z1641 96),(R Z2460 u64 64),Z3656⟩,⟨Z926,Z1844,Z2680,Z3909⟩,⟨(R u85 Z1109 85),Z2050,Z2887,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4027,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1189,(R (R Z2138 u41 41) u58 58),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z406,Z4108,Z406,Z406⟩,Z1518,Z2370,Z3307⟩,⟨(R Z772 u75 75),Z1723,Z2580,Z3764⟩,⟨Z982,(R u101 Z1901 101),(R u37 (R u21 Z2710 21) 37),Z3953⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1231,(R Z2192 u41 41),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z496 76),Z4124,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1544,Z2388,Z3399⟩,⟨(R u96 Z811 96),Z1761,(R Z2645 u123 123),Z3860⟩,⟨Z1022,(R u37 Z1972 37),Z2796,Z3973⟩⟩,⟨⟨⟨Z183,Z4061,Z183,Z183⟩,(R Z1314 u58 58),Z2276,(R Z3206 u122 122)⟩,⟨⟨(R u76 Z602 76),Z4140,(R u76 Z602 76),(R u76 Z602 76)⟩,(R u96 Z1589 96),Z2425,Z3570⟩,⟨(R u85 (R u65 Z873 65) 85),Z1809,Z2662,Z3896⟩,⟨(R u85 Z1068 85),Z2025,Z2849,Z3993⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4092,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1396,Z2341,Z3291⟩,⟨⟨(R Z670 u69 69),Z4156,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1648 96),Z2475,Z3665⟩,⟨Z930,Z1856,Z2684,Z3914⟩,⟨Z1128,Z2054,Z2902,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4015,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1157 85),Z2061,Z2910⟩,⟨⟨Z344,Z4097,Z344,Z344⟩,(R (R Z1420 u12 12) u32 32),Z2348,Z3296⟩,⟨⟨Z698,Z4161,Z698,Z698⟩,(R u96 Z1656 96),(R Z2487 u108 108),Z3710⟩,⟨Z941,(R Z1869 u108 108),Z2689,Z3941⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4032,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1216 96),(R Z2143 u58 58),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u65 Z450 65),Z4113,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1530 96),Z2375,Z3317⟩,⟨Z779,Z1749,(R Z2591 u122 122),Z3783⟩,⟨Z989,(R u101 Z1934 101),(R u101 (R u85 Z2746 85) 101),Z3958⟩⟩,⟨⟨⟨Z151,Z4049,Z151,Z151⟩,(R u121 Z1277 121),(R (R Z2222 u75 75) u123 123),Z3155⟩,⟨⟨(R u76 Z501 76),Z4129,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1565,Z2401,Z3512⟩,⟨(R u96 Z817 96),Z1772,Z2650,Z3866⟩,⟨(R Z1036 u92 92),(R u101 Z1995 101),Z2803,Z3979⟩⟩,⟨⟨⟨Z261,Z4080,Z261,Z261⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2313 101),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),Z4145,(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,Z1597,Z2432,Z3613⟩,⟨Z901,Z1817,Z2667,Z3901⟩,⟨(R u21 Z1083 21),Z2042,Z2856,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4020,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1167 85),(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨⟨Z379,Z4101,Z379,Z379⟩,(R u85 Z1482 85),Z2361,(R u96 Z3300 96)⟩,⟨⟨Z721,Z4165,Z721,Z721⟩,(R u37 (R u1 Z1666 1) 37),Z2553,Z3756⟩,⟨Z968,(R u101 Z1890 101),Z2693,Z3945⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1221,Z2161,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z478,Z4117,Z478,Z478⟩,(R u96 Z1537 96),Z2379,Z3322⟩,⟨(R (R Z798 u12 12) u32 32),Z1753,(R Z2617 u49 49),Z3827⟩,⟨Z1012,(R u101 Z1938 101),Z2768,Z3963⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4054,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1300,Z2228,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z510,Z4133,Z510,Z510⟩,(R u96 Z1582 96),Z2414,Z3521⟩,⟨(R u96 (R u76 Z822 76) 96),Z1796,Z2654,Z3876⟩,⟨(R Z1041 u92 92),(R u101 Z1999 101),Z2814,Z3983⟩⟩,⟨⟨⟨Z285,Z4084,Z285,Z285⟩,(R Z1362 u25 25),(R u101 Z2322 101),Z3252⟩,⟨⟨Z645,Z4149,Z645,Z645⟩,(R u96 Z1634 96),Z2457,Z3652⟩,⟨Z923,Z1840,Z2677,Z3906⟩,⟨(R u85 Z1106 85),Z2046,(R Z2881 u64 64),Z4002⟩⟩⟩,⟨⟨⟨⟨Z35,Z4024,Z35,Z35⟩,(R u85 Z1171 85),Z2112,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z403,Z4105,Z403,Z403⟩,Z1500,Z2367,Z3304⟩,⟨Z734,(R u101 (R u65 Z1703 65) 101),(R Z2567 u58 58),Z3761⟩,⟨Z972,(R u101 Z1895 101),Z2697,Z3950⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4041,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1226 96),(R Z2168 u122 122),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u76 Z489 76),Z4121,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u96 Z1541 96),Z2385,Z3333⟩,⟨(R u76 Z808 76),Z1757,(R Z2641 u123 123),Z3831⟩,⟨Z1018,Z1957,Z2793,Z3969⟩⟩,⟨⟨⟨Z180,Z4058,Z180,Z180⟩,(R (R Z1311 u25 25) u58 58),Z2235,Z3193⟩,⟨⟨Z531,Z4137,Z531,Z531⟩,(R u96 Z1586 96),Z2420,Z3566⟩,⟨(R u21 (R u1 Z842 1) 21),Z1800,Z2659,Z3880⟩,⟨(R u85 Z1064 85),Z2017,Z2839,Z3990⟩⟩,⟨⟨⟨Z293,Z4088,Z293,Z293⟩,(R (R (R Z1391 u75 75) u92 92) u123 123),Z2332,(R Z3260 u123 123)⟩,⟨⟨(R Z666 u69 69),Z4153,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u96 Z1642 96),(R Z2461 u64 64),Z3658⟩,⟨Z927,Z1847,Z2681,Z3911⟩,⟨(R u85 Z1110 85),Z2051,Z2888,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4028,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1195,(R Z2139 u41 41),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u1 Z408 1),Z4109,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1519,Z2371,(R u96 Z3308 96)⟩,⟨(R Z773 u75 75),Z1726,Z2583,Z3776⟩,⟨Z983,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2716 21) 37),Z3954⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1265 121),(R (R Z2217 u108 108) u123 123),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z497 76),Z4125,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1545,Z2389,Z3424⟩,⟨(R u96 Z813 96),Z1762,(R Z2646 u123 123),Z3861⟩,⟨Z1025,(R u101 Z1985 101),Z2797,Z3974⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4062,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1319,(R u101 Z2304 101),(R Z3207 u122 122)⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z4141,(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,Z1591,Z2426,Z3574⟩,⟨(R u85 (R u65 Z875 65) 85),Z1810,Z2663,Z3897⟩,⟨(R u85 Z1069 85),Z2028,Z2850,Z3994⟩⟩,⟨⟨⟨Z331,Z4093,Z331,Z331⟩,Z1398,Z2342,Z3292⟩,⟨⟨Z671,Z4157,Z671,Z671⟩,(R u96 Z1652 96),Z2477,Z3668⟩,⟨Z932,Z1860,Z2685,Z3915⟩,⟨Z1129,Z2055,Z2906,Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
