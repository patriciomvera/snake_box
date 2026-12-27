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
private def s2570404 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 140750240481440) (lf 140203907735783) (lf 15772057652)) (node (lf 10805747849) (lf 13758931085) (lf 17249067261) (lf 126458199326806)) (node (lf 100616656707719) (lf 68725718605909) (lf 3539301) (lf 100616656707719)) (node (lf 1482805) (lf 131407277777095) (lf 116558836432926) (lf 1482805))) (node (node (lf 9597689991) (lf 8412670170696942895236) (lf 9445818464107210014928) (lf 136351656640566)) (node (lf 8117414157133615939732) (lf 62128917192781) (lf 3252619) (lf 15301697636)) (node (lf 89464347826477860678565896) (lf 123709890863261) (lf 3473789) (lf 89464347826477860678565896)) (node (lf 66524279136309) (lf 62129454227529) (lf 13423108168) (lf 66524279136309))) (node (node (lf 11342585993) (lf 1646665) (lf 991335) (lf 1597547)) (node (lf 15100813469) (lf 132506252353681) (lf 3309867) (lf 16913358972)) (node (lf 1925295) (lf 123710025162911) (lf 123154966773776) (lf 1925295)) (node (lf 12685058205) (lf 136904835915977) (lf 16643981347) (lf 12685058205))) (node (node (lf 10335977619) (lf 12175328519692063703106) (lf 208915598639164) (lf 131954818023496)) (node (lf 55528894275589) (lf 14899929286) (lf 3391829) (lf 55528894275589)) (node (lf 16040583343) (lf 12986944728738332016672) (lf 109961632350236) (lf 16040583343)) (node (lf 140200551866551) (lf 1958123) (lf 11275165736) (lf 140200551866551)))) (node (node (node (lf 1204359) (lf 581699) (lf 140203773452463) (lf 139650057355316)) (node (lf 1310856) (lf 14027448519) (lf 17249067249) (lf 136353804124246)) (node (lf 6715398561535624495238) (lf 68725718556749) (lf 3482023) (lf 6715398561535624495238)) (node (lf 33538661720085) (lf 130857454854310) (lf 136350046027806) (lf 33538661720085))) (node (node (lf 13355835527) (lf 56630687899719) (lf 9445818463007429755056) (lf 13423370312)) (node (lf 999903581619609742) (lf 62128917192721) (lf 3449251) (lf 138553766936676)) (node (lf 97318121808009) (lf 139103053652125) (lf 85771570872336) (lf 97318121808009)) (node (lf 12685107355) (lf 57731139051561) (lf 14362632278) (lf 12685107355))) (node (node (lf 1155085) (lf 99135754527523827993837576) (lf 1040471) (lf 16643981379)) (node (lf 15100813457) (lf 1744981) (lf 3506485) (lf 138554572243056)) (node (lf 12685025453) (lf 140202699579599) (lf 131951059927056) (lf 12685025453)) (node (lf 103915996946589) (lf 132506789388489) (lf 17046683683) (lf 103915996946589))) (node (node (lf 46732801122309) (lf 1925325) (lf 2089087) (lf 117661971955796)) (node (lf 125906229469349) (lf 53332287348809) (lf 3539285) (lf 125906229469349)) (node (lf 62125695672361) (lf 123710025212065) (lf 125354795368476) (lf 62125695672361)) (node (lf 12819341489) (lf 68727060930605) (lf 138549740404776) (lf 12819341489)))) (node (node (node (lf 1597587) (lf 55531042054213) (lf 9372022478413690945710) (lf 116560447045686)) (node (lf 981871590655615122) (lf 14966972615) (lf 17249050865) (lf 126458870415456)) (node (lf 31339370061861) (lf 123709890977949) (lf 3424633) (lf 31339370061861)) (node (lf 1387141674136010772) (lf 62129454243941) (lf 11275624488) (lf 1387141674136010772))) (node (node (lf 40134925950983) (lf 127008023060679) (lf 2039989) (lf 14362894422)) (node (lf 53328528793617) (lf 123709085573265) (lf 3522833) (lf 136354877866086)) (node (lf 1044931881915957384) (lf 69825498701911) (lf 92368640737296) (lf 1044931881915957384)) (node (lf 68723570860085) (lf 66527500509225) (lf 15302156388) (lf 68723570860085))) (node (node (lf 927837191354310790) (lf 110514274869385) (lf 712759) (lf 17046683715)) (node (lf 303139) (lf 1531274456545656852) (lf 3408201) (lf 139654889193596)) (node (lf 15906349229) (lf 9371950412022486253726) (lf 86871887822876) (lf 15906349229)) (node (lf 12819325087) (lf 136905372803241) (lf 11274838056) (lf 12819325087))) (node (node (lf 10537312389) (lf 1794243) (lf 141304358756543) (lf 14227955796)) (node (lf 8412490009117514285188) (lf 66526963769429) (lf 3473761) (lf 8412490009117514285188)) (node (lf 16174686383) (lf 1876069) (lf 131951865233436) (lf 16174686383)) (node (lf 17248542881) (lf 139104396091597) (lf 13087703092) (lf 17248542881)))) (node (node (node (lf 13221568645) (lf 117111478853765) (lf 111225344864161882050265136) (lf 126456051843126)) (node (lf 33537050976269) (lf 1712209) (lf 17249018081) (lf 136354475212896)) (node (lf 89464347826477860678582308) (lf 123709890928845) (lf 3539321) (lf 89464347826477860678582308)) (node (lf 1556663) (lf 62129454243913) (lf 12215148598) (lf 1556663))) (node (node (lf 13490004103) (lf 127008023044231) (lf 1876181) (lf 15302418532)) (node (lf 1319071) (lf 123709085556881) (lf 3424553) (lf 16108052592)) (node (lf 1532077) (lf 123710025195735) (lf 13087408144) (lf 1532077)) (node (lf 12685107357) (lf 128108608659625) (lf 1335403) (lf 12685107357))) (node (node (lf 7674566190327676371080) (lf 936859236700815496) (lf 17181909224) (lf 123158724870216)) (node (lf 1351717) (lf 14899929286) (lf 3539273) (lf 1351717)) (node (lf 16040468655) (lf 12986944728738600517712) (lf 98966515908636) (lf 16040468655)) (node (lf 17114325175) (lf 9150666052579048063144) (lf 117659019165736) (lf 17114325175))) (node (node (lf 14295408773) (lf 14832771277) (lf 140754602934462) (lf 138552693194836)) (node (lf 30239321546759) (lf 14967070875) (lf 3391845) (lf 30239321546759)) (node (lf 16174686381) (lf 1603340847750348836) (lf 92369580261406) (lf 16174686381)) (node (lf 104466222547104) (lf 1957999) (lf 123157382692916) (lf 104466222547104))))) (node (node (node (node (lf 1106053) (lf 140750106263712) (lf 140203907735759) (lf 131953475846196)) (node (lf 10738630792) (lf 15906611405) (lf 141304358969585) (lf 14362173526)) (node (lf 127005875314855) (lf 68725987057749) (lf 3408241) (lf 127005875314855)) (node (lf 33538930286629) (lf 131407277777063) (lf 123155906297886) (lf 33538930286629))) (node (node (lf 11208302727) (lf 8412670172895966150788) (lf 9445818464107210014896) (lf 138550679928886)) (node (lf 8117414157133615890572) (lf 62128917192777) (lf 3326211) (lf 15772450916)) (node (lf 97318121824393) (lf 139103322218653) (lf 3506557) (lf 97318121824393)) (node (lf 66524279136297) (lf 62129454227497) (lf 14227767331) (lf 66524279136297))) (node (node (lf 13490069641) (lf 99135754527527676485877828) (lf 991319) (lf 1925315)) (node (lf 10805813393) (lf 8855446076609906966728) (lf 3391797) (lf 17046683755)) (node (lf 1925307) (lf 140202833862863) (lf 125353990062096) (lf 1925307)) (node (lf 12684992669) (lf 136904835915945) (lf 16644333688) (lf 12684992669))) (node (node (lf 1220629) (lf 1695949) (lf 1711436585126035516) (lf 136352864600136)) (node (lf 99517413531813) (lf 53332287348821) (lf 3424597) (lf 99517413531813)) (node (lf 16040452239) (lf 12986944727638820388896) (lf 116558702215196) (lf 16040452239)) (node (lf 140200551833775) (lf 1941613) (lf 15771959336) (lf 140200551833775)))) (node (node (node (lf 1335431) (lf 1614019) (lf 140203773255855) (lf 12214362166)) (node (lf 10738630792) (lf 14966989007) (lf 17249067233) (lf 138552827412566)) (node (lf 8486285992611741450374) (lf 68725718556701) (lf 3506545) (lf 8486285992611741450374)) (node (lf 1387141674337476644) (lf 127558852591782) (lf 138549069316126) (lf 1387141674337476644))) (node (node (lf 13356032135) (lf 47833655336967) (lf 2072825) (lf 14227767363)) (node (lf 1318945) (lf 123709085573321) (lf 3514795) (lf 139653278580836)) (node (lf 128104984289417) (lf 9298154428528259072156) (lf 86871082516496) (lf 128104984289417)) (node (lf 12819325083) (lf 66528037642313) (lf 15033172003) (lf 12819325083))) (node (node (lf 9887797121270329483268) (lf 99135754527527676485877768) (lf 1040439) (lf 16644595832)) (node (lf 1843361) (lf 1531274456747122756) (lf 3522869) (lf 139654083887216)) (node (lf 15906250925) (lf 140202699579551) (lf 136349106503696) (lf 15906250925)) (node (lf 9298010295745849426076) (lf 136904835899593) (lf 17046986878) (lf 9298010295745849426076))) (node (node (lf 10537312403) (lf 1695939) (lf 1720444884026638398) (lf 123159530176596)) (node (lf 99517413499013) (lf 66526963769431) (lf 3318163) (lf 99517413499013)) (node (lf 62125695639569) (lf 1153045214564941984) (lf 126454307012636) (lf 62125695639569)) (node (lf 17248542909) (lf 68726792429645) (lf 139649252048936) (lf 17248542909)))) (node (node (node (lf 873787397950718084) (lf 117111747322053) (lf 1974385) (lf 117659958689846)) (node (lf 981886983952629915) (lf 16040714439) (lf 17249050849) (lf 15033262176)) (node (lf 26940786647049) (lf 139103053766869) (lf 3449251) (lf 26940786647049)) (node (lf 103366241058964) (lf 66527500755045) (lf 12080021539) (lf 103366241058964))) (node (node (lf 40134926016521) (lf 118210990497927) (lf 2072805) (lf 15033172035)) (node (lf 53328528777233) (lf 123709085556937) (lf 3490077) (lf 138553901154406)) (node (lf 1044931881915941000) (lf 53332690001951) (lf 98965710602256) (lf 1044931881915941000)) (node (lf 68723570810925) (lf 132506789404901) (lf 15435874339) (lf 68723570810925))) (node (node (lf 1187857) (lf 128106595147913) (lf 2039929) (lf 17047249022)) (node (lf 319523) (lf 12544200349672429617172) (lf 3424585) (lf 319523)) (node (lf 15906218125) (lf 1843297) (lf 10469269532) (lf 15906218125)) (node (lf 17114325179) (lf 132506789159081) (lf 13087604776) (lf 17114325179))) (node (node (lf 12147990677) (lf 1925339) (lf 140203773386943) (lf 15772319828)) (node (lf 8412526040113556504708) (lf 66526426865737) (lf 3490145) (lf 8412526040113556504708)) (node (lf 11879686313) (lf 1603340847951945796) (lf 136349911810076) (lf 11879686313)) (node (lf 12685025441) (lf 139104396091565) (lf 109963242962996) (lf 12685025441)))) (node (node (node (lf 11074117765) (lf 125908377247941) (lf 13577312605488242360368) (lf 12214689846)) (node (lf 85837127663781805736280084) (lf 53331750412361) (lf 17248952545) (lf 138553498501216)) (node (lf 89464347790445215167578120) (lf 139103322218709) (lf 3391869) (lf 89464347790445215167578120)) (node (lf 1499302) (lf 66527500755017) (lf 1335363) (lf 1499302))) (node (node (lf 9731907717) (lf 7896134315035445444742) (lf 1876149) (lf 15435874371)) (node (lf 15100813471) (lf 132505178579089) (lf 3506473) (lf 16643981419)) (node (lf 1925293) (lf 140202833862875) (lf 109960827043856) (lf 1925293)) (node (lf 16980091067) (lf 136905372803303) (lf 1925283) (lf 16980091067))) (node (node (lf 7674638256168252850316) (lf 1044945627757707400) (lf 2072701) (lf 125357748158536)) (node (lf 29140078370853) (lf 1818839) (lf 3244363) (lf 29140078370853)) (node (lf 12819226791) (lf 106389051217826615441096736) (lf 100066027552796) (lf 12819226791)) (node (lf 12819226783) (lf 8855486620552901755048) (lf 123156577386536) (lf 12819226783))) (node (node (lf 14295670933) (lf 15906513101) (lf 1153061708313116862) (lf 139652204838996)) (node (lf 56628540153895) (lf 122060556427418) (lf 3424613) (lf 56628540153895)) (node (lf 16174686377) (lf 13134568226422339960868) (lf 100066161770526) (lf 16174686377)) (node (lf 140750240579760) (lf 69826572574823) (lf 125356405981236) (lf 140750240579760))))) (node (node (node (node (lf 1335429) (lf 1597507) (lf 140203907735727) (lf 136351522422836)) (node (lf 1310868) (lf 14832738445) (lf 141304358969569) (lf 15772336214)) (node (lf 127005875364007) (lf 53332555767837) (lf 3441009) (lf 127005875364007)) (node (lf 33538930286613) (lf 128108608413863) (lf 125354929586206) (lf 33538930286613))) (node (node (lf 13355786375) (lf 1630279) (lf 9445818464107209818288) (lf 139650191573046)) (node (lf 1302559) (lf 53331750363153) (lf 3350935) (lf 131956697071716)) (node (lf 128104984289447) (lf 139103053717709) (lf 3539325) (lf 128104984289447)) (node (lf 66524279119913) (lf 66527500738633) (lf 14228414548) (lf 66524279119913))) (node (node (lf 13490266249) (lf 99135164195684672269221896) (lf 991287) (lf 16107044931)) (node (lf 15100813469) (lf 8265082710607389065360) (lf 3424565) (lf 17047576702)) (node (lf 1053944579064430754) (lf 140202833862815) (lf 126453501706256) (lf 1053944579064430754)) (node (lf 16980091053) (lf 128108608430249) (lf 16912449571) (lf 16980091053))) (node (node (lf 46732801122323) (lf 1679555) (lf 1711436585126035516) (lf 138551887888456)) (node (lf 125905692598437) (lf 48934106603593) (lf 3473749) (lf 125905692598437)) (node (lf 1450033) (lf 123710025212113) (lf 117658213859356) (lf 1450033)) (node (lf 140200551833759) (lf 68727060930661) (lf 131952670539816) (lf 140200551833759)))) (node (node (node (lf 1597575) (lf 1630403) (lf 8855513644349823500462) (lf 13087719478)) (node (lf 50029859676187) (lf 16040730831) (lf 17249050873) (lf 139652339056726)) (node (lf 8486322024707295297670) (lf 123709890978005) (lf 3539313) (lf 8486322024707295297670)) (node (lf 1387141674337476628) (lf 130857387475110) (lf 139648580960286) (lf 1387141674337476628))) (node (node (lf 891803995215036551) (lf 118211393167559) (lf 2040037) (lf 14228676692)) (node (lf 18144022470673) (lf 132505178595529) (lf 3547567) (lf 15772467302)) (node (lf 792726454291169416) (lf 1826911) (lf 9663963152) (lf 792726454291169416)) (node (lf 104466222637210) (lf 66528037642281) (lf 15033720928) (lf 104466222637210))) (node (node (lf 112710479126669) (lf 99135754527527676485861384) (lf 843863) (lf 16912449603)) (node (lf 15100813457) (lf 1531274456747122708) (lf 3350935) (lf 138555109113976)) (node (lf 11611185293) (lf 8265145767599913156766) (lf 138548129792016) (lf 11611185293)) (node (lf 1564735) (lf 136904835899561) (lf 98967321215016) (lf 1564735))) (node (node (lf 12147925139) (lf 1794255) (lf 141304358887647) (lf 125358553464916)) (node (lf 125906229502117) (lf 66526426882121) (lf 3408225) (lf 125906229502117)) (node (lf 11879702697) (lf 1153045214564843680) (lf 10469859356) (lf 11879702697)) (node (lf 12819243169) (lf 139104396091621) (lf 100067638165556) (lf 12819243169)))) (node (node (node (lf 10000343173) (lf 125907840344261) (lf 62129722499121) (lf 123157516910646)) (node (lf 981886983952621714) (lf 16040845519) (lf 141303956250849) (lf 15772418144)) (node (lf 31339370061833) (lf 121510733455517) (lf 3473785) (lf 31339370061833)) (node (lf 1499191) (lf 57731273498697) (lf 12080930868) (lf 1499191))) (node (node (lf 9731907719) (lf 127007083520135) (lf 2072789) (lf 15033983072)) (node (lf 10805829789) (lf 132505178579145) (lf 3522845) (lf 139653412798566)) (node (lf 10994736881380318609442) (lf 53332689936415) (lf 100065222246416) (lf 10994736881380318609442)) (node (lf 68723570810909) (lf 136904835916005) (lf 15436374118) (lf 68723570810909))) (node (node (lf 82209907429036952849055752) (lf 128107132035209) (lf 1693419987324829752) (lf 116561655005256)) (node (lf 1351843) (lf 120960574849172) (lf 3457353) (lf 1351843)) (node (lf 11879702695) (lf 53332555800609) (lf 10940022812) (lf 11879702695)) (node (lf 12819292335) (lf 136904835670185) (lf 109962437656616) (lf 12819292335))) (node (node (lf 14295474325) (lf 1053962173398220994) (lf 140754603065566) (lf 131955623329876)) (node (lf 1368103) (lf 66526963769417) (lf 3514795) (lf 1368103)) (node (lf 97318390276241) (lf 1603340847951945764) (lf 138548935098396) (lf 97318390276241)) (node (lf 17248526513) (lf 132507057627309) (lf 116560312827956) (lf 17248526513)))) (node (node (node (lf 13221601413) (lf 117111747289221) (lf 13577312604388730732592) (lf 15772074038)) (node (lf 85837127663781805736230924) (lf 62127843434569) (lf 9482770506747171700960) (lf 139653010145376)) (node (lf 89464347826474012186542088) (lf 123709890928797) (lf 3416479) (lf 89464347826474012186542088)) (node (lf 12752183462) (lf 66527500754985) (lf 1597603) (lf 12752183462))) (node (node (lf 11342520453) (lf 8486430125394151096454) (lf 1745077) (lf 15436636262)) (node (lf 10805813393) (lf 132506252353737) (lf 3522857) (lf 16644923512)) (node (lf 1433763) (lf 123710025162959) (lf 116557896908816) (lf 1433763)) (node (lf 103916399665309) (lf 132506789404873) (lf 16107044899) (lf 103916399665309))) (node (node (lf 7674638256168252833928) (lf 1044949476249747592) (lf 208915598770268) (lf 126457259802696)) (node (lf 55528894308389) (lf 1761478) (lf 3293515) (lf 55528894308389)) (node (lf 11745419407) (lf 12986944728738600517664) (lf 10469531676) (lf 11745419407)) (node (lf 17114325167) (lf 909419) (lf 125355600674856) (lf 17114325167))) (node (node (lf 117108525670533) (lf 14832738501) (lf 140203706269886) (lf 123159664394326)) (node (lf 100617059377319) (lf 1810525) (lf 3457381) (lf 100617059377319)) (node (lf 16174686353) (lf 1062977070777794724) (lf 10603749406) (lf 16174686353)) (node (lf 140750240579744) (lf 62129856897103) (lf 126455917625396) (lf 140750240579744))))) (node (node (node (node (lf 1597573) (lf 565315) (lf 140203773452495) (lf 138550545711156)) (node (lf 1212552) (lf 15906480269) (lf 17249067257) (lf 131955757547606)) (node (lf 127005875298439) (lf 68725987057693) (lf 3457393) (lf 127005875298439)) (node (lf 31339638464533) (lf 130857454854342) (lf 131951999451166) (lf 31339638464533))) (node (node (lf 11208351879) (lf 47834058006599) (lf 9445818464106941382832) (lf 13422362691)) (node (lf 122608365609119) (lf 62127843385361) (lf 3416479) (lf 136354743648356)) (node (lf 128104447402121) (lf 121510330736797) (lf 3408255) (lf 128104447402121)) (node (lf 12819341499) (lf 66527500738601) (lf 14362001443) (lf 12819341499))) (node (node (lf 7379454313395251101828) (lf 99135754491495030974873608) (lf 1040487) (lf 16107724912)) (node (lf 1319057) (lf 8855378520966094717072) (lf 3473717) (lf 136355548954736)) (node (lf 11879686309) (lf 140202699612375) (lf 15771762704) (lf 11879686309)) (node (lf 16980091037) (lf 136905372803301) (lf 16912769148) (lf 16980091037))) (node (node (lf 46732801187861) (lf 1794253) (lf 1153060608667254972) (lf 139651399532616)) (node (lf 99517145063557) (lf 66526426882133) (lf 3490133) (lf 99517145063557)) (node (lf 62125695688745) (lf 141302345490653) (lf 123155772080156) (lf 62125695688745)) (node (lf 9371806279240076607646) (lf 68727060930637) (lf 136350717116456) (lf 9371806279240076607646)))) (node (node (node (lf 1335443) (lf 1613893) (lf 9372026984762365821102) (lf 109963377180726)) (node (lf 837756402579759250) (lf 14027448463) (lf 141304224686305) (lf 125359358771296)) (node (lf 1384489) (lf 139103322218715) (lf 3408249) (lf 1384489)) (node (lf 1387139475112755220) (lf 1908841) (lf 11274616867) (lf 1387139475112755220))) (node (node (lf 1122313) (lf 127007486189767) (lf 2040021) (lf 14362001475)) (node (lf 53328528793629) (lf 132506252353743) (lf 3326221) (lf 131956831289446)) (node (lf 1044928033423917192) (lf 53332690034719) (lf 10939924496) (lf 1044928033423917192)) (node (lf 1548349) (lf 62129453998121) (lf 15301640227) (lf 1548349))) (node (node (lf 112711552868493) (lf 128106595147973) (lf 843831) (lf 16913031292)) (node (lf 1335331) (lf 1531272257522401300) (lf 3547567) (lf 139654620758136)) (node (lf 12684992653) (lf 9371954918371161129118) (lf 139647641436176) (lf 12684992653)) (node (lf 12819325111) (lf 136905372803273) (lf 100066832859176) (lf 12819325111))) (node (node (lf 14295408787) (lf 1925327) (lf 141304358887615) (lf 126458065109076)) (node (lf 125906229436549) (lf 53332287332425) (lf 3440993) (lf 125906229436549)) (node (lf 11879702673) (lf 1153045214430625952) (lf 15771861020) (lf 11879702673)) (node (lf 17248542897) (lf 132507057823917) (lf 12080144436) (lf 17248542897)))) (node (node (node (lf 11074084997) (lf 112713432342661) (lf 13577312605488510992464) (lf 125356540198966)) (node (lf 1286173) (lf 16040714383) (lf 17249018097) (lf 131956428636256)) (node (lf 57728186064937) (lf 139103053766813) (lf 3506553) (lf 57728186064937)) (node (lf 12752183462) (lf 57731273498665) (lf 12214255651) (lf 12752183462))) (node (node (lf 11342520455) (lf 127008023109831) (lf 2072757) (lf 15301640259)) (node (lf 10805829789) (lf 132506252353741) (lf 3408169) (lf 16107044971)) (node (lf 1433773) (lf 69825498701855) (lf 9664225296) (lf 1433773)) (node (lf 12685107381) (lf 128108608659657) (lf 1925155) (lf 12685107381))) (node (node (lf 6493974569610265067656) (lf 1044949476249747652) (lf 17249018089) (lf 117661166649416)) (node (lf 1368227) (lf 1761367) (lf 3490121) (lf 1368227)) (node (lf 12819243183) (lf 53332287299617) (lf 92369446043676) (lf 12819243183)) (node (lf 12819292319) (lf 9150666052579048063176) (lf 116559507521576) (lf 12819292319))) (node (node (lf 12147925125) (lf 14027432133) (lf 140754603065534) (lf 136353669906516)) (node (lf 30239724216359) (lf 14967087323) (lf 3539297) (lf 30239724216359)) (node (lf 11879686289) (lf 1603338648727093284) (lf 139648446742556) (lf 11879686289)) (node (lf 17248526497) (lf 8855504637150434525356) (lf 117659824472116) (lf 17248526497)))) (node (node (node (lf 13221666949) (lf 8412634141899923931268) (lf 132507192074417) (lf 131953610063926)) (node (lf 88521223397525) (lf 62128917192783) (lf 3227907) (lf 126459138850916)) (node (lf 89464347826477860678582280) (lf 139103322218701) (lf 3441021) (lf 89464347826477860678582280)) (node (lf 31339772813353) (lf 66528037642341) (lf 13422362659) (lf 31339772813353))) (node (node (lf 13490004101) (lf 8486466157489704943750) (lf 1040505) (lf 1925187)) (node (lf 1319069) (lf 123709085524113) (lf 3244331) (lf 16912449643)) (node (lf 1532079) (lf 140202833862871) (lf 117657408552976) (lf 1532079)) (node (lf 12685058221) (lf 132506789404841) (lf 16107462768) (lf 12685058221))) (node (node (lf 10403094675) (lf 1044949476249731208) (lf 208915598770236) (lf 15772221512)) (node (lf 55528894341157) (lf 14899929286) (lf 3342667) (lf 55528894341157)) (node (lf 16040452263) (lf 12986944728738600452128) (lf 13087506460) (lf 16040452263)) (node (lf 17114325151) (lf 1941739) (lf 126455112319016) (lf 17114325151))) (node (node (lf 7822230220957683957892) (lf 15906480325) (lf 141304359002353) (lf 125358687682646)) (node (lf 127005338443943) (lf 68725987057755) (lf 3506533) (lf 127005338443943)) (node (lf 8855234388183685070992) (lf 1892455) (lf 109961766567966) (lf 8855234388183685070992)) (node (lf 1153025970829394080) (lf 62129856897071) (lf 12080472116) (lf 1153025970829394080))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4e17a82f10ca9 0x1b5633482eb0cd5 0x1b5417882e70cf9 0xd401d80128dab) (w 0x12a428f845c8daf 0xdec36dc4fb0db3 0x1b761f282110742 0x1b7e0e981dd0289)) (q (w 0x1b8601c803f0025 0xb62371c51d09f1 0x147428d46e58692 0x1174374c4ed0dcf) (w 0x27c02f808e8dd7 0xd0c19d8274811f 0x1bb617282cc813f 0x1bbe03680770025))) (q (q (w 0x1bc619e822d05bd 0x1174379c6e70a05 0x10dc36646f5882e 0x126434d46f78862) (w 0x76c0a246f9891a 0x2e404441d183a2 0x121c24686d08df7 0x1bfe28984c48dfb)) (q (w 0xb2380c34b05b5 0x1204367402d8466 0x11da381c6fd0d9a 0x1c1e0ec87058802) (w 0x183c384c3d508b1 0x662385c5cf0c42 0x147427041e583ca 0xe2a387c4ed0e1b)))) (q (q (q (w 0x13d427947118206 0xb72389c35f09e7 0x144c27147158462 0x1c661a082da8e2f) (w 0x22437d80bf0aa1 0x1c761e784588e37 0x1c7e2ac807b0ac5 0xb52390c1730289)) (q (w 0xaf41b742138426 0x10c421586068e47 0x17b403d86108e4b 0x181403d86768e4f) (w 0x1cae21a86768e53 0x1c542fe472d8856 0x13ac26e472f8bee 0x130609a82610982))) (q (q (w 0x17ca26ec1010335 0x7ea275c6630862 0x8cc009473182f6 0x2e40ef82008e67) (w 0x1cde11982dc8e6b 0x17d239cc4490d9d 0x1c7e38f807300ea 0x1cee12d827704b9)) (q (w 0x130a39ec1470289 0x192c009473f8a3a 0xfc423347418b86 0x13d426447438652) (w 0x1d160c784c989ce 0x14242724747859e 0x1c3c1b1474989fa 0x1d3607e819c8e97))))) (q (q (q (q (w 0xb4a0f0c1e10289 0x13d4273474f8e96 0x1d4e06585f88ea3 0x19aa399c20d0e65) (w 0x5ec09947558196 0x144628985108eaf 0x10423acc2fd06dd 0x40c0cd475b8526)) (q (w 0x11e40b0840c8ebb 0xaac159809f08ea 0x1d860bd82008ebf 0x1d8e05f80730115) (w 0x16623b2c3070139 0x4c23b3c0d70336 0x80a3b4c3d302f6 0x147a3b5c0bf038e))) (q (q (w 0x144c28f46ff8dfe 0x1bfe37f84608edb 0x84a3b7c30708c1 0x2cc1af4771864e) (w 0x40c22586128ee7 0x1dde02180888eeb 0x176406e83a306e9 0x147c25484fb0eea)) (q (w 0x1a3434383e508ba 0xc0c22c8487092e 0x1a2c2fb86690cfe 0x10ac218842f085a) (w 0x19a23bac3850462 0x1de632b82ef085e 0x1dee33282ef0cf1 0x1df62f982ef0be9)))) (q (q (q (w 0x1dfe30782ef0c21 0x19b424b83e50ce9 0x1e06230845f0606 0x19b43c1c0dd0315) (w 0xbbc3c1865a8f0b 0x147c25484c50f0a 0x10ac3bd842d0f02 0xdd2262c4310efa)) (q (w 0x12a628f84a909f6 0x19841f283a308ba 0xc0c32d80dd092e 0x1ac009478185de) (w 0x1e1e042878580e2 0x1e2e2b18789817e 0x35c26281b50f02 0x1df4215877b085a))) (q (q (w 0x121c33d44c58862 0xbbc24386668f03 0x6d404e478d8f02 0x1242b084b3015e) (w 0x148c02d806b0956 0x11741618013008e 0xf941338063002a 0x15fc1a780850112)) (q (w 0x7c40f7866100a2 0xc0c32d849703ae 0xd7a024c35305de 0x158c05783070dd6) (w 0xf9400a801300d6 0x160404280890546 0x125c0eb81f10cea 0xcb402486550cda)))))) (q (q (q (q (q (w 0x1dfc082819905b6 0x1dec3be84c5033e 0x35c2158431085a 0x10bc3c68469021e) (w 0x1de411b802b041a 0xbbc2eb40498eea 0x112c3c6409d8baa 0x10bc04e81030efe)) (q (w 0xe1422c87750092 0x130c28e84b68093 0x12ae038808a8587 0x224042806b0dc1) (w 0x116422487808967 0x10bc1c2804905c6 0xc1c37f818a8093 0x144c26944c3836a))) (q (q (w 0x92c3bac4ef098b 0x12e23bcc3610497 0xd6225cc5050a26 0x146c230477b8dd6) (w 0x1ba4230477d894e 0x13423c7c3630f1b 0x90c3c8c4e10a3a 0x1e5606e83768f27)) (q (w 0xb2a251c4a50945 0x462252c4a709c2 0xb323cbc3a301ba 0xdda3ccc30500ce) (w 0x7f23cdc0dd0752 0x1c3c1ae479d839e 0x185c1f2861e8f3f 0x1e363c6835c8f43)))) (q (q (q (w 0x12ec26bc4f509ad 0x8040e181d08977 0x183a3d1c0b70406 0x84416547a58462) (w 0x1ea638b851e8f4f 0x127e250849f0001 0x912250c6ff0319 0x1182122c2d30f22)) (q (w 0xf9433047ab835e 0x8442fd47ad8cb6 0x84430747af8be6 0x12b425e47b18c2e) (w 0xf9424b8602897b 0x1e6c2f247b38bf6 0x12b426547b58cc2 0x138c3d086d8895b))) (q (q (w 0x90a271c2cd092e 0xe8415184a709a2 0x125c22e86030a36 0xc0c2f987b30f5e) (w 0x8443c982d2894f 0x1b2c35583a10546 0xa8c12146d98cce 0x125c24386d88f27)) (q (w 0x4d625f81348db3 0x117425fc7a90599 0x1ede1d486a48f67 0x51226dc4db04c1) (w 0x1b9c26847b9836e 0xf94108824308ba 0x15c42b083a10546 0x5123ddc3030ad2))))) (q (q (q (q (w 0x141a0dec1c9037a 0x1efe27887bd8a12 0xe841b187750485 0x90a3bac2a30422) (w 0x12da3e0c2110742 0x142426a47c38dc6 0x1f163c882ce89ab 0x1f1e15182a90a75)) (q (w 0x156a3e4c1d908ed 0xea408e47cb860a 0x5dc02d47cd81ba 0x1a2c22486fc8f9f) (w 0x1f4e22486d08fa3 0x10ac3e847d58d16 0xc142ba47d188b2 0xbc0318785048a))) (q (q (w 0x1b2404480850546 0x1aa4108849703e2 0x10ac21686790cca 0x89406b84590332) (w 0x1241c2802b041a 0xe1411887d08faf 0x1a2a3e8c42f0fae 0x1d2c3cc47d78892)) (q (w 0x1f6622886228e97 0x188a3edc38508b1 0x1bf421587dd8896 0x1a2a37ec7db0fa2) (w 0x2d404247d188a2 0x19c25040b58f0a 0x112c3464785836a 0x112c33d47df88a2)))) (q (q (q (w 0x112c36c47e1885e 0x89424b87bb00ce 0xac05a8303085a 0x2d63f080d7041a) (w 0x22c2a780410bd5 0x1b7405f80b101ba 0x19c36587bb0eea 0x199c36c849700c6)) (q (w 0xc0c21686ab0b1a 0x2d4112844b0db3 0x1243ef82310fc2 0xa8c3d240b58dfa) (w 0x13b422483590c26 0x187c22e851b0a3a 0xc0c19b84970f42 0x2e403180848eeb))) (q (q (w 0x1844181842d09c6 0x18943ba857b085e 0x1bf402480b50c22 0x66205ac42f085a) (w 0x1bfc0c844e383ae 0x18c2bb81b50eeb 0x1b640f880850966 0x19ec181820d044a)) (q (w 0x1aac06e8199085e 0x21236cc5eb085a 0xc1c3c547df817e 0x2bc3c6478b8606) (w 0x7c43c347e1836a 0x11242b247878ac6 0x1e2424b87bb0462 0x6643c587e10f0e))))))) (q (q (q (q (q (q (w 0x10bc216820d044a 0x117236cc6d9066e 0x19c3ba478787ca 0xc0c3c48551036a) (w 0x16042bc858501ba 0x2d408184e30db2 0x83406b842d085e 0x2d637e80490056)) (q (w 0x117a36cc2db0d09 0x2d23bac3e90366 0x129c2fd40b5890e 0x129e2188225085a) (w 0x129c3c4c42f0be9 0x1bf402482310862 0x11243044049816a 0x2d42fb8487094f))) (q (q (w 0x6fc3dc40498092 0x1262188048816b 0xa8c1f283070ef5 0x19ec33a85630662) (w 0x1bf633486550cda 0x1f6a3c5c4a70bed 0x37436e40498092 0x1eee224867a8f73)) (q (w 0xc2c3c247db8cd2 0x1f8e3d484608f0b 0x6d4033830b0dda 0x109c13d84228fcb) (w 0xdec0c1845e884f 0x14228dc4f90a36 0x5bc05a415d82ba 0x1b7a3f3c20103fa)))) (q (q (q (w 0x1fa60fe820302ee 0xe2a3f5c30b0599 0x5240bf47ed876a 0x1fbe10081fd02b2) (w 0x13ea3c8c7910499 0xdec22f876d8eda 0x80406281ca8fe3 0x1fd619c82d88fe7)) (q (w 0x1fde21283830851 0x1fe60ec833f08f1 0x1fee0dc81c30289 0x11821a2c34508f1) (w 0x17da25fc30b097e 0x66a3fcc4990ff2 0xa4c20747fd8056 0x141628985048fff))) (q (q (w 0x222400c15b0215 0x1ff440048038046 0x200616e819b0332 0x22404380c100fd) (w 0x42c00480030046 0x20160cd819902b6 0x201e289851f08c5 0x1162404c1710401)) (q (w 0x6d40c8480b8932 0x7543fd480d80ce 0x1e72407c2010406 0x5e40b881450ff6) (w 0xacc1b7479d901e 0x1ea42314811863e 0x205628984fa9027 0x205e32f83cf0d71))))) (q (q (q (q (w 0x74240cc74906e5 0x206e0fe820302f2 0x111c2f687f90c11 0x10c43fcc44f089a) (w 0x15544008564903b 0x1d9c400481f8ab6 0xabc19e836c9043 0x183430e82751047)) (q (w 0x1e7430948259042 0xdba413c5a90d0a 0xdaa414c2b70642 0x20a441283390622) (w 0x2034226881f104e 0x1e6c27e8509098e 0x32c087821101ba 0xa643ac481f833e))) (q (q (w 0x11dc20f82008eb3 0x111c355882583b2 0xf6c065881f0c2e 0x207e0cf810f0482) (w 0x2004413c44d0d15 0x67c08786230b8e 0x10b4215881d103e 0x20943ed481d8932)) (q (w 0x17d40cf86111002 0x9041ed881d0b4a 0x10b4065880b021e 0x1f6e24c8431085e) (w 0x183c400844d0cad 0xf3c27585a1033e 0x1a1a40fc453021e 0x67c30f8801089a)))) (q (q (q (w 0x43c40f85bf0c06 0xfc25548018862 0x18940cf8608903f 0x1c940cf86229053) (w 0x67c2fd482b8856 0x111c414482d8c2e 0x1ddc0bf815908ee 0x8040fe81490332)) (q (w 0x126421880cb021e 0x6d4231482f8826 0x144c190851f0ab6 0xdbc27d809f05fa) (w 0x3743af837506da 0x113c2f6860d0c3a 0x20b41f284471052 0x1264218842d1056))) (q (q (w 0xc2c403409f8826 0xdd42bb84fb036a 0x194c2e580dd0966 0x12ce1f284470c12) (w 0x1aac3afc4490cfd 0x20840ec88270966 0x32c087809f032a 0x20bc218842d0856)) (q (w 0x18440ec867a813f 0x27c2fa819f088e 0x200420983db105e 0x10b421784310fb6) (w 0x27e087880b071e 0x1ad2259c3e508bd 0x76434087db8892 0x17f40cf86191042)))))) (q (q (q (q (q (w 0x1862403c10f0862 0x10c40cc85fd033e 0x27e04f8807900e 0x3d41fc82250719) (w 0xa9c08d8419048e 0x1d6420e411b8066 0x144c281851f08ba 0x13e43acc4fb0a3a)) (q (w 0x187c3d887a106f6 0x20b40cf80dd0c22 0xcfc22885f6904f 0xb9427282ca905f) (w 0xb6428385f70a12 0xbf41fc83810832 0x20bc1c7836b08ea 0x106422588288833))) (q (q (w 0xb942fb44198bda 0x144c27d83728a0f 0xf9422e851f09f7 0x106414c836f05fa) (w 0x180c27587af07ca 0x20ac41688270bea 0xeec1c780cb08a6 0x10bc22c83c1076a)) (q (w 0x65a20cc4990862 0xe0e0ec84770706 0x144e10883e50fe1 0x132e26784cb0321) (w 0x66420c47f18a4a 0x20be0bb880e904f 0x46c406854f0aee 0x12dc2688503098e)))) (q (q (q (w 0x13e427e851d0a12 0x8441f2814506f6 0x1aac2e586c501ba 0x46e365867b0cce) (w 0xf9428d875906f5 0x51227cc0dd0422 0x13e4351451b905e 0x131c40647598d72)) (q (w 0x20c626482d0905f 0x20bc28484fd0f69 0x37410884f90ae2 0xe140cd47b5821e) (w 0x1f942b4438585ba 0x1a8c32d867f0a36 0x1d6428d87b48fcb 0x1d6422486568eb3))) (q (q (w 0x112433447598fca 0x13e42d047598eb2 0x13e62d885a50b7e 0x66c0118015008d) (w 0x1d643dac089010a 0x32c087811b09f2 0xe3c3ea81d5039e 0x10ac1e083b50776)) (q (w 0xe144138383085e 0x1e2c24c84590832 0x10c420c8383070a 0x13f208dc49908b2) (w 0x5404244198a12 0xeec22c44f98112 0x1b5a3c5c4950eb3 0x324044808500da))))) (q (q (q (q (w 0x27e08d809e8193 0x93420e850509a5 0x80208dc033054e 0x5e40a244d382aa) (w 0x7f410181cf03aa 0x142427e879a8a0b 0x37410884fd905e 0x1b5e0e781448a13)) (q (w 0x64a3cdc1d9032d 0x18823eac015002e 0x18923f2c6cf0896 0x20ce0d18827887e) (w 0x1b3a41ac43f0ca5 0x112434448378896 0x20ee22386b09073 0x18823f2c48b0fc9))) (q (q (w 0x20fe344883d88a2 0x184a420c0cb0111 0x68c30e48438886 0x55c39e48458d7a) (w 0x1cc3f585728e7b 0x941c5484780c6 0x212e221883c9093 0x1ac4426c44f0c41)) (q (w 0x1174379841c909f 0x20cc04f87e48de7 0xa9c12647e58916 0x21460ac84769067) (w 0xdba429c6df0402 0x128c000427b84f6 0x1bb417287908003 0xadc13a87f50d12)))) (q (q (q (w 0x128e3258299055e 0x5c410081610849 0x1b7c16e83508feb 0x7f4101881b02f2) (w 0x98c14187f5016a 0xdb41b782f70656 0xa0e35382110946 0xb7a251c44d0d61)) (q (w 0xa9c37947f5867e 0xea414186c707ca 0x15cc185845b0d4e 0xecc1c542838cc6) (w 0x215636f88369037 0x1b84012843b0505 0x1ec39486ef0a96 0x324031807300da))) (q (q (w 0x21140658181010a 0xbc04f864b0fca 0xcc12642839082 0x1f9606580848e53) (w 0x2d2413c7f5104d 0x209c421484582e2 0x21043f286ef004a 0xa0c413c1a30c1a)) (q (w 0x1bdc0d186228507 0x65a141c283086e 0x1ed2269c1d509a6 0x1b404480c90dc2) (w 0x192c065810f1087 0xa0c04f80cb010a 0x64c0e7873c90af 0x134c05a81fd0406)))))))) (q (q (q (q (q (q (q (w 0xdaa42cc2830196 0x9c416e832b06a2 0x1b84135820d04ca 0x5140bb80890f6a) (w 0x80c0ec81d7039e 0x2d4039806d03fa 0x10f422d810f10b2 0x1b86065828309a6)) (q (w 0x190e32188430109 0xa0c065810f0dc2 0x1ed622386808dc3 0x66c01188350ddd) (w 0x122c41ac0850112 0x215c14180cb0dc2 0x210e21f867a8dc3 0x66a42bc43f0d89))) (q (q (w 0x21437780890046 0xa0c37084370c9e 0x41c0cd42838196 0x1bbe21886bc8dc3) (w 0x6dc0df81d5028a 0x152a42cc2030402 0x192c363816b0192 0x2164064c4990936)) (q (w 0x2d242cc1650196 0x216e101820103aa 0x216a42cc8590505 0x14fa321c0cb0c86) (w 0x32c41a485d82d6 0x59442c86430916 0x215a321c10f0506 0x2154310483583b2)))) (q (q (q (w 0x80c0df84310d7a 0x1b3a42ac0cb0402 0x190c42a48399072 0xa0c064828302ca) (w 0x782064c643104e 0x57c0cb41e183c6 0x6640ad819a83c7 0x190e19f82da8507)) (q (w 0x11f23e2c7c50491 0x7840cc482787f2 0x21560ec819883c3 0x215e357816b0a89) (w 0x216629e816b0ce9 0x16a242fc1950ecd 0x10c42e148618886 0x32442f85990346))) (q (q (w 0x7140dd81448193 0x11c15c805a90c7 0x42c0a7837f0e5e 0x7540118601028a) (w 0x7a4011827502ba 0xd0419c833d039e 0x13e416d81990336 0x43c22185f70112)) (q (w 0x18042f883530ea6 0x18220a7c0c9034a 0x7f40ec8341887e 0x3240d283530ea6) (w 0x122c1a0414f829e 0x53e06481a5029e 0x11c02782b90f9d 0x42c13a815d0462))))) (q (q (q (q (w 0xce419e814505ba 0x75c0e781d50046 0x13e40cc819b05b6 0x19c3f5472f8112) (w 0x4dc09f81ca8f9f 0x1fae4288862827f 0x1124428c8550d9d 0x1a22433c14f10cb)) (q (w 0x192c06588670e5e 0x53e0a7810f0d7a 0x8040ec80c9094d 0x32c0a7809f02ca) (w 0x201c40e8800894f 0x215a325c4130f16 0x11641e08777089a 0x10541bd472f813e))) (q (q (w 0x13d426884ff049a 0xb3c27084e70a3a 0xb94108857500ce 0x1aa43648665101e) (w 0x15c220ac1650d82 0x1984352880f0a12 0x112433344e18d72 0x13d610081d909cf)) (q (w 0x15a228ec067097d 0x144c35148018a26 0xb9428e8801101e 0x1cbc20a84e109ea) (w 0xe3c216842b0c96 0x6bc088811508b2 0x53c04f81650406 0x7643dd84a70196)))) (q (q (q (w 0x10bc04f81650402 0x53c24c80cb029e 0x11641c28820822b 0x1ddc32b4415832a) (w 0x1a1c0b5853f0a26 0x19fc33481af0c96 0x10b4217868b0406 0x59408881170856)) (q (w 0x126404f8459082a 0x43c0a781150196 0x18140d185ec822b 0x6940cf8620829f) (w 0x17b20a7c14f0347 0x20742f9441588a2 0x11643c583cf0bfa 0x11d2253c0c90932))) (q (q (w 0x144c2f944e18702 0x180c0b585330eee 0x10bc41685f5094e 0x80c0d7882b085a) (w 0x59408881170932 0x53c1a9809f0ea6 0x1842253c0c9022a 0x183c40e84f5885e)) (q (w 0x11643c583cf0c32 0x3240a7819f0932 0x10b4289882c8c97 0x183c0d7814f1056) (w 0x80c08b81110eee 0x14d4065849902ca 0x27c325861f02d6 0x67c08a80c9029e)))))) (q (q (q (q (q (w 0x3240a784f5094e 0x27e253819f022a 0x27c2ca819f0ecd 0x110c39c409f8192) (w 0x216c42285048193 0x6fc0bc8202822b 0x199410886a8822f 0x6c0a680f0829f)) (q (w 0x129e0ee84788037 0x6a013c02702b9 0xf84208401b81aa 0x8fe106823e82bb) (w 0x8f2206c3e10819 0x83411d423d841a 0x88e10582228477 0x88210fc20b043d))) (q (q (w 0x35c08442218416 0x43606b810c8213 0x103a085c0d70215 0xf7c1fb440f87c2) (w 0x3c606a80f087ef 0x1d6a079c0d501e5 0x35439e441187c2 0x1cbe1f087fe8c97)) (q (w 0x144a38ec4950e39 0xc1c3f045138742 0x46e0b5811a8e7b 0x146a0fac1f50fd5) (w 0x65441040c38186 0x98626f82608a37 0x12c225ac4cf0969 0x133425744b1899e)))) (q (q (q (w 0x9ae1358012895f 0x4a105c20b0025 0x81400944cd8c82 0x8361068012840b) (w 0x4a132c2650025 0x174c009427184e2 0x137e31c8012899f 0x4a2e9c6290025)) (q (w 0x193c00946298c5a 0x18e632980128c5b 0x4a320c6470025 0x183400946318c62) (w 0x18f631e80128c1b 0x4a31ac6350025 0x14e400945f18be2 0x4e2af80128a73))) (q (q (w 0x9d2008c01104e9 0x1c13a455f8b3a 0x360068274800f 0x133213ac5bb0abd) (w 0x166c10244cd8b72 0x133e2c884ce840b 0x174a26fc5b109bd 0x1694314455f8b42)) (q (w 0x16c62e3862c8b3b 0x19022e9c5cb0c71 0x16a431846298b7e 0x18362cc860c8c5b) (w 0x18d2318c5b50c79 0x16542f846358b5a 0x14be29785388be3 0x46a009c5550025))))) (q (q (q (q (w 0x7a40fa411b875e 0x14e6244882483eb 0xdea31cc0dd031d 0x1cfc3c1463d81ba) (w 0x3400887408c83 0x62a323c6bd000e 0x117c292864f895a 0x199a329c0dd07ca)) (q (w 0x11e23adc6ab0422 0x8023ddc34b03be 0x7d643181f503ba 0x7f40b781770dad) (w 0x75410046d78406 0x1b5c431816f0fc3 0x7d60fa81fc8fd7 0x6e0c9801b0145))) (q (q (w 0x9323ffc6e306e9 0xcb417048018546 0x5dc0b78144900f 0xa7c1508260903b) (w 0x34c0688118853f 0x209627185889043 0xe8c353482b8c42 0x77c2bd4845875a)) (q (w 0x7642c648578c4a 0xb322c6c85703ae 0x216e27688578e1a 0xd1c323486786ba) (w 0x21ae24087ba90d3 0x11e2436c22d0dc9 0xdd42d7486f8902 0xf941b9487181a2)))) (q (q (q (w 0x21ce10386370c9a 0x87a43ac3e50ffd 0xb2a00ec281003a 0x8c416c4281840e) (w 0x21e623f847490ef 0x162a43dc47f08f1 0x1b2a43ec6d10696 0x1b4243fc4810922)) (q (w 0x21fe43f86c90912 0xe1a440c40108f5 0xd2c2bd48838462 0x3426f48858c4a) (w 0x14d2443c0070022 0x832444c61f02fa 0x34316488b8022 0x22363428011000e))) (q (q (w 0x472125c24b06c5 0x1b7c23c488f81ea 0x1b7c23b48918912 0x472449c48902f2) (w 0x3ee07d83770f86 0x224c1de8401084d 0x191a44ac4890802 0x11d2156c2ad056a)) (q (w 0x15f244bc4830802 0x1eda2bec6510696 0x5c40a247b7875e 0xc0c311489982f2) (w 0x227611c82dc9137 0x222a44fc3030949 0x18a2445c22d0466 0x228635c8011001a))))))) (q (q (q (q (q (q (w 0x228e20e87bf06bd 0x229639d822304b5 0x97612e801904ad 0x1032453c22304ad) (w 0x11e423a88a982c2 0x13602680a29157 0x18aa36ec3030db9 0xfac22e48ad8502)) (q (w 0xd1c16c43eb8dce 0xe04149823c915f 0x22ce15183589163 0x116245ac4f30a2d) (w 0x22e61e788b7892e 0x95622c825506dd 0xdb245dc42b0bd1 0xfec37a48bd8556))) (q (q (w 0x22fe22485ea87f7 0x17aa460c44f0b9d 0xa4411f48c38896 0x10c42178804918b) (w 0xf042ef88c10b22 0x17aa460c49908b2 0x10fc2f548c7888e 0x133a465c1d91193)) (q (w 0x214044806d0072 0x233e38a851a919b 0x17ac468c4490bb2 0x234e0d085cf03b2) (w 0x235601f80770115 0x11142e748cd919a 0x233646685cc91af 0x233246cc4510bb1)))) (q (q (q (w 0x234e46085e711a6 0x78246dc4430bb1 0x52446485910bc6 0x23220f0c1fd0402) (w 0x6842e781e10916 0x234c46085e7119a 0x2402341e18196 0x13e4042808900fe)) (q (w 0x52e0a5817e9183 0x119a0fac1d903e9 0x22643f0414b8296 0x233628281bb10c6) (w 0x32c24981f51191 0x16442f1842b0bce 0x68421585e691a7 0x234c2e784370b9a))) (q (q (w 0x23761c2851a91a7 0xb3a3f1c7e30595 0x237e10882e51032 0xdcc27f875105a1) (w 0x238646c85ce86e7 0x1b7a471c4510b9d 0x108e211820107de 0x179a472c4011125)) (q (w 0x107c2e7880b0342 0x2d42e688930332 0x32c44c81d303fa 0x178c2c881710936) (w 0x239e22685d882e3 0x173a474c4470bbd 0x10fc2f348eb8896 0x23be012823c91db))))) (q (q (q (q (w 0x23c616d82dd067a 0x1764405838511d5 0x23ae47688e90892 0x2122479c3e306f9) (w 0x100421148498046 0x17942ef85dd02e2 0x179c1d5839b074a 0x16442f1838f1016)) (q (w 0x122c06581e10baa 0x10b422185e682e3 0x61c371837a8737 0xa9c12688df09a2) (w 0x16442f187e90a62 0xf9410882e50916 0x237c0338556830f 0x11dc20482a78ff6))) (q (q (w 0x108e24585910bc6 0x61c21181dd054d 0x178c2f283db07ca 0x61e2ee85d50b22) (w 0x17340c3853911c5 0x110c2f3880b0862 0x234c2f481e10736 0x5c4420802f0196)) (q (w 0xb620b8c8eb0bd6 0x190c2ec41878512 0x5c647585eb02e2 0x179c464864311b5) (w 0x5c60b885d7085e 0x21a0f0c6e906bd 0x1e32153c19b0046 0xd821cdc307036a)))) (q (q (q (w 0xcdc39e4423916a 0x173c46581988a73 0x1ba621785e70342 0x11da0fac48103e9) (w 0x124446648418902 0x17641e0851a916b 0x11642eb82e3013a 0x1e340c288669197)) (q (w 0x2c429848cd8606 0x14e42ab88cd0186 0x175c2c885e31196 0xcdc0e781d50dd2) (w 0x10ac2f481d70af2 0x7642f581710bb6 0x1ac26740c38332 0x21427c8531006a))) (q (q (w 0x23342ab80b10112 0xcdc37485d70a72 0x10ac2f481d70af2 0x7642f581710bb6) (w 0x30e0cc80c303e2 0x176c06188d10139 0x7642f586e902e2 0xc14433409d8332)) (q (w 0x27447640c380ce 0x2760cc81d90bd6 0x2382241c48308b1 0xe0420648cb813a) (w 0xb6425384750526 0x2336154841c894f 0x1fa4101853102ca 0x1fea468c5910bc6)))))) (q (q (q (q (q (w 0x1c4a429c1c310a6 0xcb4468850b0552 0xe3c20983e5094e 0x178c2c887e90a62) (w 0x14c405888990bca 0x7f43f4820303a6 0x178c380857910a6 0xc0c46180bf0b22)) (q (w 0x11642eb842b0bd2 0x177a285c42d0bba 0x12a389c3bb089e 0xaa4150829f095e) (w 0x17ac253832d06be 0x112c07080df011a 0x13cc0c887650136 0x149429184ad096a))) (q (q (w 0x1c4c2f283e508ca 0xc0c2f085d1015e 0x175c033842d0bba 0x1c04461404b836a) (w 0x142c2ab804b0af2 0x12e21585e908b2 0x232c02584871185 0x2742e781a10bce)) (q (w 0x12e0b885db0dd2 0x8f2046c0730fbd 0x26e16e82db0522 0x27620d87bf06c5) (w 0x37e08b86df03f9 0x235a070c0350111 0x179a0d0c8c910aa 0x12c2e681a10862)))) (q (q (q (w 0xa7e0fb80848097 0xa861c380490711 0x10320f1c16103c5 0x4143cd44af852a) (w 0x142e1f286ea896b 0x7f423d81590ff5 0x2de3d180b703be 0x10a223dc48708f1)) (q (w 0x3343f545e1857a 0xbbc10882d28dd3 0xdd61c883748e27 0x192a3b2c2bd06d9) (w 0x192e10181fd0356 0x1e8e065849906d5 0x11d425383cf1161 0x1942253c48708b2))) (q (q (w 0xb6425387bf8896 0x12aa253c2f90c16 0xf0c11e44ab807a 0xc0c14047eb87aa) (w 0x230e228862e9163 0x1942253c60b094e 0xc2c14048c9890e 0x1326264818c8503)) (q (w 0x129c465c4450c91 0x3a40c944a78c16 0x44003820481d3 0x632469c2af11a3) (w 0x2e404248d780ce 0x237e022808691b7 0x182a469c2b711a5 0x192c0c948e1888a))))) (q (q (q (q (w 0x229e12e88a68c97 0xfc62f082bd07e2 0x19222f0c2070f29 0xdb2471c8e10856) (w 0x12b428048eb8562 0xb7247ac18f11db 0x63247bc2db0522 0x20c610380671062)) (q (w 0x1922372c2370dc9 0x23ee47088f9885e 0x182c3df834905b5 0x113c31d48fd8c5e) (w 0x240616d862e91ff 0x254049805f0fbd 0x256439864480bf 0x7ec216838f083e))) (q (q (w 0x6ac243847708b2 0x10641a7805f0352 0x193431988b109ca 0x294225857c8353) (w 0x18bc31589010352 0x189c38a88fe8353 0x18bc47e81a905de 0x238432484a70c16)) (q (w 0x238c47d862b0c66 0x234a0d4c60b08a2 0x6ac23c457d8c7e 0x234e19f88c28357) (w 0x11ec0d581df00bd 0x182c3df849911a6 0x6a44708649094e 0x6a618c82d480bf)))) (q (q (q (w 0x17840d5c0dd11e9 0x1efe09c80f0894f 0x81c10482ef0f25 0x113c44e863a8f27) (w 0x182a02fc05f0c16 0x17e02f862f08a2 0x119a469c29906b1 0x32c1b5427b84f6)) (q (w 0xc7445648e38926 0x342be48ad85fa 0x23d6065836e8afb 0x2342030c06d00c1) (w 0x18fc2be48d1801a 0x18fc46842af855e 0x18fe0ab84248afb 0x234619c833d0af9))) (q (q (w 0x20c247dc0cb06d9 0x23f62ae8831836a 0x202a480c03f04b1 0x126447d490387aa) (w 0xf341e8809491f7 0x139422c8419071e 0x20c4168809f02e2 0x256326820700ce)) (q (w 0x157404a84310bdd 0xc7c19083670c56 0x25647d82fd0632 0x25604a849911e9) (w 0x19220b8c3bb11fd 0x18ba04ac8e1012a 0xdbc46888ad05ca 0x19c2ae80c106da))))))))) (q (q (q (q (q (q (q (q (w 0x189c2e8809f094e 0x113c31d83c10786 0x21cc31b84ff0ea2 0x10ac21685ef0c56) (w 0x19243058431085e 0x2561c7809511c2 0x129e17e831111f9 0x2384324809508b1)) (q (w 0x19143c588fe812b 0x2384324860b012a 0x25647086490932 0x21ca102c06f0409) (w 0x113c07a863b0fda 0x134425e86e3023e 0x5ac019824709b2 0x19143138537075e))) (q (q (w 0xabc15582b10512 0xa6410382090afa 0x18aa08fc45b013e 0x10bc17d85ef094e) (w 0x17c305811f0862 0x27c04a88e10c92 0x17c215864c80bf 0x230a02fc8e10c92)) (q (w 0x17e305805f11a2 0x23fa08fc3d10c89 0x1264144c4590786 0x174447086490c16) (w 0xa24305405f80be 0x21ca144c8e10c92 0x1344371842d0856 0x17441d78033048e)))) (q (q (q (w 0x192410382090512 0xacc313829911c2 0xae429b82b70c8a 0x192424c809500be) (w 0x10bc315405f91c2 0x17c3198793012b 0x23fa104c4d5071e 0x182c10486270782)) (q (w 0x148422e420988b2 0x10b431b83e50412 0x18cc215864d0606 0x17e217862b00be) (w 0x17c305844b1191 0x81603c820480bf 0x1162104c44d0c5d 0x1914305849702e2))) (q (q (w 0x1cc050405f80be 0x17c46540a1817e 0x234416d405f8c16 0x91e19682da82e3) (w 0x1942144c0c70111 0x190c32842af887e 0x17a253c43f05f7 0x76415744d98332)) (q (w 0xabe02f819900be 0x97a29bc42d0c92 0xe4044457d857a 0x1b8e0ec86508c17) (w 0x193443987491161 0x1cba3c9c2e30856 0x1c440f187ed890e 0x116431d85d10542))))) (q (q (q (q (w 0x1e4c1c783910746 0x1e4e02f84130c6e 0x1922418c537012a 0x1da2418c8310886) (w 0xeec45b4769808a 0x1134461c63b115b 0x20c432284430c92 0x2326081879a9063)) (q (w 0x11427688d304bd 0x8f4085870d07aa 0x1ff402488b10606 0xb74326832d0522) (w 0x56c02f842b05b6 0x18bc157864909b2 0x18ea26cc62b1062 0x13640cd48b1888e))) (q (q (w 0xabc47c44d980be 0xd7c38782d09197 0x21c14c80ab00c6 0x114181825f0112) (w 0x146c326832d07aa 0x189c21582db0e2a 0x232c31584d905de 0x20c431782af0c92)) (q (w 0x18ca157c05f040e 0x20c615784d99016 0x20c4468c7eb11b9 0xb6c16e833d0ffa) (w 0x20c602f82af0c66 0x189c06082550111 0xbf418582e50aba 0x193410382d1059e)))) (q (q (q (w 0x47c2e842558856 0xe3c31b85e110e6 0x214060855c823f 0x954031806705a3) (w 0x115c08f84ff0ea2 0x14dc15786330856 0x10c42f788310c5e 0x18cc405842f0c56)) (q (w 0xbec317411f855e 0xabc3198443087e 0x182a08fc11f0c92 0x7c04342558196) (w 0x9416e42af8032 0x95410287e485f7 0xbb417386270c56 0x21a12ac4a70c5e))) (q (q (w 0xb7439b8251040a 0xbd4317862b0c4e 0x95431982eb05e2 0x99c1a74205823e) (w 0x29c111847104ab 0x224216842f08b2 0xb6c128824f045a 0x29e15782dd0332)) (q (w 0x17c1028649023e 0x18bc1718094849f 0x18cc1028649049e 0x189c1778094849f) (w 0x8143248633049e 0x93e10288f8812b 0x88432882311161 0x93c216864305ba)))))) (q (q (q (q (q (w 0x192404a811f055e 0x8fc39d424f840a 0x20141ea80450202 0xb9431380950b36) (w 0x10c4127862f0c56 0x10b411182630336 0x17c1028649055e 0xf044054101823e)) (q (w 0xb94313810104a3 0x254127862f0c56 0x22a04ac2050c92 0x10bc04a41018196) (w 0x88204ac2050c92 0x232c08f82af085a 0x47c053805e840b 0xa0403182d0814f))) (q (q (w 0x21cc27f8751059e 0x19343228171042a 0x81c053842b0e3a 0x232c3158095023e) (w 0x5c61048095840a 0x1e4c26c42079186 0x18ec1e082070c8a 0x254317842d02e2)) (q (w 0x256465862b040a 0xe240cb81570e5d 0x11408181310e22 0x18cc2e88627090a) (w 0x104c3c983a30742 0x18dc22c88cb0c56 0x17c04a838f085a 0x55c461864482af)))) (q (q (q (w 0xabc11041578c76 0x18ec0ab862f0e2a 0x47e21688cb023e 0x189c24a80a70411) (w 0x47c1c883950c8a 0xe3c22c842d0c6e 0x10fc3244095812a 0x17c0cc86e3012a)) (q (w 0x29e0228088812b 0x199434582e50cf1 0x97413f8222823f 0x442ce415784ae) (w 0x5c6339800d000e 0x81603680770b39 0x81e03580710b39 0x8fa104c16d0e41))) (q (q (w 0x95c12f8293004a 0x1e64057879e842b 0x1a40004221860a 0xacc006400180ca) (w 0x1c450424f8556 0x6d43b7425f8d72 0xa9405883608503 0x58c14b840c8557)) (q (w 0x122c42981fc82c7 0x7543a6429783b2 0xb4619b835c855f 0x21c2206c4470b65) (w 0x115e2d783e50db6 0x10c4253c43f0b81 0x14de108837689b3 0x21542e4455d81a2))))) (q (q (q (q (w 0x5ac41044d989b2 0x4140ea81968bc3 0x189e05788668bdf 0xcdc313462b860a) (w 0x222317c3050c4f 0x11142e0463785f6 0x191618182cc8c77 0x19262d783e510e1)) (q (w 0x2022326c0450265 0x37c08b80b50dbe 0x165c218863a81bf 0x7643b044d989b2) (w 0xe24149823a8ca3 0xa5e05f82968db7 0x54e143815307ed 0xa1e2cf855d0b5d))) (q (q (w 0xdba1fbc0c70401 0xe0c22c455d8516 0x165c22185c1090e 0x16cc22485c908a2) (w 0xf4422c45c1889a 0x146c2cb46e3892e 0x22dc1dd85b3089e 0x1c7637185c10b4e)) (q (w 0xa1a206c3b50819 0x168c1c783cd07aa 0x10b42d74287885e 0x16ac181845d07ca) (w 0x116424684990b8a 0x168c38e85bd050e 0x14942638419085e 0xe8c3244287895a)))) (q (q (q (w 0x10b421585af0b8a 0x131c20c871d0b7a 0x115a143c2870b1e 0x17142d58303081a) (w 0x121c24684990b92 0x168c1c7871d0b7a 0x144c2cf440d885e 0x16f421685af07aa)) (q (w 0x10ac2e280d10e3a 0x1722390c42f0b46 0x7f4104844703a6 0x2fc39081af0406) (w 0xf0c2d9880d0aa6 0x164c06885b7019e 0xa1c21785a309b2 0x33e21585c5081a))) (q (q (w 0x59429680c70405 0x62c08c85e1035e 0x163c46e8597033e 0x192428084bd019e) (w 0x34c215842d0b8a 0x16f42e085a701a2 0xa1c26c85930e3a 0x96a067c40d071e)) (q (w 0xde40228231041e 0x20542c7859f0b66 0x147c1d183a10722 0x16bc1f2845d08ae) (w 0x17142d5842d0606 0x169c068842b1016 0x168c38e85bd0b82 0x9ea067c0cf085e))))))) (q (q (q (q (q (q (w 0x71c3a140d1863e 0xb5421c801c81a7 0x33c253401d8146 0x33e067863a84f7) (w 0x172406788550b2d 0x11fc38240cf84f6 0x81603d820484f7 0x282069c49101a5)) (q (w 0xc241f540a18382 0xde6004809a850f 0x1ba206fc48901bd 0xe5c07d43eb8926) (w 0xfc624783f081f7 0x28a206c2691129 0xb2a051c46702a6 0xb9410881538f22))) (q (q (w 0x63c476837688af 0x128e22184a288ff 0xdba253c6a3110d 0x110435a44d9818a) (w 0x154e22286248a5b 0x163e004800300fd 0x18722c9c06d0109 0x113c35a4597888a)) (q (w 0x154e21f85528b3f 0x184a2d1c4450c45 0x20fc2d3c443088a 0x16be21f869c8b57) (w 0x15422d9c1290115 0x14a2295c52b0166 0x14ae29580af0162 0xaa432f881d0a75)))) (q (q (q (w 0xa94330453b8546 0x15741b545518552 0xd160ef83448abb 0xb7a2dbc02b05bd) (w 0xac400345bd804a 0xeac22a45c18572 0x1726252850e8b8b 0x4d224fc0cf093d)) (q (w 0x33c2604135819e 0x606780008983 0x33e03580710e81 0x220a1a7c2f7069d) (w 0x3742ec43b7876e 0xf5432645e18cfe 0x1926151841a8c77 0x18d2326c0370111))) (q (q (w 0x1a540088007001a 0x89e11382428dd3 0xb2121c43f0a59 0x235a016c5b70b7a) (w 0x1e416a452d8e7e 0x5412c45b78432 0x1b7238ec21905aa 0xbc044472181ba)) (q (w 0x140404f84bd0242 0x374390863d0d2a 0x197c2f183e50422 0xf0c36086730d72) (w 0x129c1c783bb0782 0x10b422c842b085e 0x9a40b284310c02 0x7bc0f6827304de))))) (q (q (q (q (w 0x111441a861c8e87 0x22323a1c7430d7a 0xbcc173865f076e 0x9cc137826907c2) (w 0xf8415e8420876f 0x5f435c442187be 0xecc1c445478a8e 0x1d8606e81208e9b)) (q (w 0xf841c4802b070d 0x1e4622086bc8edf 0x1e4e3a184410d59 0x1e663a1844f0d59) (w 0x66c011812b0215 0x11643cc861d0112 0x7b40a087930d7a 0xdca095c74303de))) (q (q (w 0x1b120f6c30b07ca 0x18740ec81ef888e 0x10bc3394373889e 0x1e4e24381ee8e87) (w 0x1e443ccc48708ed 0x7be0f783e10256 0xdba080c0790201 0x14ec34a8499019a)) (q (w 0x117420e82fd0532 0x12dc25e86e70a1a 0xe3c0a185bb02ca 0x50409d83c302fe) (w 0x129c1dd86b907ca 0x9cc0f786ad076a 0x62a066c26f04d2 0xb0e06e81210586)))) (q (q (q (w 0x12de1e283bd02fd 0x16ec29d82a50a8d 0x1ba2286c65f0286 0x180229dc80b0542) (w 0x1b040d784310ca6 0x126404f842b03fa 0x22c00c821e8a8f 0x19cc2b7807505aa)) (q (w 0x1dec17e8303060e 0x9a413984a707ca 0x10ac360477b84de 0x1434198877b0f23) (w 0x178c06385470dd2 0xf0435c817f094e 0xeec1da83c30d8a 0x110c35e87990a76))) (q (q (w 0x9a40a083e10276 0x1ab4095827304de 0xcb436c433183de 0x151c374850d0ef6) (w 0x178c21580c70d82 0xf0435c817f094e 0x14ec1dd83b50786 0x4ac0a083e10276)) (q (w 0x1ab4134826f04e6 0x66430e427383de 0x143609584a7888a 0x9ce19882730d7a) (w 0x22229dc09f0095 0x1b66137823b04a6 0x10823bdc06f0109 0x114021817f0936)))))) (q (q (q (q (q (w 0x50409d86d90112 0x5fe065826f0476 0xbac210c42f0d79 0x5fe342817f0d2a) (w 0xb8c35e82510d29 0x1ab40bf867305ce 0x9bc11d868503de 0x1af20bfc6850662)) (q (w 0x32c34a842f05ea 0x197c13980850477 0x7bc356817f0462 0x54037820c85cf) (w 0x16ec11d82e70112 0x1ab40bf82310cbe 0x1a8a11dc27303de 0x32c2f186b90a8e))) (q (q (w 0x202c3f5878b085a 0xbcc17786bd0d2a 0x197c139823b0ce6 0x4ac137817f0462) (w 0xcc20bfc1ef0d5a 0x197c11c868505ca 0x7bc356817f046a 0x8e419886848477)) (q (w 0xb9e0f786ad02fe 0xb9c198c2ed0841 0x1a1432f823b0ce6 0x1ab40bf8239046a) (w 0xa2425b417f83de 0x1ab40a0813b0ede 0xcc432f803903de 0x4940cc8108846b)))) (q (q (q (w 0xf8411a838d070e 0x7bc356812b0282 0xb74342412b82fe 0x4ae139817f0256) (w 0x1a5211ac50d0ddd 0xbbc0668797013e 0x197c36086a30d72 0xf04215842d0776)) (q (w 0x4942f180f502ca 0x19cc1398387071a 0x1ab40bf83e10256 0x33611a860103de) (w 0x964111801f0109 0x12dc06582bf0086 0xbc41db865f0d2a 0xe1c06686bd05e6))) (q (q (w 0x5fc095867304e6 0xf8409d81ef0d5a 0x21a00fc2690282 0x8443ca40cd80de) (w 0x4ae1818790824b 0x18020a0c2ef0e85 0xac16e417f8862 0x88e015823c83df)) (q (w 0x1ab211ac3ff0981 0x126434a82a1088e 0x116424386c507c2 0x96e022825a8477) (w 0x1e9a139c89f09d9 0x19cc09582111032 0x1ae41f2838f085e 0xf0432f81410776))))) (q (q (q (q (w 0xa8c1fd42898476 0x1e4c35642e787ca 0x197c39086b88663 0xf0c1e083bb0bc6) (w 0x9cc1ac43b78476 0xdcc3cc42738422 0xedc35683e10d8a 0x10c4300842f0ce6)) (q (w 0x1ab4223842b0d82 0x10bc3008673076e 0xede21586c10862 0x31410181af0315) (w 0x1064256882f0ade 0x8441f2837b0a02 0x178c32f86b901ba 0x7c1e183c10776))) (q (q (w 0x10ac360823b071e 0x1a5424c842f0ce6 0xffe2188601076e 0x50c09d87f303f5) (w 0xffc3568373003e 0xedc34a84990862 0x10b4351413b8856 0x67c0bf413b8276)) (q (w 0x1b143cc81d90c3a 0xa24351414387c2 0xf0c29d8695076a 0x5fe3c8813b0476) (w 0x4ac092876d08c1 0x10bc21886730c02 0x1a8c2f18817071e 0x31c10181af078e)))) (q (q (q (w 0xf7c1f08425058a 0x7c1e7826904de 0xf4429d8695092e 0x1ae43c8813b0476) (w 0x19cc095827284d3 0x22ac0a0842f065a 0x1a8c209817f04de 0xf5432f82a3079a)) (q (w 0x9a421586c10476 0xb9c09587428283 0x10ac36081410d8a 0x9a40bf86ad071e) (w 0xf5432f83cd0d46 0xdcc100412b8476 0x5fc356801f0196 0x50a00fc12b0d2a))) (q (q (w 0x178c0bf86ad088e 0xcc200fc13b003e 0x21200fc01f02fe 0xc04165412b80ea) (w 0x3e424f413b8422 0x6416a40f9826a 0x4d603c80868033 0x50600f84a70d79)) (q (w 0x50400f88350d79 0x7e00f86bd0b2e 0x1292095c0bf0255 0x1a424f41418422) (w 0x15dc42a855a8287 0xef415e825682ff 0x7260e4801a8477 0x2fc03981c10035)))))))) (q (q (q (q (q (q (q (w 0x10a212bc5670037 0x188a134c3ed0792 0xa26368826f90aa 0x512162c1070715) (w 0x66c0e781d501ae 0xe1a173c01f0332 0x62a180c3b30802 0x2fc3ce43318362)) (q (w 0x172c2bb86250d96 0x7644374373803e 0x11e21e4c617076f 0x10043a643cd83b2) (w 0x8ac0188248879f 0xf7e00f86de8457 0x7420a2c01f0289 0x7c0de41d1803e))) (q (q (w 0x2d600f80b4837b 0x203a1f0c01f0ff5 0x7c08a43ed803e 0xffe00f8504822b) (w 0x1f9a210c01f10c5 0x7c003449f803e 0x129e00f86d6800f 0x207225bc01f0fd1)) (q (w 0x7c0064505803e 0x4600f8010801b 0x2242286c01f1125 0x7c44c4547803e) (w 0x37e00f80de8adf 0x22d22cbc01f11c9 0x7c0fa45bb803e 0x178e00f879c83eb)))) (q (q (q (w 0x192a300c01f1115 0x7c05b461d803e 0xfae00f83ea816f 0x82214bc01f052d) (w 0x7c1274209803e 0x7e00f85c0849f 0x4622e0c0b50325 0x32c2b3411982ca)) (q (w 0x126c08a464b817e 0x197e00385f0822b 0x17e2339c79b0c19 0x44306425784ae) (w 0x343184685800e 0xf7a34ac0070022 0x80410186a3837e 0x2d41ef81fc8d5b))) (q (q (w 0x5b6356816d02e6 0x80410181c307bd 0x44006865e8d5b 0x80c0b983de8cbf) (w 0x19c32546b983fa 0x2c06b86728d7b 0x802339c00f000a 0x6ec360c3df0412)) (q (w 0x32c24086b9038a 0x7f40e782088d8b 0x8243f046d78406 0x6ee36b81bb0842) (w 0x722104c3e506f5 0x70c36041c98876 0x1d4a0dcc6b90372 0x1c431a41c386a6))))) (q (q (q (q (w 0x19cc0fa437b80d6 0x11dc14a834c8c6b 0x1ac042434d88f2 0x44006801288f3) (w 0xa641264013800e 0x1a1600686848d73 0x15da0a2c1cf0289 0x134c21041cf860a)) (q (w 0x5160ea81448d83 0x204a36bc49b0bc5 0x1b663e7830b036a 0x1b6e1e186db0715) (w 0x17f236fc0c10109 0x85c12c46ef8786 0x1ea43c347438566 0x11342fe474d8f4e))) (q (q (w 0x1e4630488c90edf 0x21923c9c32d104d 0x1e423cac4310886 0x191a3c8c7950892) (w 0x212a3cac2b10572 0x6f40c947978f22 0x10c43cb41bd80e6 0x1e7638787a68f2f)) (q (w 0x18623cfc4470d21 0x121c35a47a9888e 0x1f9e1e1880a8fc3 0x1e463cb87910829) (w 0x51c36d800301e5 0x11ea079c12f0262 0xf44405414783be 0xc3c18f865e8f2f)))) (q (q (q (w 0x1b6e08186da8fd3 0x1fce1e183d50cb9 0x1f023fdc0630941 0x1ff4106480589a2) (w 0x4bc0aa810c8ffb 0x23242d5410d8266 0x55616b80c90946 0xd62251c1f10331)) (q (w 0xdba387c2cd0e1e 0xad42144809856e 0x10a61e18458856b 0x203622684510c31) (w 0x40c36d884901e5 0x7b2079c42d0786 0xbc3e246db80ce 0x32c3f2808900c6))) (q (q (w 0x2fc1f082028f8b 0x1f2407e84ae901f 0x1a3a257c79b079a 0x2fc0dc47c99016) (w 0x1c0e22487028373 0x204e187831f0c8d 0xb3240bc0670aed 0xd623a2c0dd0e8a)) (q (w 0xcc419479d8f3a 0x207615287289033 0x20861dd83c70d3d 0xf1e30b83c70c3d) (w 0x18f2418c41f0a19 0xf2c22c47498e92 0x13a425686389067 0x7ec17b814a89d3)))))) (q (q (q (q (q (w 0x31c13d8421069a 0xedc0ec84b50172 0x188422486cf0c6a 0x1ac42e182d708a2) (w 0xd4c215844302aa 0x170c0fa87388297 0x114431084430196 0x10ac0a584430d32)) (q (w 0x52e22d84430e06 0x21020fac1a50095 0xe7c347427b8812 0x5140cc434d8d2e) (w 0x52e226814a873f 0x10840e283df04f5 0xede21986a684f7 0x157a134c2bd04d1))) (q (q (w 0x12d60088007001a 0x207c30584790ba5 0x1c0e05e808288f3 0x8d225dc4bb1001) (w 0x36c0c5423587fa 0x81e03a820681b7 0x9a21a2c48b0689 0xea40924269891e)) (q (w 0xff606286d6824b 0x18d2247c4890ca1 0xebc40c4635832a 0x1b5e007839e8ca3) (w 0xfc211ac3dd0469 0x6d4296426984d2 0xb3e10882ce87e3 0x156a25dc4bb0241)))) (q (q (q (w 0x20662f6852d80ce 0x207e2b080670be5 0x163a41ac0670ad5 0xea42fd483f8182) (w 0x1cfc31c48418b9a 0x2126282805a8e7f 0x212e187831f02e1 0xc4e18983250c8d)) (q (w 0xc962e282a30845 0x1edc33083a30cb5 0x1716031873e8847 0x1ede09b813903cd) (w 0x1962429c19f0095 0x111430a42ed85da 0x16ee06585ba90c7 0x1682175c2eb05d9))) (q (q (w 0x183a176c0d70ed2 0x172a1d5c61f0756 0x113c35845cb888e 0x2196227865c8ed3) (w 0x1c12437c211113d 0x21ce0ec88718912 0x220e30d88550d85 0x11fa443c3030d25)) (q (w 0x222e06e83a90422 0x4d2111c2230339 0xbec2664135807e 0x21427c808900d6) (w 0x13360da856d0196 0x221a2b6c0dd10e9 0x13362598787099a 0x19c426684970d6d))))) (q (q (q (q (w 0x10c421786a10bfe 0x11ac29386e7085a 0x1afc0cc81cd07ba 0x1faa0e6c2470856) (w 0xb6c16e81ef0522 0x66c0e6845911ba 0x73421f86ba839b 0x84436d41cd8c36)) (q (w 0x1a0c0e688828523 0xf761e08386839b 0x6b60fd81ad0add 0x120a07bc0f701f1) (w 0x13243e740f987a2 0xc3c47141fb80ce 0xfcc0e2846688d7 0xfce19c846a838b))) (q (q (w 0x1a321e6c33b0799 0x124c1e6846b887e 0x10ac34443cd87e6 0xf360a583f3079a) (w 0x55c13481f308cd 0x198c156823106de 0xe5c1d486c70d62 0xe3c24986a7108a)) (q (w 0x22f20abc5e70866 0x180411d41f3867a 0x1c12f86950416 0x1a22134c00d0022) (w 0x4403f42ad88d6 0x32c0f9808509f2 0x10ac0a582ac80ff 0x2044191807f0c6a)))) (q (q (q (w 0x124c21b831b079a 0xb74446407f8196 0x44003820d0296 0x204403f855d04ea) (w 0x32c1e684930c16 0xb1c36080d080ff 0x32c249855d06de 0xab61f585bb00fe)) (q (w 0xab21e6c14b1119 0x10dc46042ad90be 0xc8c42f81bb07d6 0x32c03f82ad0636) (w 0x111c337407f8926 0xc8c06588c08377 0xb0c219866c855b 0x6bc33a8859075e))) (q (q (w 0x17d406882b70066 0x19540b885d70a7a 0xce42ae88f50a76 0xc8e24980cb06d6) (w 0xce41c7880b02ad 0x55e24980cb06d6 0x1b1c0b582c3076d 0x34415b8033035e)) (q (w 0x179c323854b0cc6 0x10ac29d844502ae 0xdac19c855d11ea 0x18820abc4930196) (w 0x1fc0ab82c38aa6 0x32c1b5833f0856 0x112c30441578926 0xcfc0ab85ed07d7))))))) (q (q (q (q (q (q (w 0x32c03f82ad06d6 0x197c15c84678926 0xdac19c855d11ea 0x1a12241c4930196) (w 0x1e5415c84cd888a 0x157419c848302ae 0x32c03f88f506d6 0x55e16484930856)) (q (w 0x4413a820d05b1 0xac41b2801f001a 0x204a00fc30f063e 0xdb419e833f0aa6) (w 0x124c21580cb00fe 0xb2400f82ac861f 0x7e0ab830f02ae 0x212c19e88eb08cd))) (q (q (w 0x7c06584930636 0xae421a817082af 0x5c421a832282e3 0x23d41b5855d0672) (w 0x32c249801f02ae 0x111441b401f886e 0x1b14215807f0586 0x170a0abc01f027a)) (q (w 0x10842cc8171888a 0x124c215807f01a2 0x1b142a940d18196 0x55c06882750c8e) (w 0x7c1f9842b00fe 0xcf40c3836c803f 0x7e24980cb003e 0x20440f984cd0c8d)))) (q (q (q (w 0x32c21583f3003e 0xe1a00fc07f0926 0x17ca068c407046e 0xf3a0abc5330086) (w 0x36a0c3c3010056 0x147c22f40db8366 0x1fc414041b389f6 0x7ce2158679036a)) (q (w 0x19d4156c1b50ca5 0x10ac29d878b0cf2 0x19b406e81f30cd6 0x175c1038563085a) (w 0x17d40cd875d020e 0x19ea083c0630862 0x1e041c141f390aa 0x1e0422c42078cf6))) (q (q (w 0xc3e2248207840e 0x11a417487df0df9 0xeec1da83c10caa 0x41c103842b0cf2) (w 0x81e1e188dd0cd2 0x41c10387e50cd5 0x81e18386f2820f 0x12616e80490335)) (q (w 0x19aa187c30f0cd2 0x41e083830f1016 0xc3e05f84970bc5 0x42c153883f1005) (w 0x1e5c0cc819b02b6 0x19bc22381f2854f 0x8d420b4107820e 0x8d61f081fc83e7))))) (q (q (q (q (w 0xf5a079c43101e5 0x4b4097817b0876 0xd241a3865e8637 0xc8e222860c863f) (w 0x8f20a1c0650285 0x19cc2e5436584a6 0xcd41ac43b5889e 0xf5e1da8630866b)) (q (w 0x1d9a139c30304e5 0x10b42e143f3888a 0xa8c13943f387e6 0x117e217859c84e7) (w 0x10bc233c4450e81 0x1d9c0058005001e 0x1400783d68907 0x4b42c844938016))) (q (q (w 0x9340b2802f0226 0xf942688503083a 0x35c06a886f0dba 0x169410883a10546) (w 0x10ac2e341138906 0x1400784df0226 0x1400784670016 0x1172089c7670016)) (q (w 0x5c43b3412d87ce 0x44e1f9811282e3 0x1d9a126c4430e81 0x117c2e143e788ce) (w 0x3c08982f505de 0x1162089c00b000a 0xf041c583890fda 0x4f406b83b50b6a)))) (q (q (q (w 0x4f60fa865281af 0x5c20fac2ff08b9 0x104c08985a101ae 0x35e20980d68227) (w 0x19410180f70231 0x36c0d781b100d2 0x3143b3818b031e 0x12f4256882f0aaa)) (q (w 0x37431e85010832 0x169410884310be2 0x16e42cd809f085e 0x35c2af83a10932) (w 0x16b421585c707ca 0x1400784df0226 0xf0c2da40c58016 0x3142c883b51016))) (q (q (w 0xb52062c1130b5a 0x10b406240d7863a 0xce4186836a818b 0x1406283e68227) (w 0x6ca062c00b001e 0xbbc139411987ca 0x4b6184812c82e3 0xe2c1c3815f081d)) (q (w 0x63e10682dc82bf 0xc0c1ac41b3818a 0x28e2e280a284e7 0xb3c17fc0630fc9) (w 0xe3c31e84ff0ea2 0x174a18ec2111016 0x6bc0fe81d90892 0x137c22786530c1a)))))) (q (q (q (q (q (w 0x12641e083cb0c62 0x6cc44680cb1016 0x314138826504d6 0x110c446438b813e) (w 0x9c4132826b0366 0xe2c32343cb818a 0x99413582710796 0xf342d8438b818a)) (q (w 0x99413581b30716 0x10721c5c0c504e2 0x14bc1f9c2a902d6 0x4c05f808b0086) (w 0x140c3d9806300ce 0xf941d180dd10ea 0x16c4216830309be 0x22342ce83cd05c6))) (q (q (w 0x9ac1c586e90366 0x10bc062827104ca 0x4c1e587408027 0x9941358271096a) (w 0x122c2574013818a 0x191c1ea825a8717 0x82c00984cf0796 0x9ac13884b5041a)) (q (w 0x932009c0c504ca 0x9ac0d9888d0862 0x17c4062827104ca 0x21bc40240138026) (w 0xc74374425b8546 0x10b426f83e50e42 0x2234172814b0b62 0x9c4132826b0366)))) (q (q (q (w 0x4c21885f1018a 0x3cc228860c863b 0x1134318831d099e 0x99413581b3111a) (w 0x4c12080c504e2 0x2234126801388be 0x9c413582650366 0xcf416d40f3818a)) (q (w 0x9c619c82da8367 0xc7601d80350c59 0x4412f80070025 0xdbc19d82b3049e) (w 0x4e242836b0aba 0x93e1e0822f114d 0x15a0fdc1b503f5 0xf8202ec05d051e))) (q (q (w 0x193c280416f82de 0x80a12fc3e506ea 0xa5416c428f82ca 0xc540034295870e) (w 0xc6440442b3864e 0xe1e06e847e86d7 0xf941ba84cb0a01 0x4bc0f7810c8797)) (q (w 0x35e03a80d6821b 0xad2097c42b076d 0x8b400342b587ea 0xa34127422d8c02) (w 0x93e1ee815f04c6 0xbdc14582790cbd 0x6a610d81a88517 0x1c6410dc4490bed))))) (q (q (w 0xf341a28608879b 0x46e283811a868b 0xf3615c82b10cbd 0x13e21eec2e10bed) (w 0xdba22fc3530ea6 0x17f223fc2b70ea6 0x10bc1534483888e 0xeec2fe844f0bda)) (w 0x95f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(3,119860593524869),(6,119860593524871),(8,119860593524883),(9,77078208559968937636864160),(12,990909025943101573),(13,1026941673467609245),(14,66498779292603295183642772),(15,16980386007),(19,113260906135695),(22,999917328266281095),(36,1121523315238166625),(37,11274756136),(38,66498484090639526938181777),(46,7637744768020833730696),(47,1491011),(48,12147966099),(63,16980385975),(70,1482909),(71,837758051981418645),(74,67),(77,126458267238534),(78,2292184663456931934276724996833312),(79,15099961385),(80,120958427046042),(81,38093241262727706014243065101012853215571116204073),(83,13490266272),(90,103915996954786),(91,9445881505700933525661),(97,29319919509904114892144669),(98,1335409),(100,17047683159),(102,14295392392),(103,1116979029250982008),(104,1148545463832207567),(105,139104395829405),(107,123709353918621),(109,11363757330148387823657),(111,1148550408278655136),(112,10738606215),(116,1031427680908943508),(120,1026915284316102788),(121,80273342496881),(123,2150098843603716459575852614696964),(124,140204444623017),(125,255046175978743031858834210824),(128,123709353427077),(131,136903426236500),(132,819750800968704134),(133,1035923583082487942),(134,70126184008296385312227464),(137,9445746396066402181280),(138,8892344054061624213664),(139,1153054007906115744),(140,4612194982366663966780),(141,35560500000782249912753979172957003793),(143,9298122900031526633561),(146,13134536690777708732457),(149,1745053),(150,1711436585461522509),(151,16979525732),(154,14295834757),(157,102763306808175503287689289),(158,415985636596371757652783833129),(159,1135011022027219100),(160,15385039471619571621961),(161,14647097636781151133702),(162,105015642783906),(163,140204444467359),(165,2072663),(167,9298185943824139460677),(169,257519336712220040576608272392),(170,16644382807),(171,810723254305456144),(174,1144045712428351662),(175,9372026980913873797318),(177,131957436235919),(182,9445881483161414942880),(183,851277647225004177),(184,37783101282034715055530057),(191,85770363125788),(195,1148550411634647175),(199,968362990125498500),(208,11275280424),(209,1116992766971650089),(212,1031448024021835924),(213,13171430162980866957332),(214,9445818437715709149338),(217,15101255887),(220,1153061703682113693),(221,126458065313876),(222,815247201072857245),(225,123707139039284),(226,1153060609002799277),(228,66497598579374392717058196),(230,7181353014),(231,9371648620262064889941),(232,105014904504479),(240,14056855885013754445856),(241,16040517807),(242,17114259615),(246,309519165813126859626725482516),(247,14429773959),(249,500914421643819640010504582637496452988972),(250,1711436585126076507),(253,4612082381927599218717),(258,99515802632276),(259,309519165960714329613159235613),(260,107599010140684363212816420),(261,887298196832829572),(262,896305396087570564),(265,990909029768831124),(266,72241878047169870420320452),(269,117659824807988),(271,1026932878649892996),(272,29319919509904114892136477),(273,8486430125394151063735),(275,812120101089538254818597478468),(277,812120101089538250969568321543),(278,8043748802220925706402),(282,9445588745336875384989),(285,8892371098750475092164),(286,1035941177416278150),(287,1035945575865442438),(289,17047535737),(290,1866199586675493380595453123526664),(291,1761375),(293,2109610786955935926285395525107720),(294,1116972980930379863),(295,5152348606011197913644325781708998),(296,136904701649097),(298,9371954918370355814558),(299,68917036850263168278495260),(301,309519165702428382436367343686),(302,1044949476249747589),(303,309519165776233357734605922340),(304,15053020595190753755202),(306,923326993851793540),(308,4564081967666118052877509807964262),(309,932334193106534532),(311,140204644991030),(312,15101288663),(313,106390084249006641569767504),(314,119860593524899),(317,1148557008704086178),(320,1711436584387518493),(321,1499311),(323,1878069770868924493),(324,138546921832502),(325,1004424226965717044),(327,140750106132529),(328,309519165813126859627061223453),(330,1044962121573064902),(331,1148541612319850653),(335,17248526484),(336,1121527164670107745),(339,75264524637605817711255732),(341,106389051217824415410806801),(342,37783101282012172315336733),(343,12282355881),(345,995412629462950021),(346,77380144830927622167199917),(353,139654621216822),(354,1044962120432017543),(359,12544240882069075992596),(360,106390158035981836895911967),(371,1499308),(373,1008916275814670423),(374,132502493880392),(381,14429528199),(383,1843221),(384,1148550411634647238),(391,1121528810648649885),(393,9335169515514951745656),(397,614087780099689331463759888520),(398,963850594338021462),(399,9408843898519966613556),(401,819735405523927161),(402,299615645240557876847810379808),(408,11363757331797856657444),(410,106389051208817216626221087),(416,139650057314356),(418,123707139022900),(422,8855464099249048592480),(423,9371954918371362455710),(434,8597218679525999714438),(437,9445818456958840709280),(441,9445876949321391718428),(442,13134590746619634556964),(444,126458267238547),(445,1008892638194090080),(449,1153061707977646263),(450,128108608544951),(451,31435797858558812415664148),(453,9408920467961378431145),(461,37782510954694208404062237),(463,12282331298),(469,8855337975369738035254),(474,1335399),(475,139104864895076),(483,9187527987483609169974),(484,9408979013656820613174),(485,309519165776233357734404456468),(486,8302016732799110881332),(487,1148550411634647206),(491,1035917534291869828),(494,999907981007700020),(495,140200551743650),(496,103915527094429),(499,1116982327584538756),(501,139650056773684),(502,9445557221238995419293),(504,15385147554160190070813),(505,111225344855152483302187025),(507,140750240481425),(509,314474553079800153585719410768),(510,1085491217536663709),(511,9445818436615861977248),(518,9408924972109419585698),(519,1144046262788145326),(520,1144045712428294318),(522,100067638435892),(524,3481957),(528,139100905914530),(529,1080989268317118505),(531,9445818464106941358256),(532,140754200354985),(555,257522056942897136030431387656),(559,123707138809908),(563,1116972980930379831),(565,139652339015766),(572,1144024817009401982),(573,140204444467390),(575,633898146196772219955469615156),(577,126455917830196),(583,1148550408412930208),(585,1884323),(591,9445588749185166082193),(592,4612100382582213353492),(593,17248477345),(594,1878051628054650948),(595,9445579743085422968977),(596,1715930838636208164),(597,92919471251589),(598,3547445),(599,9187564044325758599220),(600,3547409),(601,1711436585461653564),(602,981897982156275784),(603,9445881487009235861649),(604,3023145),(605,153824911779821020458324547491185597644808),(606,3547433),(607,4612082381927867457556),(608,262470492037476332793191841836),(609,4612122898381125484573),(610,3449161),(612,1535760462040702996),(617,140749770711200),(618,3481929),(619,3514697),(620,1153045214430625949),(621,14610298737421724516418),(622,12282306695),(624,9445881511752878506183),(625,1499295),(627,139651399213128),(628,12581134352622161305620),(629,109959216431156),(633,3514721),(634,136901412159542),(636,1310853),(638,2535551290036761647528482061975581),(642,102266460979345),(644,37782658488106155097006109),(645,1589839395522650204),(646,1148550412103983266),(648,3449209),(649,37783101282028116576272420),(653,126458267099304),(654,4612082381927867654173),(661,711654512695975969),(662,6715317451105015078933),(667,13134550210373489336356),(668,38388006895680449608409117),(669,15100870713),(675,1148550411030200482),(680,1080973868241920017),(681,17047142521),(686,1153045214430617760),(694,126035128889807458126962729),(702,8892375602350102446216),(710,105011816611870),(711,954862087519248519),(713,12148015251),(715,1148550411634221218),(718,954843394345042004),(719,139653412798519),(721,138550679928953),(723,14362787961),(725,16644751542),(727,139653010104416),(729,797230053851398292),(731,120960574890117),(734,122060220211335),(736,815247201072857236),(740,1697907642959831108),(745,1143994578694602878),(752,8412679160296561352741),(753,9445818433865673605277),(759,15503646895),(760,810728206269186100),(773,13490192519),(774,819735405523927094),(782,9445579741985777082516),(787,314466089824209517642955071508),(788,1080944183911415920),(789,29319919509904113415725076),(790,963850593599782998),(791,38386973837478274483331092),(794,140204712583328),(795,14429716615),(796,11363649243757330898964),(797,1121506819946389668),(798,107598382910851808959569961),(799,77380144857966262831538351),(800,15385039454025237831721),(801,17114603735),(802,12544348973408136634388),(803,1117012568181407864),(804,111225344864159682557190192),(805,10805313564),(806,11342708871),(808,99136086568917154631327761),(809,37783101282014371540017193),(815,981897982156111924),(825,17114095670),(834,981897982156128310),(842,1035947774888738918),(849,1148522921024987298),(854,9445881480412166095005),(860,99139628415845147576139784),(862,725132322269470741),(873,954873080286290009),(874,1008923978503233625),(875,12282331283),(876,4612172455571360227357),(878,37783101282034714451451940),(879,15100780692),(880,15503646855),(881,16712081577),(882,140203236450511),(883,3416445),(884,1008926177124515936),(885,194072191795292),(886,12544200349122673844244),(887,9187527986387922763828),(888,123709488226505),(889,37783101313563760603562032),(890,37783101322573159686963280),(891,12147720312),(892,141303955292256),(893,1302664),(895,169882935853116),(896,17114521759),(897,86321596080264),(898,1153061708514517182),(899,1153061708514517175),(900,140754200109225),(901,9445552686847001804840),(902,3416405),(903,29319919527920164816945172),(904,1044962120432017577),(905,102762421346446116274118676),(906,15503909065),(907,3449173),(908,15101255839),(909,9127051292),(910,8117526773515532419205),(911,81919253839900),(912,309519165702428380786294431785),(913,9445818456959310438560),(914,16711122996),(915,819737051435286580),(916,812120101089506725772176728081),(917,139104864895060),(918,16979525716),(919,1144046262788087982),(920,1153054008510218409),(921,7933005284632488460420),(922,140754602557599),(923,14430052487),(924,139654620708951),(925,1044947826982305928),(926,37782510954694208404054045),(927,15385039451826013151252),(928,1116972980930379896),(929,8301958181607116439685),(930,250091696476507745731731595284),(931,26599504284289937011146772),(932,103064911087296949554421801),(933,240188176162224716726678061085),(934,37783101282031965873807433),(935,240188176162224716727684694036),(936,3514709),(937,98966851813428),(938,116559037857876),(939,1085495064887853192),(940,140754200436967),(941,9371972920119111884869),(942,15503646889),(943,125358687903844),(944,732891939054749636707565772808),(945,12147990664),(946,9445818456959444656288),(948,136354877866039),(949,140754468339869),(950,3121509),(951,126455917502516),(952,959379434061930644),(953,106389051217826614903808017),(954,1711436585461260333),(955,13490192529),(956,2109610787560398836092710112460808),(957,14295498899),(958,229256563753020),(959,7822320307240392400950),(960,1157562007659987028),(961,11363649245956555579433),(962,562996686424023069),(963,1711436585461653596),(964,136901277941812),(965,136905372786913),(966,37782510954696409776357408),(967,37782510945687010961489952),(968,11342110772),(969,140200484135007),(971,136905372737705),(972,140204444598462),(973,17114259622),(974,250093207855174735694440038473),(975,126458870620256),(976,8855464076159572877366),(977,136904298971356),(978,8523364145387318870070),(979,12544240884268300673097),(980,126456052047926),(981,208919893876828),(982,8855464086055177527368),(983,8412616116498780954676),(984,8412616117598292582454),(985,4612172457770585071636),(986,126458199531606),(987,1144019320927789214),(988,309519165702405862788157579305),(989,140754602877087),(990,3481969),(991,1026923530653311108),(992,812122821652252239999162458182),(993,2924841),(994,68005914672453724016263236),(995,900799097895395409),(996,1121523865865715808),(997,6715317457704702353462),(998,732891031327367257607480066056),(1000,138552827412535),(1001,139654889177175),(1002,103366240837765),(1003,138552827437180),(1004,138550679928919),(1005,139653412601943),(1006,138550679953532),(1007,1286292),(1008,1157562008867946598),(1009,4612100397977322422332),(1010,1843348),(1011,136904701649065),(1012,9335065932723052249140),(1015,77380107968956423587758224),(1017,1121524411662123080),(1018,140202833797318),(1019,77380144848956314797605031),(1020,1121520014353817652),(1021,5497692734500429561909),(1022,896316942033502340),(1023,1878060425221546020),(1024,812122821762973238486863740936),(1025,11208491143),(1027,14430027871),(1029,16712007905),(1030,15436529751),(1031,1153018273308360861),(1034,3449189),(1035,9371648620261259255829),(1036,6715425576530815139861),(1037,1085494519158849702),(1038,812120101421584147895967621137),(1039,7379508363184359145493),(1040,1121528814003601508),(1041,9445818456958974943392),(1042,136351723749406),(1043,140202632265839),(1044,9371765743541136334889),(1045,136347495350302),(1046,8412535051706494820393),(1047,15643401971191922327581),(1048,1148550411768438946),(1049,140754200338633),(1050,8486204891529061244949),(1051,139654620708919),(1052,139654621479032),(1053,136354877923448),(1054,136351656640599),(1055,8301989695257153020039),(1056,8412526037910505988148),(1057,139652204798036),(1059,841874186793267153695102664789),(1060,62871005538427247334113420),(1062,136351656640615),(1063,136354878374008),(1064,136351723798648),(1065,92362802389045),(1066,2089143),(1067,1878051628054650900),(1068,8855391997672062066729),(1069,1589821251902939156),(1070,7895855044022208176169),(1071,1499299),(1072,14362632313),(1073,123157517115488),(1074,126457259556919),(1075,29319919527920164816551956),(1076,77078171589914098054824056),(1077,140204712845471),(1078,140202162643145),(1079,126035128835760413435666505),(1080,140203907670206),(1081,140203907670199),(1082,15385147569556574478372),(1083,127008492937417),(1084,1148557009375576286),(1085,1148557009375445182),(1086,9298163434072474353694),(1087,141295700902000),(1088,9445881516150925017278),(1090,8228216230858358964254),(1092,819752446477123600),(1093,30528513220555479965835284),(1094,981902380337037398),(1095,89466672332408328242364424),(1099,1148554810352263390),(1101,9297978721614351212598),(1102,15503908999),(1103,15385147560759407583300),(1105,2292179711696774801765023678332960),(1106,70126110207819738898301060),(1108,1080995317645164735),(1109,9445881515601102094542),(1110,16712081639),(1111,140202431144134),(1113,106389641527148872808988745),(1116,16712081609),(1117,136900472963112),(1119,139649251729448),(1122,1035950524204638342),(1123,139649251860520),(1124,140203236188329),(1126,111225344855152483302244369),(1127,118210990366888),(1128,75264229422136197714993286),(1130,110513066606725),(1131,11363577188362517651485),(1132,117659018911784),(1133,1302676),(1134,128107534540968),(1135,13490266260),(1139,117659019305000),(1140,126455112523816),(1142,2924853),(1143,1035941177416278153),(1144,1035951623783383177),(1145,1044961020786016365),(1146,140752589652176),(1147,1761487),(1152,936859236700815493),(1153,136904298799273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fe242835308fd 0x4c1ed83830829 0x1e4421683530ea6 0x182423f880b090a) (w 0x1fbc23b40138bee 0xe0c0ec84148707 0x12bc029810f090a 0x10561dd876e80a7)) (q (w 0x148c23181af096d 0x165417287a70ea2 0xa411f446387ca 0x55c1e0825900b2) (w 0x105430184630be6 0x10b42fd80530a66 0xa640585f7090a 0x17d401487910b99))) (q (q (w 0xc6413e82850c0e 0xbf43f4828b06d2 0xd0c32f85f70026 0x4e304833b067e) (w 0x23c404440298892 0x166225801280a7 0x23741c280a700a5 0x17dc22c80590bda)) (q (w 0xa61b383690052 0xbec16e838506c9 0x163c46882dc80a7 0xcf40298087085e) (w 0x4c10d85ed1016 0x197c19c821a80a7 0x112c0294059856e 0x115c2fa40538026)))) (q (q (q (w 0xce406b80330bee 0x210432f821f0a66 0x17cc14c82b70582 0x1c8c2e6836f0aba) (w 0x10b42fd8797092a 0x35e060802908be 0xbec2f986ed0bed 0x1ac38f85f10c16)) (q (w 0x1c5c36f808900c6 0x35c30187870a3e 0x117c02980970182 0x1732029c42d0bf6) (w 0x14cc2f987af0236 0xd4305803705f6 0x224035871f0be2 0x10b404b80c10dbe))) (q (q (w 0xc2c3c440c188be 0xf9402980c10ab2 0x1bba029c42d0bf6 0x162060c80b088e) (w 0x1254009836f0aba 0x1d4c01480530c06 0x1e8c009c72506a6 0x22a41e082c68053)) (q (w 0x116423a847b051a 0x3040b585cc80a7 0x14cc02986090de6 0xe3c21685fb07ca) (w 0xdb413c829908b2 0x4c30182fd0386 0x23742fb40538052 0x4fc0d3844903ce))))) (q (q (q (q (w 0x3040b282010406 0x17ec1f284690de6 0x11641c7842d068a 0x181c0e1836d0532) (w 0xe041ee40598026 0x17ec455847508c6 0xac422c85f5085a 0xdb402982bf0be6)) (q (w 0x180c01482fd0386 0x16430440c18026 0x14c1e683110182 0xbf400981c306da) (w 0x10ac30186070052 0x1fe42fe4013885e 0x4e24c80130f16 0x17e2014c3e50de9))) (q (q (w 0x10b42fd40538026 0x1d32060c3a100b3 0x5c402c40d78606 0xfe401440598e4a) (w 0x4fe22785ec8237 0xcb40b841578a36 0x10bc23a85fb0bea 0x1bca0e1c725085a)) (q (w 0xebc18186dd0222 0x120a088c3e50546 0x79e10d85f30e2a 0x165c1dd8427063d) (w 0x121c2ca8401112e 0x116441886ac84b3 0x18142438595017e 0xa1605f86ac84f3)))) (q (q (q (w 0x141429982a90de5 0x10bc2fa830303a6 0x11641c780130bf2 0x180c21685fb07ca) (w 0xa140b2872504f2 0x9e62ca8605090e 0x11dc0fe815907c1 0x165405f828504f2)) (q (w 0x70a0acc605090e 0xa8c060802907f2 0x17cc2fd8725060e 0x180a014c42d0e12) (w 0x17e4243802901f2 0x18140ac85590026 0x9640ab85fc8053 0x17ea060c6050052))) (q (q (w 0x1c9421681c30236 0x180c1d780f98546 0x17e418384870182 0x1c940ac85590026) (w 0x4e01485cd0c0a 0xf042fe88dd027d 0xa400985f308b2 0x1162009c605090e)) (q (w 0x17dc3028487082a 0x14c30240298026 0xf0407c85f28183 0x121c22c876f071e) (w 0xa430180c1060e 0x5642ac80130bee 0xfac009c6050e4a 0x4c0f386088053)))))) (q (q (q (q (q (w 0x10bc02c85f48183 0x86c30282470182 0x17da009c0130c12 0x22b42fe844d0a36) (w 0xa42f680130c06 0x180a014c10f0c0a 0xa42e680130dc6 0x5a420e40138c0a)) (q (w 0x5bc2534029875e 0x4c029405987da 0x11142f640138c0a 0xb5421c821e80a7) (w 0x3e615487728183 0x21e208dc26304a9 0x6209fc4030692 0xcb43bc401980f2))) (q (q (w 0x2c416e82db044a 0x566244888082af 0x22920b0c161081d 0x5a60228231078a) (w 0x23dc16e825311dd 0x70e064846a82df 0xb120f3c0f30c51 0x3142df421b8472)) (q (w 0x87e0a585d8818b 0x195433287850ac1 0x8442e4845484a7 0x1e4135425585e6) (w 0x11142cc425980de 0xb72135c1d907be 0x13743ae8279847a 0xc3418c86468517)))) (q (q (q (w 0x70e22981c2851b 0x21ba15fc2ed0189 0x8dc14a42c185de 0x96e177825a852b) (w 0x4f2134c27504d1 0xe5c1c3413d821e 0xb16112830084eb 0xb1e24d80cb0ec9)) (q (w 0x32c16382f70e45 0x79a17bc49b05db 0x9ac3984301800e 0x1dc0c943118912) (w 0x47c11487c4863f 0x53c332838f0d16 0x10bc33c842d07aa 0x21a08fc3c30d66))) (q (q (w 0x5bc11e8089107e 0x1bdc08f82dd11ee 0xf0c1ea842f08a6 0x8a62278622823f) (w 0x47e2f4811f1015 0x1d82167c2e5059d 0x19c445433b8752 0xd1642a87d88687)) (q (w 0x1aca1b2c6430d16 0x23743ee4367888e 0xd94368811f021e 0xd9436887d708b2) (w 0x178a08fc3530df2 0x10b43544365817e 0x7641c143698752 0xd161a287d286db))))) (q (q (q (q (w 0x1ff21c0c3bd047d 0x24a1c1c07700da 0x111414442f985f2 0x9d2144c6f7087e) (w 0xd8a13ac06710a6 0x106a1c2c2a90162 0x145c27983590f26 0x4a1c3c5150f7a)) (q (w 0x31c3bb401388a6 0x87610e82d4872f 0x96c196822505c1 0xd04302425b82e2) (w 0xdb21a0c8550026 0xfa401443bb80b2 0xf3624481b88053 0x22aa13bc27705a9))) (q (q (w 0xd04029426d84da 0x219a009c0130c0a 0x107c10a4053865a 0x8560ec82010a1a) (w 0x4a06fc0df0025 0x3b40c94341816a 0x2d60ed81d1016a 0x6ce13881b30019)) (q (w 0x21a20e8c3050cf1 0xccc39e41db8692 0x1d2a1eec5810ac6 0x10b42b443e98606) (w 0xd8c27682c107d2 0x2fc05583030546 0x15c429c85868583 0x2e442a82c10d96)))) (q (q (q (w 0x22e433342c1817e 0x22e42bf43eb8d96 0xb8c29c43ed8b0e 0x100c15386588807) (w 0x13ac271865707da 0xfac2b086650a36 0x2154187842b0862 0x1684229842f020e)) (q (w 0x125c22c83d1115a 0x113c30742a78cc2 0x22b432e82a7061f 0x113c30f42a78cc2) (w 0x11641e088550d5e 0xfb615388b9090e 0x111c34387150d5d 0x22e41f683eb0892))) (q (q (w 0xd1434542a7854e 0x9b61a3826c87d7 0xb6a0a3c34b028d 0xc2c37f43ed868e) (w 0xc641094403836a 0x164c30581e68427 0x1b446f440f91aa 0xa9c22286c6882b)) (q (w 0x215421f86ca8837 0x106c30f82a70d8e 0x107e17882208837 0x972053c0a7119d) (w 0xb6212ec3bd0462 0xb660ae8411067a 0x1424d80cb07fd 0x54416c84248823))))))) (q (q (q (q (q (q (w 0x126c0a281d503d2 0x190c0cc8411057a 0x7a615e825d000a 0x97622184410d01) (w 0xfc2be83810e85 0x7a410b82630006 0x541de857c842f 0xc3438e82d5047e)) (q (w 0x86400182bd000e 0x8be117823a802b 0x8bc00188c5058d 0x8644808219002a) (w 0xff41954015857a 0x126c17b80cb06de 0x5403f8005057a 0x5620d81e9042e))) (q (q (w 0xff4176832b0e45 0x7a624d807f0196 0x7a210bc4430ac9 0x96404241e990c2) (w 0x22342d480cb0c16 0x106c0f4844305ee 0xb74138822c83d3 0x7a60f4885f045b)) (q (w 0xef4212864302b9 0x4dc0bc82b507ea 0x98c15e849b05ce 0x9f4206821482bb) (w 0x32c163872306a2 0x99c13182bd0936 0x5e436b421590c2 0x126c305820104ca)))) (q (q (q (w 0x218410a80bb03ae 0x106c00a81e902ba 0xadc3fb88f0802b 0x12d40bc81510336) (w 0xffc044827105ce 0x110c32b80cb1046 0x106c24d80150b42 0x2ee21f8666802b)) (q (w 0x2ea0a8c4410cb9 0x5460a8841b10e6 0xc7a0aec7150215 0xc1c2b140eb81d6) (w 0x1b840ae41e98606 0x75412181c30eba 0x21540a8819b0332 0x856221867e82a3))) (q (q (w 0x17ac34e87210d55 0x1d22117c6670d96 0xb3c1f282110742 0x196433e868f0bb6) (w 0x8fe08f869a8477 0xa4c0b0846f08b1 0xf0c0cb87110712 0x1e940af41618206)) (q (w 0x1124309829504b6 0x10bc31286150c22 0x10a431184870932 0x10b430b83c30856) (w 0x1ffa0afc1610c3e 0xcc25d416181ba 0x18c3ef8818832f 0xc0c17184310f66))))) (q (q (q (q (w 0x185c0a5834507ca 0x135c35c4259885a 0x18f417e84ff09b2 0x183c3d882e50e9a) (w 0x22c24c8251005e 0xe8c0098819017e 0x185c0a5834507ca 0x18c12c8615085a)) (q (w 0x187c0af85cf0862 0xb3c128860e84c7 0x98c218801309d2 0x173c12c86150a76) (w 0x10b430b861f02be 0xe8c0d5863c84b3 0x10c400941ab87ca 0x14ec2e781ab04c7))) (q (q (w 0x6ae30b842b0c46 0x18c21886df1031 0x1c543d8861f0356 0x10b40af82590c26) (w 0x35c21586228357 0x183c0d586150efe 0xb2412c86130e2a 0x13d421686170c3e)) (q (w 0x1b437080f28357 0x13a445f425980ee 0x14ec42a84e7059e 0x41c218801305fe) (w 0x9440d5842f02be 0x18f420c882e84cf 0xcc19d427d81ba 0x80c25e853f02ca)))) (q (q (q (w 0x8240d78501094e 0x195c2f085130422 0x14ec06588dd0bb2 0x10c422c8013071e) (w 0x41c133849904a2 0x6ac062842d085e 0x23743af426782be 0xd4c3e488550d56)) (q (w 0x57c0d5842d04ce 0x99c215811e84cf 0xa4e46e880a84cf 0x1d1c2b880630dbd) (w 0xa4c34382e50a12 0x37429d86610422 0x10ac08f86a50026 0x10bc33a82510bca))) (q (q (w 0x57c21682670862 0x2fc11a411f8356 0x8bc2b8848703b2 0x10bc33a84490a12) (w 0x9042f286a5018a 0x10c400985ef0836 0x6ac08f814b0d92 0x14da117c42d02be)) (q (w 0xa4e26382678832 0xbc124822505b9 0xb040a0808909a2 0x84421586c90606) (w 0xea4217867505de 0x1a5c11786870836 0x6ac08f84310026 0x57c2f2842d0d4a)))))) (q (q (q (q (q (w 0xf04118824e845f 0xa56177879c8493 0x1b42024c0490355 0x41a15ac66701ae) (w 0x121c1dd42bd885e 0x207c05f84490cce 0xfac1f283030f66 0x31415e82e30296)) (q (w 0xb0632d86570302 0xcc04580bd0a99 0x65c29f42c7805e 0x2fc3b5805902ca) (w 0x1641a1856480b3 0x8441f5814b091a 0xaf406e82ef0e42 0x1661608423018a))) (q (q (w 0x65e0a5804907d5 0x1640cb81110579 0x57c11780490582 0x1bca02cc1ab085a) (w 0xf9418e830710ba 0x1a2c044856500de 0x446215812b010a 0x1c840cbc42b0d15)) (q (w 0x4461518111020e 0x5ac0cb83e5040d 0x31c05f853f0aca 0xa8c21180590222) (w 0x57c0d580490582 0x1aaa02cc22f085a 0x164088c75f10aa 0x16602481ab085a)))) (q (q (q (w 0x1e1a0cbc42b07d5 0xfac1f283030952 0x10bc22486690856 0x12408880dd0746) (w 0x81e21681ab045e 0x1a3415ec48708b1 0x81c02480590782 0xaf61e082bc8583)) (q (w 0xaf42bb80bf08f1 0xb8c18187b300ce 0x4441f282c1040e 0x6ac117804900b2) (w 0x6ac2178107085a 0x93a02cc049032e 0x78c24383c10e5e 0x17541e084590542))) (q (q (w 0x10bc2eb82e301ae 0x17742ec821f0bd2 0x6ac0af842d00b2 0x1261318049045e) (w 0x1f7a02cc6e70965 0x192c2b3863706f6 0x98414e82268223 0xb2c09d80010612)) (q (w 0x19f411d82e50456 0x13fc26b87510222 0x904108827d0412 0x3741d186930c66) (w 0x634785db07ca 0x1a7412484490cf9 0xb24000865910aa 0x1a6a000c4310026))))) (q (q (q (q (w 0x19aa000c0010856 0x8bc0008111885e 0x47c216815f0356 0x37427e40018092) (w 0x125c3ac80008093 0x10b435540018002 0x4228868c823f 0x8243e187cc8277)) (q (w 0x2fc04586cb005e 0x19403480f7115a 0x18e406d833100c6 0x37402485770526) (w 0x65402f83a90422 0x40cf86670d86 0x10ac368415f823e 0xad408f415f82be))) (q (q (w 0x1f9c333869d05de 0x47e0af85eb0856 0x98c08f88ad0d95 0x208fc13b0e2a) (w 0x23b4104413b88a2 0x19ea0afc0dd0c72 0x87208fc11f085e 0x19fa0cbc0070566)) (q (w 0x112c08f41ab81ae 0x10a2103c00103c7 0x2103c207090e 0xf9436c421d8896) (w 0x89e3b68786843f 0x176c32c87b90d2d 0x10c440587c90026 0x22b421682070e2a)))) (q (q (q (w 0x8be24381e28457 0xcc401780f70f99 0x12f4256808b01b6 0x192c031806500d2) (w 0x18f413e815f0a02 0x10c4009885301ba 0x196434b821107ca 0x17c34786930bb6)) (q (w 0x10b400081950e2a 0xa3c19d405f915a 0x22c3c1802f035e 0x140403184bd095a) (w 0x19606e820902be 0x78c19f84e10fe9 0xe3c02f849900d3 0x17e10380010456))) (q (q (w 0x43d1833f03c5 0x3de03187de81b7 0xea4108885302be 0x196434b856704ae) (w 0xc2c06d868f0bb6 0x10b4456805f05fa 0x17e10380010e2a 0x36e02f813b0cf9)) (q (w 0x195a032c21100c9 0x4c065806508a2 0x126422c838f0862 0x236412880010a76) (w 0x81c06d805f0002 0x179417f888a80cb 0xa9c103853b0f16 0x19606d806504c6)))))))) (q (q (q (q (q (q (q (w 0x36e20483df0f31 0x421684510cfd 0x44202fc06500be 0x1a433440659016) (w 0x1264000842f0276 0x17e02f80650222 0x17e02f842b047d 0x35a032c43d0025)) (q (w 0x504268406985de 0x57e03780f28223 0x2120f1c32d0e1d 0x2e444e84f902be) (w 0x2fc25b854882bf 0x6bc2688571103a 0xa4c0c581410092 0x37418182ef0422))) (q (q (w 0xa9c2f286a50cea 0x55a0c5c487018a 0xa8c25b85430066 0x36c1f041578bba) (w 0x2fc14281570292 0xbbc2c287850ad2 0x62c0a380c500d2 0x11641c7800110a6)) (q (w 0x10bc24384310026 0x22b4216821d023e 0x107206dc05f040e 0xa1425b81650f8e) (w 0x6d42818561017e 0x37432987ff035e 0x31432d85d50f5a 0x10740b282848293)))) (q (q (q (w 0x1ffc0da85030ac6 0x175c06e83e50ca6 0x52415180db0cda 0x214c0c580c50e2a) (w 0x4c22c838f0002 0x47c21784870862 0x81c456842d043a 0x1f7c2ba40db80be)) (q (w 0x19e4445830500c6 0x10b43548665085e 0x114c21586f70026 0x200416385748293) (w 0x222c268806300ce 0x1994177814f0282 0x10bc33c41418d52 0x4c42981490282))) (q (q (w 0x17a437b83690d92 0x22b421680db0cca 0x4229842b0e2a 0x1f4206dc05f040e) (w 0x50606d80010856 0x52625b86a3093d 0x47e08f8781096d 0xcc20e84b90675)) (q (w 0x112408f853d10b2 0x3142eb8653035e 0x81c429805f0546 0xe840a083e50002) (w 0x2e405f83dc823f 0x36c09d8656829f 0xf04117845882af 0x1a1a000c00102ae))))) (q (q (q (q (w 0x17c09d82ef0356 0x4456842d01b6 0x47c174814e8277 0x4c334866d0cea) (w 0x36c02f8431085e 0x4ec000842d115a 0x3418040018282 0xd2423a405f8022)) (q (w 0x15442a440db880e 0x4ee2428458823f 0x1fcc000838b061d 0x4ee09d83d507a2) (w 0x4ec0a0c4470ccd 0x197209dc0010cba 0x4ea0a0c0010282 0x40dd413b9206))) (q (q (w 0x4223869e829f 0x62e25180a682af 0x3641ba844b0c31 0x4022818b021a) (w 0xf9422e851f102a 0x43da83d50e12 0xd9c1818449054e 0x1234216800102ae)) (q (w 0x59431d41578e12 0x6ae000879e8317 0x4ec0d58157029d 0x116421683da829f) (w 0x447441578002 0x6ee0e080128357 0x19c0da84c905a5 0xbbc18182850aae)))) (q (q (q (w 0x12c41886430bb6 0x10ac2f484970b22 0x175c10884310026 0xa9c21685dd085e) (w 0x70624b84590826 0x70400088e70bbd 0x70600085df118e 0x22aa103c49902ae)) (q (w 0x173a10ec86d067e 0x410e88d910aa 0x81e0e08499040e 0x81c0d5c1ab0bd5) (w 0x6bc07b84a0840f 0x4c3c285570606 0x12c10385db0862 0x87605584f881ef))) (q (q (w 0x17ac1968487016d 0xc0c2c884490e1e 0x1e142ab808500c6 0x81c2ed84310026) (w 0x16f205bc0ab0096 0xc0c05b85d903c6 0x21403580f300c6 0x155c10e871b0156)) (q (w 0x176c21880130f0a 0x12c0e085e5040e 0x182c2ea82a3014a 0x2ac042806b01e6) (w 0x4c3c28557043a 0x179410385db0862 0x12da05bc04b0382 0x14c40f1c8c7090e)))))) (q (q (q (q (q (w 0x3dc05b85790162 0x42ef85910156 0x78a05bc2070bb6 0x3de00085df0b22) (w 0x10c00987fb0115 0x6ac24381570292 0x164402580f7035e 0x81c2ed83030382)) (q (w 0x1640d881f28087 0xf94143877503ea 0x10c42ee838f0026 0x121c0ab883308b2) (w 0x1b9c00085df0ba2 0xd8c27887bd09da 0x81c2ed8303016e 0xaa40d581c10bca))) (q (q (w 0x7042f280430a62 0x155a021c2070bb6 0x10c40098785017e 0x175a021c0430096) (w 0x10e0218059885e 0x179415483970a61 0x2de10385db0382 0x5941f882850aad)) (q (w 0x2dc1af88a309da 0x4c43688ab065a 0x111c2f584870862 0x175c17783030baa) (w 0x176c2c8804b085e 0x177c1c88043040e 0x17942ee83e50002 0xb8c02c404b8382)))) (q (q (q (w 0x81c2ed804b0bb2 0x1ddc298404b8086 0x17643dd85790162 0x55c21785d705c6) (w 0xd541fd85eb090e 0xe441f280ab06ae 0x10c21685dd0096 0x7042f280010bbe)) (q (w 0x10e45d82070bb6 0x179a025c0750ee1 0x11da021c0430342 0x4a02cc4050c7e) (w 0x12440e2407380e6 0x38e0718012816f 0x4a07bc1b70025 0x1ec0094149837e))) (q (q (w 0x64e0c9801280f7 0x4a036c06d0025 0x10dc009407780ee 0x6ae21d80128343) (w 0x72a073c0e70025 0x3b400941b78302 0x3be077801281db 0x4a0dfc6f70025)) (q (w 0x45c00941c18ec6 0x7160c08828822f 0x4a0c0c1811059 0x211c00941cb8faa) (w 0x7ce24f801283c7 0x4a074c0e90025 0x18400941f58c3a 0x816102801280c3))))) (q (q (q (q (w 0x4a050c0a10025 0x6c00942078b26 0x8762e080128037 0x4a0b6c16d0025) (w 0x7240094115822a 0x6f60de80128393 0x4a115c31b0025 0xc7c009422f8512)) (q (w 0x8fe1c180128477 0x4a124c2590025 0x2d4009424f881e 0x3ae0758012816b) (w 0x4a128c4150025 0x43374013811a 0x1fc2d3408d8cee 0x97446481c284af))) (q (q (w 0x9862d3853b04b3 0x7f2050c1f50141 0x134c11a41f584d6 0x7640f9836c83fb) (w 0x1e1414b821683e7 0x19a42d4848b03e6 0x984065825707d6 0x43c0e184130b4e)) (q (w 0x7cc12c85d883e7 0xff410b41f38b4e 0x7cc34381150f0a 0xfac06582610b4e) (w 0x7ce2d4866904ae 0x17a10bc0cb0229 0x42a11ac315064e 0x2240cd8803024e)))) (q (q (q (w 0x2154223868c824f 0x95e34480010d02 0x78618381e10501 0x3ca12cc06f0425) (w 0x1cdc12080150b6e 0x542db8740802b 0x8b200ac42f0e6e 0x5600a800f04b2)) (q (w 0x8b6134841300bd 0x1ac400a84450c31 0x83200ac715085e 0x8362db806f076a) (w 0x16dc03783b504c9 0x84e00a82130e6e 0x84c0d9820d05b9 0xed4105420d802a))) (q (q (w 0x6cc16a8219002a 0x4200ac213041a 0x84c378801504e2 0xa34220822c802b) (w 0xc3418c842f0de2 0x142c07c4015802a 0x11d40f8847c81f3 0x11940d781928367)) (q (w 0x8142ce86e701ce 0x58c20b802d0a06 0x3e419681b307f2 0x14f422382a90cf6) (w 0xf943aa80c703d2 0x9441bf8675049e 0xe4c02281c10ac6 0xb633682630cee))))))) (q (q (q (q (q (q (w 0x39c2ce82331149 0xb40bd83d30266 0x37a016c04504a2 0xd1c23a4163818e) (w 0x41c22786108367 0x52e0a58344820f 0x15ca0f8c8730e71 0x18c0d582210fbe)) (q (w 0x5c415186a70e1e 0x52c18182e50d8e 0x7c435841718666 0x3220b8c44d02e2) (w 0x5c434c85c3052e 0x8160da851c83e3 0x7c42b982e50296 0x6c2b941f18356))) (q (q (w 0x82e17e830b0037 0x45436381550e9a 0x32c2e182e50296 0x123c36341158d4e) (w 0x15cc284821f0bce 0x32406585c3052e 0x1a9c08a814b05ca 0x18840b8869903e2)) (q (w 0xc0c34c41158886 0x1d4408e82d30a76 0x43c28084ff097a 0x7c3178698823b) (w 0x55642a86cf0d9a 0x1a620b8c30b0c4d 0x1e1c3638171042e 0xc2c16987510a46)))) (q (q (q (w 0x1b3c35385c302aa 0x47429b415590aa 0x8bc04180d9005e 0x68405f8073037a) (w 0xa0c10881550ae6 0xea40cd80f50b86 0x2bc16840f58d4e 0x4743f28698823b)) (q (w 0x129427687df0ae6 0x18c0d0822f0416 0x1a9c108810f01ea 0x1a2442a86cf0356) (w 0x87207ac621022a 0x1374071874100da 0xd0407580f50bce 0x18842e1828305ce))) (q (q (w 0x18dc27c874081eb 0xbbc34c80cb040e 0x3d608a868901ea 0x11c15c804f1091) (w 0xa2c323813902ab 0x23c408282e700a2 0x13e4138819b11ee 0x1a6406580890c6e)) (q (w 0x4162e1824105de 0x14414581550c8d 0x32c138808911ee 0xb9c09c81370b86) (w 0x33c315857280a3 0x1a6419b808500c6 0x215436780a500a2 0x4de12080a5020a))))) (q (q (q (q (w 0x2ac05f80c30ae5 0x14434c8337026e 0x41412088550d9e 0x216c1ad4051814a) (w 0x29408282db065a 0x31c2a582a50156 0x2fc2b9830500ce 0x14431b80cb0d32)) (q (w 0x1c4c097405189f2 0xd6c36684ed0e1a 0x19c05583370a72 0x2fc2b98851060a) (w 0x1a64063854b054a 0x29408280510196 0x14608a86210d12 0x30e038806b04c9))) (q (q (w 0xa42082c44f0c25 0x10641bb41158732 0x1a0412b8104825f 0x1ca2082c6890002) (w 0xa9417782110222 0x4de38687128223 0x9720aac4450209 0x169c082868710e6)) (q (w 0x6d43114171820a 0x2fc00e41bd8ab6 0x82e151827283e3 0xb32077c0ef0475) (w 0x114408241438286 0x1a52106c445003e 0x191a109c6470002 0x39c0c942178672)))) (q (q (q (w 0xe5409784e48433 0x1842097c7130422 0x7442ba421f9136 0x1f2c30841d183d2) (w 0x8b605983e88443 0x1fe106807f0c25 0x69439f84330429 0x10d436a84550a1e)) (q (w 0x6940b883ad00fe 0x18d40aa861280ff 0x1fc0338565017e 0x16aa03fc4350cd2) (w 0x1a34106c45310aa 0x856082843f020a 0x21a12bc4450d31 0x98603d825985f6))) (q (q (w 0x21a134c4410d21 0x4cc021427380ee 0x9f613186988267 0x102413c4287887e) (w 0xf7c14f84770816 0x5241a082870d3a 0x1413981cb007e 0x1dc3f2821500ee)) (q (w 0x9ac0ac83d684e7 0x98c3a0833f01be 0x81c0f3849b022e 0x10fc2e941178196) (w 0x32c1038741022e 0x6ec0c9411784c6 0x1a7442a886284f3 0x9cc08b8287887e)))))) (q (q (q (q (q (w 0x9cc08b827d042a 0xa1c34c4117842a 0x32c31b427384c6 0x45e10a811704e6) (w 0x183a139c07304f1 0x9e61d683b102a2 0x166402381630aa5 0xa94059878e84fb)) (q (w 0x19429a81e90ab6 0x72c01d8273035e 0x185a00bc2f5002e 0x184430f80d70356) (w 0xbd400b806504fa 0x36413340178c1e 0x1b43d3821d09ca 0x10fc2e9867b0d56))) (q (q (w 0x63a01dc2790da6 0x7240e840d780da 0x54406b803b05fa 0x31c253849d0826) (w 0x5240e58065008e 0x5140ea81d90356 0xd4c00b885f0332 0x5e22d804308a6)) (q (w 0xee30787b102a5 0x1cc05a88850151 0x2c42ad857b087e 0x5ac04e80ab0166) (w 0x206c1c6861f07f2 0x186204ec2a50336 0xec04e80a98882 0x87c3088535054a)))) (q (q (q (w 0x94369819b0c1e 0x98401a80230042 0x10c13c80170016 0x2a200bc02f08b6) (w 0x7540ae40218e2a 0xe4010819b0332 0x45c10a8445002e 0x9241ec88a4802f)) (q (w 0x104c03b807b047e 0x217c0a880870356 0xb7a010c24108a6 0x63c178823300a6) (w 0x18c03b806d0e4e 0x3aa011c599010e 0x2bc01140258292 0x7042ad857b060e))) (q (q (w 0x85401084450df6 0x19ba010c017022e 0x13b438684410c8a 0xd642a86188047) (w 0x14e22284410486 0x19ec04ec8550c21 0x2d603d843f088a 0x2bc2c681991109)) (q (w 0xd74222843f02fe 0x85419680b510b6 0x7a401086d300c6 0x1ee08b807300f6) (w 0x1ee03d82db0429 0x18440cc81d91085 0x47a05ac44500ca 0x31c04140d78f8e))))) (q (q (q (q (w 0xcc02a40eb81ae 0x5fc29a809902d6 0x12c430f846910aa 0xd8c3c784f710b6) (w 0x22c05580bf018e 0x183c18182f101d6 0xb14125405590aa 0x14d415280330076)) (q (w 0x15406f81630156 0x110442a860f0c32 0x2d418182f10ce6 0xee021844504f2) (w 0x54a02ac0b90105 0x153c3ad82a50066 0x2ec21f830305e2 0xec04181ab018e))) (q (q (w 0x1ec05a844504f2 0x10c08b80170042 0x860d0822e802f 0x16cc0fc4017802e) (w 0x2fc13980e307be 0xee06280730376 0xb84204840b0479 0x14ac3c6407b88fa)) (q (w 0x1ec04cc32d0696 0x3140d7834103d6 0x7e203dc24f045e 0x64c071812907be) (w 0x20c01b804100f6 0x684117803b03d2 0x93c36980c502da 0x19340f3407b80ca)))) (q (q (q (w 0x1ee03d807700da 0x2d622282cd0c21 0x35c1b184ed0e1a 0x8c1ae40eb8da6) (w 0xbc4016866e8047 0x5a416f832d0046 0x31403287330356 0x1e3a011c08700c6)) (q (w 0x1e82016c0ab035e 0xb407486eb088a 0x35c1b180eb00c6 0x79a016c0ab0da6) (w 0x31612888df00ee 0x94405580770045 0x31c01688df008a 0x8bc01d81e900f6))) (q (q (w 0x8e42a80650342 0x6ac07387331149 0x1141e982bf0eae 0x262016c24104a2) (w 0xee2a381e9035e 0x38c0b183cd0622 0x1b4c0d0822f01aa 0x1ee0328023005a)) (q (w 0x1ec3ab83bf00a5 0x45c00b82150046 0x8f40e9870480a7 0xb741f688f70126) (w 0xc8c0078061079a 0x1cd442a8053006e 0x8c016848902f6 0x85400b811700ca))))))))) (q (q (q (q (q (q (q (q (w 0x58c1e6803a80a7 0x1403b80250432 0x8bc01686d300a6 0x19410a80230342) (w 0x282011c117002e 0x74403981bb017e 0x9617e8353093a 0x8c2a9875d0485)) (q (w 0xcdc07c4017802e 0x8bc01285730a96 0x1b3c06385890d4e 0x6ac0d0841b0026) (w 0x98c12780450df6 0x198a011c0650482 0xbbc3a640258282 0x9413186770d4e))) (q (q (w 0x45c00b802300ca 0x13e401b81e68047 0x2e437d82070077 0x15c4276811d0b0e) (w 0xbbc1088013113e 0xa9c33a86a50d96 0x19400b80230d8e 0x5c0df81ab022e)) (q (w 0x68400981d08047 0x8e08b80650046 0x1624029c44b01e9 0x266225882a80f7) (w 0x198c032867700a6 0x8c01682630d9e 0x8e0328017042a 0x1d02016c0a50131)))) (q (q (q (w 0x1a9a04cc60b040e 0x29600b80a18356 0x188201fc03f010d 0x3561a0844b0506) (w 0xfc33140e38b86 0x19dc02a858900a6 0x5c07180650396 0x1ccc16e403f80ee)) (q (w 0x1562e180538cc6 0xbbc10882a50e9d 0xc14059805501c7 0x64c2b9806300da) (w 0x19433b811704e6 0x14a073c017042a 0x15cc18280b301c6 0x45c031807300da))) (q (q (w 0x85403286770b86 0x5c367803f0a96 0x6a029c087014a 0x44200dc2fd060a) (w 0xbe416d40738752 0x2e404740b391b6 0x2fc3a080610166 0x1cc33180990072)) (q (w 0x39c078813900a6 0x19433b801b0086 0xdc410a86cf007e 0x152c08b8023014a) (w 0x1b3c2e180d5002e 0xb4367401b802e 0x264331807b002e 0x19433b801b018e))))) (q (q (q (q (w 0x98c00b86cf007e 0x98c42a884e8037 0x13e40fb84768047 0x8c204814907be) (w 0xb613185c30682 0x184016889d04c9 0xd2c1a381db0126 0x170c01180f70376)) (q (w 0x85400d82db04c6 0x1cc40784023802e 0x24c0d5813903a6 0x78a016c48900c2) (w 0x8201cc4ed0e1a 0x31c070403f8606 0x140c1f9854a80a7 0xe8c1f28875018e))) (q (q (w 0x1a9c06c808b0086 0x3bc11d81cb0432 0x1efc049407b80ee 0x31403680610326) (w 0x96c33180550466 0x6ac38082dd0d4e 0x4c363807b07da 0x98c0328677037e)) (q (w 0x45c00b801b0046 0xfb40164061842a 0x37c05c80130e82 0x21a016c2630b86) (w 0xb60c9802d0396 0xb403b806d0e81 0x2402a402d84c6 0xe41ad406d8006)))) (q (q (q (w 0x6b201cc2df065a 0x4bc35380ed07be 0xa9401c82390d62 0x6fc06c806d05de) (w 0x58c2a580ab0912 0x2400983ed0122 0x19433b803f005a 0x18c05c81170046)) (q (w 0x98c2e1806101be 0x4e00b82150036 0xcc12282110141 0x8e4015822b0086) (w 0xbbc1528039044a 0x4c02a80630482 0x152c05581bf0102 0xb4004800302c6))) (q (q (w 0x8c0328677007e 0x170c03080df022e 0x5c10a801b04c6 0x8c030802d04b2) (w 0x2610a80170036 0x1842009c8551079 0xe1429a4017888a 0x150200dc6150af6)) (q (w 0x14ac2c18567015a 0xae01b80428047 0x32400484430025 0x2032004c2630012) (w 0x15da009c00110aa 0x1f6a016c56b088e 0x4e0098001089a 0x114c234814f0049)))))) (q (q (q (q (q (w 0x443240258592 0x3641138374806f 0x1aac086830307ca 0x11424387e10d3a) (w 0x10b400083d50e12 0xdc2298013020a 0x24429813b004a 0x94a01bc195054e)) (q (w 0x124c33384870372 0x2422d82c90002 0x22201cc025006e 0x97c0da8577017e) (w 0x1f84355810d01b2 0xf543848045090e 0x2421680250072 0x114c00981050002))) (q (q (w 0x9601b8195054e 0x2fc30580c30109 0x1a7a01cc0010926 0xe4227856b055a) (w 0x121c136886d00be 0x4004842d0b3e 0x104c2298013020a 0x199c24381568073)) (q (w 0xdc15384130072 0x9622580250086 0x235a01bc16f0111 0x29c31240398806) (w 0x19c1e5403f8cce 0x13e40794055836a 0x1b601b845880c3 0x114c0098105090e)))) (q (q (q (w 0x29c3d440778002 0x9403b803f0002 0xfe2298013020a 0x18631b837900c1) (w 0x4c0828001007e 0x78201fc2a708a6 0x21543338077866e 0x19642b0857f01ae)) (q (w 0xa9c20980090c1e 0xaa4223854480f7 0x111c2b5408183c2 0x23c040879e811f) (w 0x400482db065a 0x32c05f80c7054e 0x4c082803f0156 0x62c466408188a6))) (q (q (w 0x36406e87bd0086 0x6d423280550a42 0x15dc1f283910606 0x1ad4355854f0d3a) (w 0x400488550102 0x31c03d842d054e 0x2ac06580bf0172 0x1c2a02ac025007e)) (q (w 0xf2c31280dd090e 0x185c0de852d088e 0x2fc21680550c32 0x241538025007e) (w 0x96229845b0002 0x10b42a1822d0ad1 0x1560008060807f 0x1a4151803f017e))))) (q (q (q (q (w 0x114c00981050012 0xfe01282ef0482 0x10b402180730d55 0xc0c01286cb0dc6) (w 0x15a40c081fa80c3 0x13bc26287290422 0x10c42a802306b6 0x2441886e3050a)) (q (w 0xc0c17783530926 0x11641c7842d054a 0x121c16d832d028e 0x114c00981050002) (w 0x19c09b4023804a 0x6e41ad857109da 0x161c0ab86a50162 0xb6c0a3832d0046))) (q (q (w 0xa940308487085a 0x41400084930012 0xbbc12084530026 0x8e01f8303004a) (w 0x14d414282750a51 0x10c42a88310422 0x10b437184590a86 0x15142a4854f092e)) (q (w 0x124c004803f0046 0x79a011c0250002 0x41bc84f900a6 0x94120803f818e) (w 0x114c00981050046 0x18624b806c80a7 0x401180c700a6 0x8e2298013020a)))) (q (q (q (w 0x4c082800100c1 0x1a72029c0c708a6 0xda030c499090e 0x1164000869d0196) (w 0x4c082802300c2 0x45434b403788a6 0x6e434885670d1e 0x240ab80370c86)) (q (w 0x9412080010926 0x4140118061085a 0x159a01bc4530026 0x1a3c14282110092) (w 0x2424986431062 0x10c2168459004a 0x18400080370dc6 0x114c00981050046))) (q (q (w 0x37401980fa8047 0x1d6c0e2854f0c4a 0x146c01186b50d56 0xdc37180530086) (w 0x4140048001085a 0x9412084530026 0xc8415b88f48047 0x9c441182130067)) (q (w 0x192c22786910ad6 0x125c00480010092 0x4c08286e30086 0xde012821108a6) (w 0x12434280330ab5 0x185406582711046 0x940048211006e 0x4371851b0086))))))) (q (q (q (q (q (q (w 0x114c0098105092e 0x208422783c68067 0x146c22c84130066 0x41424b80010dc6) (w 0xf1a019c4530026 0x118201bc4130896 0x80c20c81af0a42 0x14d44448125018e)) (q (w 0xc0c01b80730896 0x1164021851b0066 0x420984970dc6 0x114c00981050012) (w 0x1aba019c023004a 0x1ea4227869100d2 0x43c0ab84990a36 0x114c00981050002))) (q (q (w 0xcc01180250482 0x1262258022806f 0x2e437d83790075 0x41bc403b8002) (w 0xb441a81ec80a7 0x111c32681e70956 0x11a400080090196 0x90402980330046)) (q (w 0x8442298013020a 0x941d080370086 0x4543258054805b 0x24034802d0d22) (w 0x114c00981050002 0xa52016c0250482 0x904181833701ae 0x32c093880a80a7)))) (q (q (q (w 0xabc01f80530d2e 0x124016861f0b0e 0x401b80430076 0x9042298013020a) (w 0x4e0198023004a 0x111c000842d0d3d 0xd9a009c0230026 0x8e009842b0002)) (q (w 0x435988550451 0x8c36880130856 0x232009c0130856 0x4e2298013020e) (w 0x1192011c6370135 0x4a012c1b5060e 0x2a43104013885e 0x63c00981ef0f36))) (q (q (w 0x217c0c7402d8926 0x1ff416140338c1a 0x2c44e802d05ba 0xb606680130066) (w 0xb400984450ed1 0x412b4037913a 0xee43881d90c2a 0xfe19483170d09)) (q (w 0x18b4019801308cd 0xcc009824c8067 0x12600983e68067 0x122029c45102a9) (w 0x1af4004400f801e 0x15603e81968093 0xc92030c34910ed 0xe9412a406985ea))))) (q (q (q (q (w 0x1ce177820a80db 0x10a03dc1730085 0x5ec021407d82ea 0x2361dc80428103) (w 0x10a047c3bf0085 0x48c0214091878a 0x10602080428127 0x10a022c0450085)) (q (w 0x3f4021403d807a 0x28607f80428133 0x10a052c1030085 0x4c402140ad81ca) (w 0x2ce08781088087 0x11a061c10f0215 0x6940044047821e 0x3260d381b6818b))) (q (q (w 0x672059c15b0165 0xcf410b40d5814a 0x386052879a81bf 0xca071c03d0201) (w 0x38c3bd80890056 0x18dc035803281cb 0x39e05f808509f2 0x88a074c02b006d)) (q (w 0xca075c2dd11ee 0xd3408c40ed80de 0x182a077c68f0d2e 0x3c63ef837b017e) (w 0x3ce220803b0d21 0x1854052c0a50335 0x3d622084450d22 0x83c07781af03e1)))) (q (q (q (w 0x1d4193843905aa 0xbcc33584350d36 0xfb437440ef8cb2 0x3cc07782690dca) (w 0x3be07882eb0cfa 0x3bc078c0130d31 0x6d421a869a81df 0x3e621c868e81ef)) (q (w 0x1a5c21a869b027a 0x1a642b380f70076 0x110434c403b8002 0x3bc01d86910026) (w 0x1c5432c403b8012 0x434c86d505e6 0x3c4134803b0cd6 0x6009869901ea))) (q (q (w 0xde00182fb006d 0x30a001c00301d1 0xee0cd819902b6 0x1dec0638047010d) (w 0x12431a40c38066 0x38433581a51116 0x10cc34781a1086a 0x14005800e8093)) (q (w 0x19c1828744800b 0xf22005c2f1034a 0x1104359400f888a 0x3a62218170818f) (w 0x3be06387070b45 0x3c600584330d55 0x3d622288550c3d 0x1c00680110065)))))) (q (q (q (q (q (w 0x360658202800f 0x235a008c3f50849 0xdac00340f7836a 0x39606580e481f7) (w 0x3ee411811301f5 0xf6015803d0065 0x53402e802700ad 0x10403e81330086)) (q (w 0x15e3be85028087 0xcd202ec20f113d 0x1ec0fa407d8536 0xa140e380bf01fb) (w 0x110401a40ff8902 0x7e40b28386806b 0xd622280348203 0x1922081c8550c29))) (q (q (w 0x4160fc8165104e 0x7ca083c2f10001 0x1cec02f41098886 0x24402288af00c2) (w 0x87c3f1405f8462 0x18622d86150f62 0x8842bd80af0e9d 0x3fc435852d0ab6)) (q (w 0x183c3d886230546 0x188c21980050c3e 0x24601a80e1020e 0x196430a80490d35) (w 0x1b72024c0350122 0x185c030806d0306 0x186307861f0606 0x15c38681850169)))) (q (q (q (w 0x11b423781050a06 0x15c07e828480af 0xd4002840907c2 0x24c0444057817e) (w 0x174479406d83f2 0x10c00d84ed0dd6 0x41c13581df015a 0xd404680bf0606)) (q (w 0x2841f0806c8037 0x1152021c0bf0712 0x102402b83e10202 0x184046801b0086) (w 0xa8c102855b017e 0x1430f860f0756 0x1241818107006a 0x185200dc03501c2))) (q (q (w 0x111401a801b01c2 0x16aa00dc03500be 0x6c01a845301c2 0x6cc06880068037) (w 0x3a2021c4010912 0x122421380430826 0x6c040808f0802 0x190c084401b806a)) (q (w 0x10a00dc01b0093 0x1224200808f084e 0x6c00440438102 0xd407080168037) (w 0xfc051401b8036 0x36c005855b017e 0x9ec21984810c2e 0x11542878035000a))))) (q (q (q (q (w 0x6c0d28107075a 0x59c09040578c2a 0x136c0a184c10062 0xc604a807d065e) (w 0xcb403987150c1d 0x185402b862305b6 0x115428b84f3006a 0x6c0d28107075a)) (q (w 0x13605e804c80af 0xc202bc85500ad 0x118432281b10312 0x4b403982a30052) (w 0x1b9c3868519097a 0x1ef428b84f30a1e 0x6941d684550a2a 0x111402b40298606))) (q (q (w 0x24106864301ea 0xfda018c445013a 0x6642ad405783b2 0xd1c20f800701a6) (w 0x5c443d813f065a 0x9bc0a580310826 0x7942c5405f8206 0x165c3d581fe80c3)) (q (w 0x15ac244836480db 0x188c02f806080e7 0x17c44240618042 0x18443d802108d2) (w 0x186202fc8550062 0x6943c2844100e6 0xc40ac801b000a 0x1ca030c05f0012)))) (q (q (q (w 0x1e1401880050882 0x1b4054801b034a 0x1b9c279835d0156 0x69422a850f0a2e) (w 0x1224196801b000a 0x3cc00483030062 0x41c018805f00c2 0xfc05b405f888a)) (q (w 0x2c0ec85470ab6 0x1409f8433001e 0x2e01080310036 0x156a007c1d90c45) (w 0x7642c680d3083e 0x2c1968347000e 0x3c09f802108d2 0x76430a400b8062))) (q (q (w 0x203a005c05f0016 0x151c0ee855b02f2 0x6943c2848903b2 0x24018801b000a) (w 0x9ac28680108043 0xc400283590532 0x1c2398471065a 0x1152008c3470692)) (q (w 0x442778511018a 0x3cc00d83030042 0x17c08380310016 0xf3c0c380b28017) (w 0x5c4222800a8023 0x12422180310826 0xe740a886188017 0xc4209801b0762)))))))) (q (q (q (q (q (q (w 0x185c00888708043 0xe9c018802110e6 0x5c222801b0016 0x1114307400b90aa) (w 0x5e03a804c8023 0x22c00dc0790065 0x10d42d14021819a 0x10d400540318016)) (q (w 0x12606a80ea807f 0xc40ca803f001e 0x4ac2ad400f8482 0xcfc30a832d0736) (w 0xb2018c00b05b6 0x14d42ad804100aa 0xbd401880b1015e 0x2c2348615110a))) (q (q (w 0xb6c1a38349067e 0x104010400f801e 0x3a010c0ab0a56 0x764024400f888a) (w 0x3e0078241005b 0x3e00780650015 0x2c03484350d91 0x1aa2018c2db065a)) (q (w 0x5c21c81af0c82 0x2bc2a68575046a 0x11a421a887d0556 0xd241a38007065a) (w 0x143c16d800b0062 0x69422a851709e6 0xc617a800f0762 0x10e40d786410d49)))) (q (q (q (w 0x35c17e8571002e 0x1a41b0835d0736 0xd1c003832d0016 0x143c12082db0692) (w 0x69422a851709e6 0xc417a800f0762 0x15b421c8568802f 0x22cc2c3403f8ae2)) (q (w 0xfa020c0af060e 0x104287800b01ce 0x145c2798031002e 0x3c1d881a508aa) (w 0xb6c196834b05ea 0x3ba00bc00b00ca 0x2c21a841310fe 0xf82018c01708d2))) (q (q (w 0xb5400e827f00b2 0x142448075017e 0x15c222855a803b 0x2c00e852902fa) (w 0x9041a48347000e 0xd8415282990736 0x145c279835d05fa 0x3c1d881a508aa)) (q (w 0x122416d832d05ea 0x72018c031002e 0x76193807504ee 0x10942b483e302c1) (w 0x113c2b584010872 0x143c00580af0ab6 0xbd41d881a508aa 0xfc2228884807f))))) (q (q (q (q (w 0x14ac15d817d00ae 0xd2c0058469003a 0xb6c1a48347000e 0x5c244800f0482) (w 0x5e00580650062 0x3cc34b856d01f1 0x143c21a869b0063 0x2c03281a508aa)) (q (w 0x5c000800f0762 0x42007c2db067e 0xca008c00f005a 0x4402280cd026a) (w 0x31a008c00b0006 0x10d400786650e2a 0x215430740178016 0x1a7a016c00f088a))) (q (q (w 0x10e438a813d0882 0x11042b5403f8016 0x12c38a803f036a 0x1c007841b005a) (w 0x2c16d8349068e 0xfe06e84c2805b 0x742b084390cb6 0xb6c1a48347000e)) (q (w 0xb400581a5001e 0x3c2068034801f 0x1c0088017005a 0x1416d8349068e) (w 0x143a007c00b00ca 0x1a6c00084550062 0xcfc007800b086a 0x3e2000c1a505b6)))) (q (q (q (w 0xcfc0058001074e 0x194008800f05b6 0x3e12180018016 0x422280a50c49) (w 0x19ea008c00f087e 0x1c42e94017839e 0x405d401d80d6 0xc60008842805b)) (q (w 0x6740fc80990841 0x7f201ac00503ae 0xa41b180ab0b1a 0x114c368849d0606) (w 0x115428b84f306a6 0x7343698011034a 0x1b2c151862505ae 0xa600280010cce))) (q (q (w 0x18c2a7802f0e05 0x1d6c44586511002 0x1b2c01484330d56 0x145c26b80010cce) (w 0x1b4c00881a508aa 0x205c42b4029887e 0x421f850f002e 0x1b4c00881a508aa)) (q (w 0xbc44740178052 0x36400e80830336 0xecc1f7837d0436 0x174355800f073e) (w 0x2fc1b9887f10de 0x11542878519097a 0x5c31280970826 0x43698011034a)))))) (q (q (q (q (w 0x16016843f000a 0x15dc10280f10da1 0x1b4c0088005087e 0x1601884450002) (w 0x46037889d0065 0x5e15882b9000d 0x15ca00ec72d0d99 0x1a64182802981ce)) (q (w 0x4ac33b401d803a 0x7418385730606 0x38c076401d8d32 0xac044402d8006) (w 0x19dc1858573019e 0x1b340658085005a 0x8a015c01d003e 0x5406580790022))) (q (q (w 0x7c366830b0cee 0x126c07d4011803a 0x131c20c82090d8e 0x1a9c3c183a901ba) (w 0x4416a8439041e 0x6d433b80150cc6 0x1b3406582fd0616 0x74015809f003e)) (q (w 0x5632188368023 0x4600980110051 0x2e401a807b05cd 0x760ca80510b12) (w 0x1624057880706b5 0x89422586cf10d6 0x1c3426a84ed0f82 0x10cc353871309ca)))) (q (q (w 0x19c177801d0c42 0xa8c2b980110e5a 0x7634c86c70cc6 0x1884011c0511049) (w 0xa639686630896 0x67c015c88b076d 0x10d433b806700a2 0xa4367886b0b12)) (w 0x763318573003a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17114521721),(1,118211795279912),(2,64987585124560023898038325),(3,14631420108),(4,52),(5,17114497145),(6,140752589390000),(7,15436800121),(8,118205553811509),(9,249),(10,1117016417075396663),(11,123709689569425),(12,120960574365829),(13,117107988775046),(14,5132063720527172452481658419871797),(15,16980386007),(16,64381129768241511430160417),(17,74960152864916675955703861),(18,14020088505352818434077),(19,113260906135695),(21,5132063684254269029599973086666772),(27,14430150791),(28,4612068857384821760029),(29,126456119214121),(30,9799016488),(31,37782658542140004776615965),(33,1148550411634532392),(35,7379346223155702169641),(40,74957828417530803249389599),(41,1753143),(59,314474552489378214395135647773),(63,77078356016770753403199529),(64,16174686248),(77,126458267238534),(79,15099961385),(82,15503646760),(83,118210990366880),(91,139104395952301),(96,8117526771316441645188),(97,7859213776698597212201),(100,9298019304593834606645),(111,9150598493086072537208),(114,15101239336),(115,1761437),(123,11363757346091507818525),(125,9445818456958974992544),(141,1144037465621373086),(149,1745053),(175,1040449725718061169),(184,140202094755926),(209,1116992766971650089),(212,1031448024021835924),(225,17047404665),(258,562998337637621789),(291,1761375),(302,15436791929),(312,15101288663),(320,1711436584387518493),(371,1499308),(393,9335169515514951745656),(423,9371954918371362455710),(565,139652339015766),(598,3547445),(607,4612082381927867457556),(625,1499295),(633,3514721),(636,1310853),(681,17047142521),(727,139653010104416),(795,14429716615),(801,17114603735),(809,37783101282014371540017193),(893,1302664),(896,17114521759),(906,15503909065),(908,15101255839),(917,139104864895060),(962,562996686424023069),(987,1144019320927789214),(1023,1878060425221546020),(1051,139654620708919),(1052,139654621479032),(1053,136354877923448),(1062,136351656640615),(1063,136354878374008),(1066,2089143),(1133,1302676),(1147,1761487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x1bec46d806f0079 0xb6123835e8053 0xf94012852309e6 0xa401084390d4e) (w 0xa8c2b980110006 0x1b1c34c86cd0cc6 0x1b3417782048007 0x198c00186770d32)) (q (w 0x20ea001c01d0ae6 0x2bc03b402182be 0x940108588804b 0x1a6433182a30d9a) (w 0xbbc25f40218ae6 0x6d4010867700ce 0x198c34c86cd0ae6 0x1ffc276802c8043))) (q (q (w 0x10e435380dd07ca 0x443808589015e 0x1a6436682a30ae6 0x843678663075e) (w 0x1e1442a81a2804b 0x8436780250cee 0x15cc00e86cd0006 0x215442640038d8e)) (q (w 0x1c5435884470d9e 0x19da001c003003b 0x162400a805101ca 0xb6a010c6630e32) (w 0x19dc03181a901be 0x12b40da80f7031a 0x194c23086a70a4a 0x1b340da8021013e)))) (q (q (q (w 0x15cc3638011003e 0x5431040118006 0xc00880cb014e 0xc02188368007) (w 0x1cac033802a8023 0x1a9a00ac6630ae6 0x1a642b98439007e 0x1e1433b40218d9a)) (q (w 0x68c00a86cd0042 0x15cc310884f0022 0x5601b809a8023 0x54010c0230ced) (w 0x2da00ac1950cc6 0xd3c00c40238626 0x18c06188db010e 0xa0429284ad0322))) (q (q (w 0xb6c47b80370d32 0x8c3668855036a 0x10e447b86a701ba 0xb9c00180a50ae6) (w 0x440ca8021002a 0x1edc06440118cc6 0x2041008719001a 0x3624d80cb003e)) (q (w 0x6d4006809f0071 0x126c07d86770ae6 0x1b3432180cb0006 0x1622006c011003e) (w 0x340ca871900a2 0x32c24d80fb0cee 0x7433180030022 0x20e4001c01301ce))))) (q (q (q (q (w 0xe0018052801b 0x3400188550c41 0x36037801a8007 0x1114001c0130005) (w 0x4e21f80028023 0x189200ac1710d19 0x199a00dc6130002 0x154a00ec6570002)) (q (w 0x110c001401f8002 0x84052801a8043 0xc21f80030022 0x6e00581c28023) (w 0x3c001801104b9 0xa008c0030022 0x3c001401f803e 0x64043400f8e2a))) (q (q (w 0x46c1a7800d0182 0x1416d803711ee 0x3c001800106a6 0xc00085ae800b) (w 0x13c02d4001800a 0x8dc0bb8027000e 0xb7401d82e70336 0x22431b8047002e)) (q (w 0x4065827109f2 0x138c00f800f0022 0x10fc00e4001803e 0xb5c00780010762) (w 0x1a32000c0030022 0x4c00a400580fe 0x4c00240078002 0x434580030022)))) (q (q (w 0x40958564800b 0x34005846a801b 0x19fa005c0010006 0x69400386530872) (w 0x6d400080030022 0xc00d80050016 0x2400184430002 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 (R Z1657 u92 92) 96),Z2837,Z4045⟩,⟨(R u76 Z602 76),(R u101 Z1938 101),(R u96 Z3294 96),Z4126⟩,⟨Z970,Z2335,Z3783,Z970⟩,⟨Z1288,Z2626,Z3970,Z1288⟩⟩,⟨⟨(R u65 Z115 65),Z1762,Z2906,Z4062⟩,⟨Z720,Z2025,Z3322,Z4142⟩,⟨Z1015,Z2370,Z3877,Z1015⟩,⟨Z1398,Z2659,Z3994,Z1398⟩⟩,⟨⟨(R u76 Z184 76),Z1818,(R u59 (R u57 Z3001 57) 59),Z4093⟩,⟨(R u76 Z816 76),Z2057,Z3524,Z4159⟩,⟨(R u85 Z1068 85),Z2415,Z3909,(R u85 Z1068 85)⟩,⟨(R u96 Z1538 96),Z2681,Z4011,(R u96 Z1538 96)⟩⟩,⟨⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4110⟩,⟨Z903,(R (R (R Z2222 u75 75) u105 105) u123 123),Z3708,Z903⟩,⟨(R u85 Z1170 85),(R Z2460 u64 64),Z3949,(R u85 Z1170 85)⟩,⟨Z1592,(R u101 (R u85 Z2742 85) 101),Z4028,Z1592⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u37 (R u1 Z1672 1) 37),Z2850,Z4049⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R u101 Z1985 101),(R u96 Z3299 96),Z4130⟩,⟨Z983,Z2346,Z3830,Z983⟩,⟨Z1305,(R (R Z2642 u113 113) u123 123),Z3978,Z1305⟩⟩,⟨⟨(R u65 Z127 65),Z1773,Z2911,Z4080⟩,⟨(R Z775 u75 75),Z2031,Z3333,Z4146⟩,⟨Z1027,Z2375,Z3896,Z1027⟩,⟨(R u85 Z1481 85),Z2663,Z3998,(R u85 Z1481 85)⟩⟩,⟨⟨Z247,Z1842,(R u59 (R u57 Z3011 57) 59),Z4097⟩,⟨(R u76 Z821 76),Z2117,Z3569,Z4163⟩,⟨(R u85 Z1104 85),Z2425,Z3914,(R u85 Z1104 85)⟩,⟨Z1543,Z2685,Z4015,Z1543⟩⟩,⟨⟨Z479,(R u101 Z1892 101),Z3211,Z4114⟩,⟨Z924,Z2228,Z3715,Z924⟩,⟨Z1195,Z2465,Z3953,Z1195⟩,⟨(R u96 Z1634 96),Z2768,Z4032,(R u96 Z1634 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1726,Z2858,Z4054⟩,⟨(R Z666 u69 69),(R u101 Z1995 101),(R u96 Z3305 96),Z4134⟩,⟨Z1000,Z2359,Z3860,Z1000⟩,⟨(R (R Z1313 u25 25) u58 58),Z2648,Z3982,(R (R Z1313 u25 25) u58 58)⟩⟩,⟨⟨Z151,Z1799,(R u122 (R u121 Z2976 121) 122),Z4084⟩,⟨Z786,Z2046,Z3399,Z4151⟩,⟨(R Z1040 u92 92),Z2388,Z3900,(R Z1040 u92 92)⟩,⟨Z1507,Z2667,Z4002,Z1507⟩⟩,⟨⟨(R Z352 u69 69),Z1848,(R u59 (R u57 Z3015 57) 59),Z4101⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2142 u41 41) u58 58),Z3653,Z4167⟩,⟨(R u85 Z1111 85),Z2434,Z3940,(R u85 Z1111 85)⟩,⟨(R u96 Z1582 96),Z2691,Z4020,(R u96 Z1582 96)⟩⟩,⟨⟨(R u76 Z496 76),(R u101 Z1898 101),Z3247,Z4118⟩,⟨Z932,Z2235,Z3761,Z932⟩,⟨(R u96 Z1217 96),Z2541,Z3957,(R u96 Z1217 96)⟩,⟨(R u96 Z1642 96),Z2793,Z4037,(R u96 Z1642 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1753,Z2882,Z4058⟩,⟨Z688,Z2011,(R u96 Z3309 96),Z4138⟩,⟨Z1011,Z2366,Z3864,Z1011⟩,⟨(R (R (R (R Z1390 u75 75) u89 89) u92 92) u123 123),Z2653,Z3986,(R (R (R (R Z1390 u75 75) u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u76 Z176 76),Z1811,(R u122 (R u121 Z2980 121) 122),Z4088⟩,⟨(R u96 (R u76 Z809 76) 96),Z2052,Z3510,Z4155⟩,⟨(R u85 Z1062 85),Z2409,Z3905,(R u85 Z1062 85)⟩,⟨(R u96 Z1529 96),Z2677,Z4007,(R u96 Z1529 96)⟩⟩,⟨⟨Z401,(R Z1866 u108 108),(R (R (R Z3103 u92 92) u108 108) u123 123),Z4105⟩,⟨Z883,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3660,Z883⟩,⟨(R u85 Z1159 85),(R Z2456 u64 64),Z3944,(R u85 Z1159 85)⟩,⟨(R u96 Z1586 96),Z2695,Z4024,(R u96 Z1586 96)⟩⟩,⟨⟨(R u76 Z500 76),(R u101 Z1933 101),(R (R Z3260 u123 123) u125 125),Z4122⟩,⟨Z944,(R u101 Z2317 101),Z3776,Z944⟩,⟨(R u96 Z1223 96),(R (R Z2566 u49 49) u58 58),Z3963,(R u96 Z1223 96)⟩,⟨(R u96 (R Z1653 u92 92) 96),Z2806,Z4041,(R u96 (R Z1653 u92 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 (R Z1658 u92 92) 96),Z2840,Z4046⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R u101 Z1939 101),Z3295,Z4127⟩,⟨Z971,Z2341,Z3827,Z971⟩,⟨Z1299,Z2627,Z3972,Z1299⟩⟩,⟨⟨(R u65 Z117 65),Z1763,Z2907,Z4063⟩,⟨Z723,Z2028,Z3327,Z4143⟩,⟨Z1021,Z2371,Z3878,Z1021⟩,⟨Z1403,Z2660,Z3995,Z1403⟩⟩,⟨⟨(R u76 Z185 76),Z1839,(R u59 (R u57 Z3002 57) 59),Z4094⟩,⟨(R u96 Z817 96),Z2058,Z3564,Z4160⟩,⟨(R u85 Z1073 85),Z2416,Z3910,(R u85 Z1073 85)⟩,⟨(R u96 Z1540 96),Z2682,Z4012,(R u96 Z1540 96)⟩⟩,⟨⟨Z459,(R u101 Z1889 101),(R (R Z3183 u58 58) u61 61),Z4111⟩,⟨Z920,Z2224,Z3710,Z920⟩,⟨(R u85 Z1171 85),(R Z2461 u64 64),Z3950,(R u85 Z1171 85)⟩,⟨Z1597,Z2753,Z4029,Z1597⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 (R u65 Z1692 65) 101),Z2852,Z4051⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u101 Z1986 101),(R u96 Z3300 96),Z4131⟩,⟨Z985,Z2348,Z3831,Z985⟩,⟨(R (R Z1310 u25 25) u58 58),(R (R Z2644 u113 113) u123 123),Z3979,(R (R Z1310 u25 25) u58 58)⟩⟩,⟨⟨(R u65 Z130 65),Z1774,(R u122 (R u121 Z2973 121) 122),Z4081⟩,⟨Z777,Z2042,Z3337,Z4147⟩,⟨Z1034,Z2380,Z3897,Z1034⟩,⟨(R u85 Z1487 85),Z2664,Z3999,(R u85 Z1487 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1843,(R u59 (R u57 Z3012 57) 59),Z4098⟩,⟨(R u96 (R u76 Z822 76) 96),(R (R Z2138 u41 41) u58 58),Z3570,Z4164⟩,⟨(R u85 Z1106 85),Z2427,Z3915,(R u85 Z1106 85)⟩,⟨Z1551,Z2687,Z4016,Z1551⟩⟩,⟨⟨(R u76 Z486 76),(R u101 Z1894 101),(R (R Z3235 u61 61) u64 64),Z4115⟩,⟨Z926,Z2229,Z3756,Z926⟩,⟨Z1201,(R Z2484 u108 108),Z3954,Z1201⟩,⟨(R u96 Z1636 96),Z2770,Z4033,(R u96 Z1636 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1749,Z2859,Z4055⟩,⟨(R Z668 u69 69),(R u101 Z1996 101),(R u96 Z3306 96),Z4135⟩,⟨Z1001,Z2361,Z3861,Z1001⟩,⟨(R (R Z1335 u89 89) u92 92),Z2649,Z3983,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨Z160,Z1800,(R u122 (R u121 Z2977 121) 122),Z4085⟩,⟨Z792,Z2048,Z3456,Z4152⟩,⟨(R Z1041 u92 92),Z2389,Z3901,(R Z1041 u92 92)⟩,⟨Z1518,Z2674,Z4003,Z1518⟩⟩,⟨⟨Z353,Z1854,Z3052,Z4102⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2143 u58 58),Z3654,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1112 85),Z2435,Z3941,(R u85 Z1112 85)⟩,⟨(R u96 Z1583 96),Z2692,Z4021,(R u96 Z1583 96)⟩⟩,⟨⟨(R u76 Z497 76),(R u101 Z1901 101),Z3257,Z4119⟩,⟨Z934,Z2237,Z3762,Z934⟩,⟨(R u96 Z1219 96),(R (R Z2562 u49 49) u58 58),Z3958,(R u96 Z1219 96)⟩,⟨(R u96 Z1646 96),Z2794,Z4038,(R u96 Z1646 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1755,(R Z2884 u64 64),Z4059⟩,⟨Z694,Z2016,(R u96 Z3310 96),Z4139⟩,⟨Z1012,Z2367,Z3874,Z1012⟩,⟨(R (R (R (R Z1391 u75 75) u89 89) u92 92) u123 123),Z2655,Z3991,(R (R (R (R Z1391 u75 75) u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u76 Z178 76),Z1813,(R u122 (R u121 Z2981 121) 122),Z4089⟩,⟨(R u96 Z813 96),Z2053,Z3514,Z4156⟩,⟨(R u85 Z1064 85),Z2411,Z3906,(R u85 Z1064 85)⟩,⟨(R u96 Z1530 96),Z2678,Z4008,(R u96 Z1530 96)⟩⟩,⟨⟨Z403,(R Z1868 u108 108),Z3158,Z4106⟩,⟨Z894,(R (R (R (R Z2219 u75 75) u105 105) u108 108) u123 123),Z3665,Z894⟩,⟨(R u85 Z1166 85),Z2457,Z3945,(R u85 Z1166 85)⟩,⟨(R u96 Z1587 96),Z2696,Z4025,(R u96 Z1587 96)⟩⟩,⟨⟨(R u76 Z501 76),(R u101 Z1934 101),(R Z3262 u123 123),Z4123⟩,⟨Z945,(R (R Z2325 u105 105) u125 125),Z3778,Z945⟩,⟨(R u96 Z1226 96),(R Z2567 u58 58),Z3965,(R u96 Z1226 96)⟩,⟨(R u96 (R Z1654 u92 92) 96),Z2811,Z4042,(R u96 (R Z1654 u92 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1659,Z2841,Z4047⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R u101 Z1940 101),Z3296,Z4128⟩,⟨Z980,Z2342,Z3828,Z980⟩,⟨Z1300,Z2630,Z3973,Z1300⟩⟩,⟨⟨(R u65 Z118 65),Z1765,Z2909,Z4064⟩,⟨Z724,Z2029,Z3328,Z4144⟩,⟨Z1022,Z2372,Z3879,Z1022⟩,⟨Z1409,Z2661,Z3996,Z1409⟩⟩,⟨⟨(R u76 Z187 76),Z1840,(R u59 (R u57 Z3003 57) 59),Z4095⟩,⟨(R u96 Z819 96),Z2059,Z3566,Z4161⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2418,Z3911,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u96 Z1541 96),Z2683,Z4013,(R u96 Z1541 96)⟩⟩,⟨⟨Z469,(R u101 Z1890 101),(R (R Z3184 u58 58) u64 64),Z4112⟩,⟨Z922,Z2225,Z3712,Z922⟩,⟨Z1182,Z2463,Z3951,Z1182⟩,⟨Z1598,Z2764,Z4030,Z1598⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 (R u65 Z1698 65) 101),Z2855,Z4052⟩,⟨Z622,(R u101 Z1987 101),(R u96 Z3303 96),Z4132⟩,⟨Z988,Z2356,Z3832,Z988⟩,⟨(R (R Z1311 u25 25) u58 58),(R (R Z2646 u113 113) u123 123),Z3980,(R (R Z1311 u25 25) u58 58)⟩⟩,⟨⟨(R Z139 u75 75),Z1796,(R u122 (R u121 Z2974 121) 122),Z4082⟩,⟨Z779,Z2043,Z3339,Z4149⟩,⟨(R Z1036 u92 92),Z2382,Z3898,(R Z1036 u92 92)⟩,⟨(R (R Z1496 u89 89) u125 125),Z2665,Z4000,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z288,Z1844,(R u59 (R u57 Z3013 57) 59),Z4099⟩,⟨(R u96 Z823 96),(R (R Z2140 u41 41) u58 58),Z3613,Z4165⟩,⟨(R u85 Z1108 85),Z2430,Z3916,(R u85 Z1108 85)⟩,⟨Z1553,Z2688,Z4017,Z1553⟩⟩,⟨⟨(R u76 Z488 76),(R u101 Z1895 101),Z3245,Z4116⟩,⟨Z927,Z2231,Z3759,Z927⟩,⟨(R u96 Z1213 96),(R Z2486 u108 108),Z3955,(R u96 Z1213 96)⟩,⟨(R u96 Z1640 96),Z2790,Z4034,(R u96 Z1640 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1750,Z2875,Z4056⟩,⟨(R Z670 u69 69),(R u101 Z1998 101),Z3307,Z4136⟩,⟨Z1006,Z2362,Z3862,Z1006⟩,⟨Z1341,Z2650,Z3984,Z1341⟩⟩,⟨⟨(R u76 Z172 76),Z1801,(R u122 (R u121 Z2978 121) 122),Z4086⟩,⟨(R u76 Z804 76),Z2049,Z3458,Z4153⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2391,Z3902,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1519,Z2675,Z4004,Z1519⟩⟩,⟨⟨Z379,Z1863,(R (R Z3078 u58 58) u64 64),Z4103⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2165 u105 105) u108 108),Z3656,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1156 85),Z2448,Z3942,(R u85 Z1156 85)⟩,⟨(R u96 Z1584 96),Z2693,Z4022,(R u96 Z1584 96)⟩⟩,⟨⟨(R u76 Z498 76),(R u101 (R Z1904 u69 69) 101),(R (R Z3258 u123 123) u125 125),Z4120⟩,⟨Z936,Z2240,Z3763,Z936⟩,⟨Z1220,(R (R Z2563 u49 49) u58 58),Z3959,Z1220⟩,⟨(R u96 Z1647 96),Z2795,Z4039,(R u96 Z1647 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1756,(R Z2885 u64 64),Z4060⟩,⟨Z697,Z2017,Z3311,Z4140⟩,⟨Z1013,Z2368,Z3875,Z1013⟩,⟨(R (R (R Z1392 u75 75) u92 92) u123 123),Z2656,Z3992,(R (R (R Z1392 u75 75) u92 92) u123 123)⟩⟩,⟨⟨(R u76 Z181 76),Z1814,(R u122 (R u121 Z2982 121) 122),Z4090⟩,⟨(R u76 Z814 76),Z2054,Z3515,Z4157⟩,⟨(R u85 Z1065 85),Z2413,Z3907,(R u85 Z1065 85)⟩,⟨Z1532,Z2679,Z4009,Z1532⟩⟩,⟨⟨Z405,(R Z1869 u108 108),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4107⟩,⟨Z898,(R (R (R (R Z2220 u75 75) u105 105) u108 108) u123 123),Z3668,Z898⟩,⟨(R u85 Z1167 85),(R Z2458 u64 64),Z3947,(R u85 Z1167 85)⟩,⟨(R u96 Z1588 96),(R u37 (R u21 Z2716 21) 37),Z4026,(R u96 Z1588 96)⟩⟩,⟨⟨Z503,(R u101 Z1936 101),(R (R Z3263 u123 123) u125 125),Z4124⟩,⟨Z967,Z2329,Z3780,Z967⟩,⟨(R u96 Z1228 96),(R Z2590 u113 113),Z3967,(R u96 Z1228 96)⟩,⟨(R u96 (R Z1655 u92 92) 96),Z2812,Z4043,(R u96 (R Z1655 u92 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u37 (R u1 Z1666 1) 37),Z2849,Z4048⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R u101 Z1941 101),(R u96 Z3297 96),Z4129⟩,⟨Z982,Z2345,Z3829,Z982⟩,⟨Z1302,(R (R Z2641 u113 113) u123 123),Z3977,Z1302⟩⟩,⟨⟨(R u65 Z126 65),Z1770,Z2910,Z4079⟩,⟨Z760,Z2030,Z3331,Z4145⟩,⟨Z1025,Z2373,Z3882,Z1025⟩,⟨(R u85 Z1475 85),Z2662,Z3997,(R u85 Z1475 85)⟩⟩,⟨⟨Z190,Z1841,(R u59 (R u57 Z3010 57) 59),Z4096⟩,⟨(R u96 (R u76 Z820 76) 96),Z2060,Z3568,Z4162⟩,⟨(R u85 Z1103 85),Z2420,Z3913,(R u85 Z1103 85)⟩,⟨(R u96 Z1542 96),Z2684,Z4014,(R u96 Z1542 96)⟩⟩,⟨⟨Z478,(R u101 Z1891 101),(R Z3208 u125 125),Z4113⟩,⟨Z923,Z2226,Z3713,Z923⟩,⟨Z1189,Z2464,Z3952,Z1189⟩,⟨Z1605,Z2767,Z4031,Z1605⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1712,Z2856,Z4053⟩,⟨(R Z665 u69 69),(R u101 Z1988 101),Z3304,Z4133⟩,⟨Z989,Z2358,Z3859,Z989⟩,⟨(R (R Z1312 u25 25) u58 58),Z2647,Z3981,(R (R Z1312 u25 25) u58 58)⟩⟩,⟨⟨Z141,Z1797,(R u122 (R u121 Z2975 121) 122),Z4083⟩,⟨Z781,Z2045,Z3380,Z4150⟩,⟨(R Z1039 u92 92),Z2386,Z3899,(R Z1039 u92 92)⟩,⟨Z1500,Z2666,Z4001,Z1500⟩⟩,⟨⟨Z289,Z1847,(R u59 (R u57 Z3014 57) 59),Z4100⟩,⟨Z830,(R (R Z2141 u41 41) u58 58),Z3620,Z4166⟩,⟨(R u85 Z1110 85),Z2432,Z3917,(R u85 Z1110 85)⟩,⟨(R u96 Z1580 96),Z2690,Z4018,(R u96 Z1580 96)⟩⟩,⟨⟨(R u76 Z489 76),(R u101 Z1896 101),Z3246,Z4117⟩,⟨Z929,Z2234,Z3760,Z929⟩,⟨(R u96 Z1216 96),(R Z2487 u108 108),Z3956,(R u96 Z1216 96)⟩,⟨(R u96 Z1641 96),Z2792,Z4036,(R u96 Z1641 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1751,(R Z2880 u64 64),Z4057⟩,⟨Z671,(R u101 Z2000 101),(R u96 Z3308 96),Z4137⟩,⟨Z1007,Z2365,Z3863,Z1007⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z2651,Z3985,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u76 Z175 76),Z1808,(R u122 (R u121 Z2979 121) 122),Z4087⟩,⟨(R u96 Z806 96),Z2051,Z3509,Z4154⟩,⟨(R u85 Z1060 85),Z2392,Z3904,(R u85 Z1060 85)⟩,⟨(R u96 Z1527 96),Z2676,Z4006,(R u96 Z1527 96)⟩⟩,⟨⟨Z400,(R Z1865 u108 108),(R u122 Z3089 122),Z4104⟩,⟨(R u85 (R u65 Z868 65) 85),Z2170,Z3658,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1157 85),Z2453,Z3943,(R u85 Z1157 85)⟩,⟨(R u96 Z1585 96),Z2694,Z4023,(R u96 Z1585 96)⟩⟩,⟨⟨(R u76 Z499 76),(R u101 Z1932 101),(R (R Z3259 u123 123) u125 125),Z4121⟩,⟨Z941,(R u101 Z2304 101),Z3764,Z941⟩,⟨(R u96 Z1222 96),(R (R Z2565 u49 49) u58 58),Z3960,(R u96 Z1222 96)⟩,⟨(R u96 Z1648 96),Z2802,Z4040,(R u96 Z1648 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1761,Z2892,Z4061⟩,⟨Z698,Z2019,Z3321,Z4141⟩,⟨Z1014,Z2369,Z3876,Z1014⟩,⟨Z1396,Z2658,Z3993,Z1396⟩⟩,⟨⟨(R u76 Z182 76),Z1817,(R u59 (R u57 Z3000 57) 59),Z4092⟩,⟨(R u96 (R u76 Z815 76) 96),Z2055,Z3521,Z4158⟩,⟨(R u85 Z1066 85),Z2414,Z3908,(R u85 Z1066 85)⟩,⟨(R u96 Z1537 96),Z2680,Z4010,(R u96 Z1537 96)⟩⟩,⟨⟨(R u65 Z437 65),(R Z1870 u108 108),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4109⟩,⟨Z901,(R (R (R Z2221 u75 75) u108 108) u123 123),Z3670,Z901⟩,⟨(R u85 Z1168 85),(R Z2459 u64 64),Z3948,(R u85 Z1168 85)⟩,⟨(R u96 Z1589 96),(R u101 (R u85 Z2736 85) 101),Z4027,(R u96 Z1589 96)⟩⟩,⟨⟨Z510,(R u101 Z1937 101),Z3292,Z4125⟩,⟨Z969,Z2332,Z3782,Z969⟩,⟨Z1231,Z2594,Z3969,Z1231⟩,⟨(R u96 Z1656 96),Z2813,Z4044,(R u96 Z1656 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
