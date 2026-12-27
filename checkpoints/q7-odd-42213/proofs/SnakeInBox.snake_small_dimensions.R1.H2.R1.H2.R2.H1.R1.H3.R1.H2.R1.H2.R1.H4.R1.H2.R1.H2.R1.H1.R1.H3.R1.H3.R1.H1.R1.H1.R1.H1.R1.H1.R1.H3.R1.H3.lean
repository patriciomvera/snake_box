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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033720928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 8855446076609906966672) (lf 9445818464106941382832)) (node (node (lf 918828891648401540) (lf 14228676692) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819292327) (lf 139103053766813) (lf 141304358887647)) (node (node (lf 50029859676187) (lf 136354877866086) (lf 50029859676187) (lf 50029859676187)) (lf 140750240579760) (lf 13134568226422339960868) (lf 3473719)) (node (lf 95119098552453) (lf 1044945627757707400) (lf 8855486620552901755048) (lf 100065222246416))) (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 11879702671) (lf 121510330785989) (lf 16712114357)) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (lf 68723570860085) (lf 1826911) (lf 17249067257)) (node (lf 8117288054694580748428) (lf 55531042086981) (lf 131407277777063) (lf 3424597)) (node (lf 56628540153895) (lf 14832771277) (lf 132507057823917) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 100067638165556) (lf 11208351879) (lf 11208351879)) (lf 11879686289) (lf 66526426882133) (lf 712759)) (node (node (lf 117110136283283) (lf 125358553464916) (lf 117110136283283) (lf 117110136283283)) (lf 139100905971885) (lf 140202833862815) (lf 3252619)) (node (lf 53328528777233) (lf 47834058006599) (lf 57731273269289) (lf 3506533)) (node (lf 26940786647049) (lf 16040730831) (lf 140203907735783) (lf 139648446742556))) (node (node (node (lf 13490004101) (lf 13087719478) (lf 13490004101) (lf 13490004101)) (lf 33538661720085) (lf 16846119067) (lf 208915598770268)) (node (node (lf 1499295) (lf 125359358771296) (lf 1499295) (lf 1499295)) (lf 140200551866551) (lf 12986944728738332016672) (lf 3293473)) (node (lf 15100813457) (lf 1646665) (lf 132506789404873) (lf 3539321)) (node (lf 1044931881915957384) (lf 123709085573321) (lf 13577312605488510992464) (lf 139648580960286)))) (node (node (node (node (lf 1597573) (lf 15436374118) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 14698586323) (lf 2007251)) (node (node (lf 25840603766799) (lf 15033983072) (lf 25840603766799) (lf 25840603766799)) (lf 66524279136297) (lf 139103322218701) (lf 1153061709118554334)) (node (node (lf 981871590655615122) (lf 16108052592) (lf 981871590655615122) (lf 981871590655615122)) (lf 140750106263712) (lf 130307497681061) (lf 3342663)) (node (lf 125905424130181) (lf 1695949) (lf 1941739) (lf 116557896908816))) (node (node (node (lf 13221601413) (lf 109962437656616) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 990909030104334484) (lf 16443547861)) (node (node (lf 1269907) (lf 117661166649416) (lf 1269907) (lf 1269907)) (lf 12685107381) (lf 53332690001951) (lf 141304224751857)) (node (lf 52231030448159) (lf 112713432342661) (lf 1071984270166999206) (lf 3359063)) (node (lf 127005338443943) (lf 13758931085) (lf 139104127590605) (lf 10469531676))) (node (node (node (lf 13356032135) (lf 116560312827956) (lf 13356032135) (lf 13356032135)) (lf 16174686353) (lf 53332287332425) (lf 140754200461544)) (node (node (lf 12147925125) (lf 136353669906516) (lf 12147925125) (lf 12147925125)) (lf 34638576148511) (lf 8265145767599913156766) (lf 3449251)) (node (lf 1319071) (lf 98531217821735768159698950) (lf 66527500738633) (lf 3408241)) (node (lf 89464347790445215167578120) (lf 16040845519) (lf 140203907735727) (lf 100066161770526))) (node (node (node (lf 7379454313395251101828) (lf 123157516910646) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1387141674136010772) (lf 68725718605909) (lf 1711436585126035516)) (node (node (lf 1761463) (lf 131956428636256) (lf 1761463) (lf 1761463)) (lf 9371806279240076607646) (lf 123710025212065) (lf 3457321)) (node (lf 1351843) (lf 99135754491495030974873608) (lf 128108608430249) (lf 3441021)) (node (lf 1532077) (lf 123709085573265) (lf 141303419363565) (lf 12080930868)))) (node (node (node (node (lf 1335443) (lf 16107044899) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 8043744303020015894674) (lf 2056371)) (node (node (lf 1187857) (lf 15436636262) (lf 1187857) (lf 1187857)) (lf 12685107355) (lf 121510330736797) (lf 1153061708313116862)) (node (node (lf 33537050976269) (lf 17046683755) (lf 33537050976269) (lf 33537050976269)) (lf 1614019) (lf 9003074085041039229092) (lf 3457353)) (node (lf 6641602578041397330052) (lf 1695939) (lf 1941613) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 125355600674856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695688745) (lf 1098999269653250196) (lf 991335)) (node (node (lf 1220629) (lf 13422649416) (lf 1220629) (lf 1220629)) (lf 139100906021045) (lf 69825364418591) (lf 17249050865)) (node (lf 14966595743) (lf 125908377247941) (lf 1908841) (lf 3440993)) (node (lf 100617059360903) (lf 8707854109071898083468) (lf 9298240007368015970476) (lf 117658213859356))) (node (node (node (lf 9731907719) (lf 126455917625396) (lf 9731907719) (lf 9731907719)) (lf 12148170899) (lf 1794139) (lf 17114833147)) (node (node (lf 117108525670533) (lf 125358687682646) (lf 117108525670533) (lf 117108525670533)) (lf 12819325087) (lf 9371950412022486253726) (lf 3490065)) (node (lf 1319069) (lf 127008023060679) (lf 66528037642281) (lf 3506545)) (node (lf 92919941079177) (lf 62127843434569) (lf 140203773255855) (lf 116558836432926))) (node (node (node (lf 9887797121270329483268) (lf 15772074038) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 846776247694688404) (lf 68725987057693) (lf 9445872513900345131228)) (node (node (lf 14429905031) (lf 126459138850916) (lf 14429905031) (lf 14429905031)) (lf 12819243169) (lf 1013431976714698912) (lf 3309867)) (node (lf 1351717) (lf 128106595147973) (lf 136904835899561) (lf 3359103)) (node (lf 1925295) (lf 132506252353741) (lf 132507192074417) (lf 1597603)))) (node (node (node (node (lf 1409359877) (lf 16912449571) (lf 1409359877) (lf 1409359877)) (lf 7449468967) (lf 1531274456747122708) (lf 1126034062429536434)) (node (node (lf 6493974569610265067656) (lf 16107724912) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550824091) (lf 9298167940976811344028) (lf 141304359002337)) (node (node (lf 121506840682645) (lf 139654083887216) (lf 121506840682645) (lf 121506840682645)) (lf 1613893) (lf 9003074085041038983332) (lf 3293515)) (node (lf 8412526040113556504708) (lf 1925339) (lf 68726792429645) (lf 138548129792016))) (node (node (node (lf 1122439) (lf 131952670539816) (lf 1122439) (lf 1122439)) (lf 11879702673) (lf 14967038151) (lf 1040471)) (node (node (lf 10537312403) (lf 138551887888456) (lf 10537312403) (lf 10537312403)) (lf 12684992669) (lf 123710025162959) (lf 17249018081)) (node (lf 1318945) (lf 7822338331541218279556) (lf 57731273498665) (lf 3539297)) (node (lf 8486285992611741450374) (lf 7449731143) (lf 62129856897103) (lf 15771861020))) (node (node (node (lf 110512261111943) (lf 136351522422836) (lf 110512261111943) (lf 110512261111943)) (lf 1482805) (lf 14832853147) (lf 17114816699)) (node (node (lf 1302675) (lf 131955757547606) (lf 1302675) (lf 1302675)) (lf 17114325175) (lf 12986944728738600517712) (lf 3522845)) (node (lf 15100813469) (lf 127008023044231) (lf 136904835916005) (lf 3424633)) (node (lf 128104447385737) (lf 62128917192777) (lf 9372026984762365821102) (lf 15771877406))) (node (node (node (lf 112709673787525) (lf 139650191573046) (lf 112709673787525) (lf 112709673787525)) (lf 9002857884217955877012) (lf 139103322218715) (lf 9335178535360133824700)) (node (node (lf 1319049) (lf 138553766936676) (lf 1319049) (lf 1319049)) (lf 17248526513) (lf 15504023779) (lf 3473717)) (node (lf 55528894308389) (lf 128106595131529) (lf 132506789159081) (lf 9663963152)) (node (lf 1417261) (lf 132506252353681) (lf 132506789224625) (lf 14228414548))))) (node (node (node (node (node (lf 1106053) (lf 15301640227) (lf 1106053) (lf 1106053)) (lf 11879686285) (lf 8855446076609906933904) (lf 9445818463007429755056)) (node (node (lf 918828892453732493) (lf 14362001475) (lf 918828892453732493) (lf 918828892453732493)) (lf 104465887019174) (lf 123709890928845) (lf 141304358887615)) (node (node (lf 102815008792731) (lf 138553901154406) (lf 102815008792731) (lf 102815008792731)) (lf 140750240579744) (lf 1603338648727093284) (lf 3506487)) (node (lf 125905692598437) (lf 1044949476249747592) (lf 9150634525732254580904) (lf 9664225296))) (node (node (node (lf 13221568645) (lf 100066832859176) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 121510330785941) (lf 16980549861)) (node (node (lf 150634837999635) (lf 17046683715) (lf 150634837999635) (lf 150634837999635)) (lf 68723570810925) (lf 53332690034719) (lf 141304358904033)) (node (lf 8117414157133615939732) (lf 55531042021381) (lf 128108608413863) (lf 3473749)) (node (lf 88859811120685952352403462) (lf 15906513101) (lf 139104396091597) (lf 92369446043676))) (node (node (node (lf 13355835527) (lf 12080144436) (lf 13355835527) (lf 13355835527)) (lf 16174686381) (lf 53332287348809) (lf 2039929)) (node (node (lf 10537312389) (lf 126458065109076) (lf 10537312389) (lf 10537312389)) (lf 139100905971869) (lf 140202699612375) (lf 3326211)) (node (lf 1297054836638056464) (lf 43435608825863) (lf 66528037642341) (lf 3539301)) (node (lf 31339370061833) (lf 14027448463) (lf 132507192058063) (lf 10940039198))) (node (node (node (lf 11342585993) (lf 109963377180726) (lf 11342585993) (lf 11342585993)) (lf 1387141674337476644) (lf 9224371956933029675162) (lf 208915598770236)) (node (node (lf 1761439) (lf 126458870415456) (lf 1761439) (lf 1761439)) (lf 140200551866527) (lf 12986944727638820388896) (lf 3227943)) (node (lf 1335331) (lf 40136939708425) (lf 132506789404841) (lf 3375485)) (node (lf 1044931881915941000) (lf 132505178595529) (lf 111225344864161882050265136) (lf 11274616867)))) (node (node (node (node (lf 1204359) (lf 1925155) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 14295916691) (lf 2007219)) (node (node (lf 43432789811215) (lf 15301640259) (lf 43432789811215) (lf 43432789811215)) (lf 66524279119913) (lf 123709890863261) (lf 1153061709118554302)) (node (node (lf 981886983818403986) (lf 16643981419) (lf 981886983818403986) (lf 981886983818403986)) (lf 1597507) (lf 130307766132901) (lf 3375433)) (node (lf 99517413499013) (lf 1679555) (lf 1958123) (lf 117657408552976))) (node (node (node (lf 11074183301) (lf 116559507521576) (lf 11074183301) (lf 11074183301)) (lf 12819226767) (lf 1098999269653364884) (lf 16443547829)) (node (node (lf 1466515) (lf 123158724870216) (lf 1466515) (lf 1466515)) (lf 12685107357) (lf 53332689936415) (lf 141304224751841)) (node (lf 10551960982613844549658) (lf 125908377215173) (lf 1044962122311188646) (lf 3318163)) (node (lf 100616656707719) (lf 15906611405) (lf 139104127590573) (lf 13087506460))) (node (node (node (lf 1122313) (lf 117659824472116) (lf 1122313) (lf 1122313)) (lf 8855234388183685070992) (lf 66526963769429) (lf 17181909236)) (node (node (lf 14295408773) (lf 138552693194836) (lf 14295408773) (lf 14295408773)) (lf 34638307647519) (lf 9371954918371161194654) (lf 3547567)) (node (lf 10805829777) (lf 118211393167559) (lf 66527500738601) (lf 3441009)) (node (lf 89464347826474012186542088) (lf 8781650092566125265038) (lf 140203773452495) (lf 10603749406))) (node (node (node (lf 1155085) (lf 125356540198966) (lf 1155085) (lf 1155085)) (lf 11363464596172608667668) (lf 68725987057749) (lf 141304224768189)) (node (node (lf 14429905043) (lf 136354475212896) (lf 14429905043) (lf 14429905043)) (lf 12819341489) (lf 141302345474257) (lf 3506473)) (node (lf 1368227) (lf 99135754527523827993837576) (lf 136905372803301) (lf 3473789)) (node (lf 1925293) (lf 123709085556937) (lf 132507192107217) (lf 12214255651)))) (node (node (node (node (lf 1597587) (lf 16107462768) (lf 1597587) (lf 1597587)) (lf 8707709976289488437388) (lf 1744981) (lf 1859795)) (node (node (lf 82209907429036952849072136) (lf 1925187) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16845873339) (lf 139103053717661) (lf 1148555359906676926)) (node (node (lf 85837127663781805736280084) (lf 17047576702) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1630403) (lf 8707908163813707907236) (lf 3490121)) (node (lf 8412526040113757855906) (lf 1794255) (lf 68727060930661) (lf 15771762704))) (node (node (node (lf 1105927) (lf 126455112319016) (lf 1105927) (lf 1105927)) (lf 62125695672361) (lf 1761367) (lf 991319)) (node (node (lf 46732801122323) (lf 15772221512) (lf 46732801122323) (lf 46732801122323)) (lf 12685058221) (lf 123710025195735) (lf 17249050849)) (node (lf 12819095707) (lf 117111747289221) (lf 62129454243941) (lf 3473761)) (node (lf 127005875364007) (lf 1695823) (lf 9298226494919463764140) (lf 123155772080156))) (node (node (node (lf 110510650499207) (lf 12080472116) (lf 110510650499207) (lf 110510650499207)) (lf 12550856883) (lf 14967087323) (lf 16980599003)) (node (node (lf 117110136348821) (lf 126458199326806) (lf 117110136348821) (lf 117110136348821)) (lf 17114325179) (lf 1843297) (lf 3522833)) (node (lf 15100813469) (lf 118210990497927) (lf 62129453998121) (lf 3539313)) (node (lf 128104984289447) (lf 62128917192783) (lf 9372026984762366017742) (lf 117658348077086))) (node (node (node (lf 9887797121271134789636) (lf 131953610063926) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1098981675319574692) (lf 68725718556749) (lf 9445872513900345131196)) (node (node (lf 963870386419810438) (lf 15772450916) (lf 963870386419810438) (lf 963870386419810438)) (lf 17248542897) (lf 1153045214564941984) (lf 3326251)) (node (lf 29140078370853) (lf 128107132035271) (lf 128108474212521) (lf 3383707)) (node (lf 1532067) (lf 123709085556881) (lf 132507191877809) (lf 13422362659)))) (node (node (node (node (lf 1409392645) (lf 16912769148) (lf 1409392645) (lf 1409392645)) (lf 7449468943) (lf 1531272257522401300) (lf 16980582645)) (node (node (lf 7674566190327676371080) (lf 16643981379) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16845856923) (lf 9298167940976811278492) (lf 17249067261)) (node (node (lf 121506572181645) (lf 138555109113976) (lf 121506572181645) (lf 121506572181645)) (lf 46734412161093) (lf 1892455) (lf 3342667)) (node (lf 1368103) (lf 1053962173398220994) (lf 68726792429613) (lf 139647641436176))) (node (node (node (lf 11208302727) (lf 136350717116456) (lf 11208302727) (lf 11208302727)) (lf 16174686383) (lf 122060220809414) (lf 1040439)) (node (node (lf 12147925139) (lf 139651399532616) (lf 12147925139) (lf 12147925139)) (lf 16980091053) (lf 140202833862871) (lf 17248952545)) (node (lf 18144022470673) (lf 8412634141899923931268) (lf 62129454243913) (lf 3391845)) (node (lf 8486322024707295297670) (lf 7449862223) (lf 62129856897071) (lf 131951865233436))) (node (node (node (lf 9731907717) (lf 138550545711156) (lf 9731907717) (lf 9731907717)) (lf 33538930286629) (lf 16846151899) (lf 16846119099)) (node (node (lf 1499283) (lf 136353804124246) (lf 1499283) (lf 1499283)) (lf 12819226783) (lf 106389051217826615441096736) (lf 3440927)) (node (lf 1319057) (lf 7896134315035445444742) (lf 128108608659657) (lf 3449251)) (node (lf 792726454291169416) (lf 53331750363153) (lf 9372022478413690945710) (lf 131951999451166))) (node (node (node (lf 95118293082253) (lf 13422362691) (lf 95118293082253) (lf 95118293082253)) (lf 1098981675319459988) (lf 123709890977949) (lf 9445872510601273245884)) (node (node (lf 10738630792) (lf 139653278580836) (lf 10738630792) (lf 10738630792)) (lf 17248526497) (lf 1876069) (lf 3506485)) (node (lf 55528894341157) (lf 128107132035209) (lf 136904835670185) (lf 10939924496)) (node (lf 7315234853) (lf 8855446076609906966728) (lf 9445818464107210014928) (lf 14362001443))))) (node (node (node (node (node (lf 1204357) (lf 15302156388) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 8855446076609772716176) (lf 2056437)) (node (node (lf 918828892453707908) (lf 14362894422) (lf 918828892453707908) (lf 918828892453707908)) (lf 31339772813353) (lf 139103322218709) (lf 141304358756543)) (node (node (lf 120409073885339) (lf 139653412798566) (lf 120409073885339) (lf 120409073885339)) (lf 1153025970829394080) (lf 1603340847750348836) (lf 3350935)) (node (lf 99517145063557) (lf 1044949476249731208) (lf 893035) (lf 13087408144))) (node (node (node (lf 10000375941) (lf 11274838056) (lf 10000375941) (lf 10000375941)) (lf 12819226791) (lf 121510330671253) (lf 16980549845)) (node (node (lf 1220755) (lf 17047249022) (lf 1220755) (lf 1220755)) (lf 68723570810909) (lf 53332690001999) (lf 17249067249)) (node (lf 8117414157133615890572) (lf 117111747322053) (lf 131407143297191) (lf 3490133)) (node (lf 100617059377319) (lf 14832738501) (lf 139104396091565) (lf 98966515908636))) (node (node (node (lf 1368199) (lf 13087703092) (lf 1368199) (lf 1368199)) (lf 11879653521) (lf 66526963769431) (lf 1693419987324829752)) (node (node (lf 12147990677) (lf 15772319828) (lf 12147990677) (lf 12147990677)) (lf 9298010295745849426076) (lf 140202699579599) (lf 3350935)) (node (lf 10805829789) (lf 56630687899719) (lf 62129454227529) (lf 3342703)) (node (lf 57728186064937) (lf 14966972615) (lf 132507192058031) (lf 92369580261406))) (node (node (node (lf 13490069641) (lf 116560447045686) (lf 13490069641) (lf 13490069641)) (lf 1387141674337476628) (lf 1810525) (lf 208915598639164)) (node (node (lf 1499271) (lf 15033262176) (lf 1499271) (lf 1499271)) (lf 140200551833775) (lf 123710025212113) (lf 3408169)) (node (lf 303139) (lf 44535120437257) (lf 136904835915977) (lf 3391869)) (node (lf 10994736881380318609442) (lf 114912858284177) (lf 13577312605488242360368) (lf 11275624488)))) (node (node (node (node (lf 1335431) (lf 1335403) (lf 1335431) (lf 1335431)) (lf 12684992653) (lf 14698602707) (lf 2056419)) (node (node (lf 113809185431687) (lf 15302418532) (lf 113809185431687) (lf 113809185431687)) (lf 12819341499) (lf 139103322218653) (lf 1153061709118423230)) (node (node (lf 981886983952621714) (lf 16644923512) (lf 981886983952621714) (lf 981886983952621714)) (lf 565315) (lf 128108474179749) (lf 3408201)) (node (lf 125906229502117) (lf 1794253) (lf 1925347) (lf 123154966773776))) (node (node (node (lf 13221666949) (lf 117659019165736) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 1098995421161226388) (lf 16443416757)) (node (node (lf 1728659) (lf 125357748158536) (lf 1728659) (lf 1728659)) (lf 16980091067) (lf 69825498701855) (lf 17249050873)) (node (lf 10551960982613844549646) (lf 117111478853765) (lf 1071984270166769830) (lf 3375457)) (node (lf 127005875314855) (lf 14832738445) (lf 9298240007368016167084) (lf 109961632350236))) (node (node (node (lf 40134925950983) (lf 123157382692916) (lf 40134925950983) (lf 40134925950983)) (lf 12282405043) (lf 66526426865737) (lf 16712106216)) (node (node (lf 14295670933) (lf 139652204838996) (lf 14295670933) (lf 14295670933)) (lf 69823216672799) (lf 9371954918371161129118) (lf 3244301)) (node (lf 15100813471) (lf 127007486189767) (lf 57731139051561) (lf 3457393)) (node (lf 89464347826477860678582280) (lf 1712209) (lf 140203773452463) (lf 13087522846))) (node (node (node (lf 24740957921293) (lf 126456051843126) (lf 24740957921293) (lf 24740957921293)) (lf 103915996995749) (lf 53332555767837) (lf 139105067180221)) (node (node (lf 14429708423) (lf 138553498501216) (lf 14429708423) (lf 14429708423)) (lf 12819341473) (lf 141302345474209) (lf 3522857)) (node (lf 1466531) (lf 99135754527527676485877768) (lf 132506789388489) (lf 3506557)) (node (lf 1433763) (lf 132505178579145) (lf 132507192107185) (lf 12215148598)))) (node (node (node (node (lf 873787397950718084) (lf 16643981347) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 51133264076821) (lf 1859763)) (node (node (lf 82209907429036952849055752) (lf 1925315) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819325083) (lf 139103053652125) (lf 141304359002361)) (node (node (lf 85837127663781805736230924) (lf 136355548954736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1728707) (lf 9003056068993060733092) (lf 3539273)) (node (lf 8412490009117514285188) (lf 1925327) (lf 68727060930637) (lf 131951059927056))) (node (node (node (lf 4764803079) (lf 11275165736) (lf 4764803079) (lf 4764803079)) (lf 62125695639569) (lf 1540282755513507910) (lf 991287)) (node (node (lf 46732801187861) (lf 131954818023496) (lf 46732801187861) (lf 46732801187861)) (lf 12685058205) (lf 140202833862875) (lf 141303956250849)) (node (lf 12819095695) (lf 125907840311429) (lf 66527500755045) (lf 3490145)) (node (lf 127005875298439) (lf 5436465223) (lf 1957999) (lf 125354795368476))) (node (node (node (lf 11342520455) (lf 15772057652) (lf 11342520455) (lf 11342520455)) (lf 12282388627) (lf 14832853203) (lf 16980598971)) (node (node (lf 117110136283269) (lf 14362173526) (lf 117110136283269) (lf 117110136283269)) (lf 12819292335) (lf 53332555800609) (lf 3473683)) (node (lf 10805813393) (lf 127007083520135) (lf 66527500509225) (lf 3252619)) (node (lf 97318121808009) (lf 62127843418185) (lf 9372026984762366017710) (lf 123155906297886))) (node (node (node (lf 86321394720901) (lf 136351656640566) (lf 86321394720901) (lf 86321394720901)) (lf 1098981675319574676) (lf 68725718556701) (lf 9445872513900345000124)) (node (node (lf 1319061) (lf 131956697071716) (lf 1319061) (lf 1319061)) (lf 17248542881) (lf 1153045214564843680) (lf 3391797)) (node (lf 55528357437477) (lf 128106595147913) (lf 136905372803273) (lf 85771570872336)) (node (lf 1925307) (lf 132506252353737) (lf 132507057856721) (lf 13423108168)))) (node (node (node (node (lf 9463472261) (lf 17046683683) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 1531274456545656852) (lf 16712114405)) (node (node (lf 7674638256168252850312) (lf 16644595832) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9224227824150620029082) (lf 9298154428528259072156) (lf 141304358969585)) (node (node (lf 121508719730837) (lf 139654620758136) (lf 121508719730837) (lf 121508719730837)) (lf 55531042054213) (lf 61029808136231) (lf 3375445)) (node (lf 30239724216359) (lf 7315496973) (lf 139104396091621) (lf 86871887822876))) (node (node (node (lf 13355786375) (lf 138549740404776) (lf 13355786375) (lf 13355786375)) (lf 11879686313) (lf 53332287348821) (lf 843863)) (node (node (lf 14295408787) (lf 117661971955796) (lf 14295408787) (lf 14295408787)) (lf 16980091037) (lf 140202833862863) (lf 9482770506747171700960)) (node (lf 53328528793629) (lf 8412670172895966150788) (lf 66527500755017) (lf 3424613)) (node (lf 1384489) (lf 14027448519) (lf 69826572574799) (lf 136349911810076))) (node (node (node (lf 110510650499205) (lf 139650057355316) (lf 110510650499205) (lf 110510650499205)) (lf 33538930286613) (lf 14967070875) (lf 9372081034554964132026)) (node (node (lf 1761427) (lf 138552827412566) (lf 1761427) (lf 1761427)) (lf 17114325167) (lf 12986944728738600517664) (lf 3473695)) (node (lf 15100813457) (lf 8486430125394151096454) (lf 128108608659625) (lf 3473785)) (node (lf 1044931881915957412) (lf 62127843385361) (lf 1974385) (lf 136350046027806))) (node (node (node (lf 112710479126669) (lf 13423370312) (lf 112710479126669) (lf 112710479126669)) (lf 1499191) (lf 139103053766869) (lf 2089087)) (node (node (lf 17044376608787) (lf 15772467302) (lf 17044376608787) (lf 17044376608787)) (lf 17248428193) (lf 1603340847951945796) (lf 3522869)) (node (lf 55528894275589) (lf 1044949476249747652) (lf 9150666052579048063176) (lf 92368640737296)) (node (lf 7315365933) (lf 8265082710607389065360) (lf 9445818464107210014896) (lf 14362632278))))) (node (node (node (node (node (lf 1335429) (lf 15435874339) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 14430150867) (lf 2007267)) (node (node (lf 17043571204103) (lf 15033172035) (lf 17043571204103) (lf 17043571204103)) (lf 66524279136309) (lf 123709890928797) (lf 140203773386943)) (node (node (lf 837756402579759250) (lf 16107044971) (lf 837756402579759250) (lf 837756402579759250)) (lf 140750240481440) (lf 13134568226422339960868) (lf 3547567)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 909419) (lf 109960827043856))) (node (node (node (lf 11074117765) (lf 13087604776) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 1098999269653364932) (lf 16980549813)) (node (node (lf 10403094675) (lf 116561655005256) (lf 10403094675) (lf 10403094675)) (lf 68723570745373) (lf 69825498701911) (lf 17249067233)) (node (lf 1302559) (lf 125907840344261) (lf 1071984270166999238) (lf 3539285)) (node (lf 96218610196615) (lf 15906480325) (lf 132507057627309) (lf 100066027552796))) (node (node (node (lf 1630343) (lf 109963242962996) (lf 1630343) (lf 1630343)) (lf 16174686377) (lf 66526426882121) (lf 140754200461544)) (node (node (lf 14295474325) (lf 131955623329876) (lf 14295474325) (lf 14295474325)) (lf 1564735) (lf 140202699579551) (lf 3416479)) (node (lf 10805829777) (lf 47833655336967) (lf 62129454227497) (lf 3375473)) (node (lf 89464347826477860678582308) (lf 16040714439) (lf 140203907735759) (lf 98966650126366))) (node (node (node (lf 13490266249) (lf 117659958689846) (lf 13490266249) (lf 13490266249)) (lf 1387139475112755220) (lf 68725987057755) (lf 1711436585126035516)) (node (node (lf 1761415) (lf 15772418144) (lf 1761415) (lf 1761415)) (lf 140200551833759) (lf 141302345490653) (lf 3424553)) (node (lf 319523) (lf 99135754527527676485877828) (lf 136904835915945) (lf 3416479)) (node (lf 1433773) (lf 132506252353743) (lf 13577312604388730732592) (lf 12080021539)))) (node (node (node (node (lf 1597575) (lf 1925283) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 14430134419) (lf 2056403)) (node (node (lf 927837191354310790) (lf 15435874371) (lf 927837191354310790) (lf 927837191354310790)) (lf 12685107379) (lf 139103053717709) (lf 9445881521099197104318)) (node (node (lf 1286173) (lf 16913358972) (lf 1286173) (lf 1286173)) (lf 581699) (lf 9003074085041039229124) (lf 3424585)) (node (lf 125906229436549) (lf 1925325) (lf 2056427) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 9003002017000365523092) (lf 1040505)) (node (node (lf 14161240211) (lf 126457259802696) (lf 14161240211) (lf 14161240211)) (lf 103916399665309) (lf 52232641437727) (lf 141304224686305)) (node (lf 10805829787) (lf 125907571875973) (lf 1071983720075411622) (lf 3408225)) (node (lf 127004935774343) (lf 15906480269) (lf 8855504637150434525356) (lf 116558702215196))) (node (node (node (lf 40134926016521) (lf 125356405981236) (lf 40134926016521) (lf 40134926016521)) (lf 12550840499) (lf 66526963769417) (lf 17181909224)) (node (node (lf 99516339626117) (lf 123159664394326) (lf 99516339626117) (lf 99516339626117)) (lf 12819325111) (lf 9371954918370892693662) (lf 3326221)) (node (lf 10805813393) (lf 113812943986823) (lf 66528037642313) (lf 3482023)) (node (lf 89464347826477860678565896) (lf 53331750412361) (lf 131407143362735) (lf 109961766567966))) (node (node (node (lf 42333143965709) (lf 12214689846) (lf 42333143965709) (lf 42333143965709)) (lf 103915996881045) (lf 68725987057741) (lf 141304224522429)) (node (node (lf 14429905055) (lf 139653010145376) (lf 14429905055) (lf 14429905055)) (lf 17248542909) (lf 1153045214564942032) (lf 3244331)) (node (lf 1859747) (lf 99135754527527676485861384) (lf 136904835899593) (lf 3539325)) (node (lf 1532079) (lf 114912724066449) (lf 132507192074449) (lf 1335363)))) (node (node (node (node (lf 1089541) (lf 16644333688) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 1531274456747122756) (lf 1728691)) (node (node (lf 114910844559497) (lf 16107044931) (lf 114910844559497) (lf 114910844559497)) (lf 16845889723) (lf 8265136760400524181660) (lf 141304359002353)) (node (node (lf 121506840682651) (lf 138554572243056) (lf 121506840682651) (lf 121506840682651)) (lf 1859779) (lf 9003074083391570215076) (lf 3244363)) (node (lf 8412526037914533249156) (lf 1794243) (lf 68727060930605) (lf 136349106503696))) (node (node (node (lf 4765048839) (lf 15771959336) (lf 4765048839) (lf 4765048839)) (lf 11879702697) (lf 14967038163) (lf 1040487)) (node (node (lf 46732801122309) (lf 136352864600136) (lf 46732801122309) (lf 46732801122309)) (lf 16980091061) (lf 123710025195679) (lf 17249018097)) (node (lf 8191210140627843104910) (lf 125908377182341) (lf 57731273498697) (lf 3514795)) (node (lf 6715398561535624495238) (lf 6376005711) (lf 69826572574823) (lf 126454307012636))) (node (node (node (lf 13490004103) (lf 131953475846196) (lf 13490004103) (lf 13490004103)) (lf 6863008549520194945170) (lf 16846135515) (lf 17114816731)) (node (node (lf 7822230220957683957892) (lf 15772336214) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819292319) (lf 53332287299617) (lf 3440925)) (node (lf 123705863938193) (lf 127008023109831) (lf 132506789404901) (lf 3408249)) (node (lf 128104984289445) (lf 62128917192781) (lf 8855513644349823500462) (lf 125354929586206))) (node (node (node (lf 95117487743109) (lf 138550679928886) (lf 95117487743109) (lf 95117487743109)) (lf 1098977826827436180) (lf 123709890978005) (lf 9445872513899808129212)) (node (node (lf 1220745) (lf 136354743648356) (lf 1220745) (lf 1220745)) (lf 12685025441) (lf 1153045214430625952) (lf 3424565)) (node (lf 29139809902597) (lf 128107132035269) (lf 136905372803241) (lf 86871082516496)) (node (lf 1053944579064430754) (lf 123709085524113) (lf 141303419314353) (lf 14227767331)))) (node (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 12544200349672429617172) (lf 16712114389)) (node (node (lf 7674638256168252833928) (lf 16912449603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1548349) (lf 9298167940976408625308) (lf 141304358969569)) (node (node (lf 6936696433977169445004) (lf 139654889193596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 46734143692805) (lf 131407277777095) (lf 3391829)) (node (lf 30239321546759) (lf 14027432133) (lf 132507057823949) (lf 10469269532))) (node (node (node (lf 1171591) (lf 139649252048936) (lf 1171591) (lf 1171591)) (lf 97318390276241) (lf 48934106603593) (lf 843831)) (node (node (lf 117108525670547) (lf 123159530176596) (lf 117108525670547) (lf 117108525670547)) (lf 103915996946589) (lf 123710025097375) (lf 3227907)) (node (lf 53328528793617) (lf 1630279) (lf 66527500754985) (lf 3457381)) (node (lf 31339370061861) (lf 14966989007) (lf 110621361574202983892762670) (lf 138548935098396))) (node (node (node (lf 11342520453) (lf 12214362166) (lf 11342520453) (lf 11342520453)) (lf 31339638464533) (lf 14698569883) (lf 2072701)) (node (node (lf 1302663) (lf 139652339056726) (lf 1302663) (lf 1302663)) (lf 17114325151) (lf 12986944728738600452128) (lf 3490079)) (node (lf 1843361) (lf 8486466157489704943750) (lf 136905372803303) (lf 3506553)) (node (lf 1044928033423917192) (lf 62128917192721) (lf 62129722499121) (lf 138549069316126))) (node (node (node (lf 112710479093893) (lf 14227767363) (lf 112710479093893) (lf 112710479093893)) (lf 1396149973103861798) (lf 121510733455517) (lf 1720444884026638398)) (node (node (lf 32437673631771) (lf 131956831289446) (lf 32437673631771) (lf 32437673631771)) (lf 104466222547104) (lf 1603340847951945764) (lf 3408183)) (node (lf 99517413531813) (lf 936859236700815496) (lf 9150666052579048063144) (lf 98965710602256)) (node (lf 11879686309) (lf 8855378520966094717072) (lf 9445818464107209818288) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2486227844b114d 0x248e45e8445117d 0x248c2258441119d 0x14402d80149247) (w 0x9c4305827a924b 0x33e067818504e3 0x1cf436487690cc1 0xc742a28507124f)) (q (w 0xb740fb49298b26 0x18400a492b85a6 0x1a9c27b492d80ae 0x24c63b3873a925f) (w 0x181433b49338e92 0xad413a46778cf6 0x24d6262843a8cf7 0x1c2c49bc7730e51))) (q (q (w 0x1d9249cc4350e17 0x24f6397893b8ece 0x250626e893f8cc2 0x144e28986070a31) (w 0xcea28cc60f0d11 0x109c215859d005a 0x102431286530ce2 0x494148810c9287)) (q (w 0x12d41cd49458242 0x18242144947897a 0x194433844298862 0x10fc20c44318c4a) (w 0x2ec06480149293 0x36406f80149297 0x354196842c929b 0x25463078605129f)))) (q (q (q (w 0x19844a9c93b0e91 0x189c48d49558bc2 0x1ae447649578c42 0xb6c0fb49598d5a) (w 0x1a6c33a42d185a2 0x33421542db8ca2 0x1a84356891e92b7 0xadc31382da92bb)) (q (w 0x25863b9872c92bf 0x191a4b1c4e10ee2 0x1a9c27949658c3e 0x25a63ad86f692cf) (w 0x24724b5c2df0d19 0x25b64ae891b0d36 0x193a4b7c5c10d15 0x21d443189718af6))) (q (q (w 0x1d9c38f49739046 0x143a4bbc72f12eb 0x258439449798ae6 0x25ee0d6852a92c3) (w 0x1cd24bec3510a55 0x25fe26f87358e6e 0x1c824c0c61b0c95 0x25dc26d47218eb6)) (q (w 0x261632886729307 0x193a4adc62d12b5 0x3343d749878aea 0x8f40fb49898f4a) (w 0x263619284289317 0x13da4c7c3af0cf1 0x334410499187ea 0x1dcc3a349939056))))) (q (q (q (q (w 0x188430d885a8e8f 0x21040668864932b 0x26662bd864c932f 0x266e42c80cd1191) (w 0x23224cec59d0ced 0x23324cfc61b0c4a 0x1d224d0c85d019a 0x1cac38c49a38ece)) (q (w 0x1c660f283870de2 0x2696313861b10b1 0x269e45b8621108d 0x524d4c2470601) (w 0x5fc13849ab86a6 0x52416f8306935b 0x79436286f2935f 0x26c6203842a8de7))) (q (q (w 0xadc0bf892b0601 0xb0c31386749367 0x26de31c891c936b 0x21224dcc65503ed) (w 0x26264c480c5018e 0xe0a4ddc24d04e9 0x7da4dec381073e 0x1d9c37a49bf83fe)) (q (w 0x205c44e80149383 0x271630486749387 0x271e24a85a30ced 0x272639287370df5) (w 0x273620d89cb84ce 0x273e39f874f0e45 0x7da4e8c97709c5 0x274420f49d385c2)))) (q (q (q (w 0x275e39b872493ab 0x26aa4ecc15f1099 0x57c46749ab8626 0x277612381e293b7) (w 0x277e0b4816b03bd 0x7923acc75b0eb1 0x119427b46f18de2 0x1d1e3a3877093c3)) (q (w 0x1dc62b481af03c1 0xe6a4dac48d1369 0x13dc1e28453074a 0x8b42eb49e389ea) (w 0x251c32b86890d1a 0x27961f083eb0736 0x279e11e817f03c5 0x524f4c247060d))) (q (q (w 0x7824f5c0e701ba 0x3cc0fb8045046e 0x279c4ef80ab049e 0x54406280fa93db) (w 0x1f0c3e6801493df 0x1f0e07180e701ba 0x1ff4442894d0fa5 0x11c408a47c38f86)) (q (w 0x27c607487ec8f9b 0x36c00a49f393d6 0x91c0f049f581ca 0x27d443c49f78af2) (w 0xaf418449f9914a 0x25a43b449fb82a2 0x27fe3ad876893fb 0x19924fec9fd0cc9)))))) (q (q (q (q (q (w 0x12444c64a0188e2 0x2816291864c9407 0x219a503c14109bd 0x282e0d68a098c76) (w 0x20b40bc854709fd 0x1da4364873d1416 0x237c46c85930cc2 0x11ac32786a10d6e)) (q (w 0x237442588bd11a2 0x186c310861f0c3a 0x282e2918351140a 0x22f4506c61f0c99) (w 0x232a507c8a90892 0x2122508c8b90892 0x2192509c8470892 0x231a50ac8630892))) (q (q (w 0x11ac46086b70b26 0x98a50bc6650cc6 0x286e4608a1982f2 0x286c2248a191159) (w 0x285c3b486c90dee 0x284c30d8a110c3a 0x1cf427f46f78c42 0x1984364c7690d92)) (q (w 0x1adc45a85930a8e 0x112423588ad02f2 0x89410e82fe9437 0x30c05c8014943b) (w 0x287407481b6943f 0xa9450d87af02a2 0x6f40b586f7053e 0x284c30d8a110c3a)))) (q (q (q (w 0x1a8446646f78c42 0x112435088ba9437 0x3a450a4a1d9436 0x188450986f7050a) (w 0x283c0248a0d0c9a 0x283237bc5231416 0x11244154a0f8a46 0x18ec50e4a139052)) (q (w 0x283c50981ad142a 0x148c3278a0b0dee 0x1bd43b386e48def 0x282e06180fa8deb) (w 0x283e06d89f5125a 0x10f432786391435 0x148c50685230dee 0x284e19585148def))) (q (q (w 0x98a50ec65b0c31 0x2886152847113fa 0x1cc4511c75b0e1d 0x1384513c36d144b) (w 0x28ae32886889453 0x437787550d7d 0x145410585b0945b 0xb040fb4a2f8a1e)) (q (w 0x1d2c3ad86e69463 0x28c61588a308dcf 0x1992519c93f09b1 0x199251ac6c70eca) (w 0x28e62718a37927a 0x1c3251dc24d04ed 0xd9c51ec71f0ece 0x29062d4850e947f))))) (q (q (q (q (w 0x1b0a521c1790a05 0x1c7c20b46c38d8a 0x94c30c46c58d8e 0x198449b8762948b) (w 0x29260bc81c6948f 0x2d420c4a4b8a8e 0x24f42714a4d88da 0x5e42a68502949f)) (q (w 0x294e167830294a3 0x21ca52ac97709b9 0xe6a52bc86b0b26 0x18042fe83bd0b4e) (w 0x28dc26e4a598626 0x297632c81f694b7 0x1bac389c7370e25 0xc1c15c82d094bf))) (q (q (w 0x1382530c1450612 0xd444314a6387be 0x299e18e841694cb 0x1da2534c6210c91) (w 0x1afc00047218e42 0x27f413246c18d82 0x29b630e850e94d7 0x29be112821d0601)) (q (w 0x17f430083a30b65 0x29c614f86648b67 0x29ce45685931169 0x213a50ec40d1439) (w 0x218a53ac847063a 0x9ca53bc86b063a 0x1b2c3764a79849a 0x29ee12880148ddb)))) (q (q (q (w 0x215a53ec1a903ed 0x29fe42785930d6e 0x2a0645a8a511071 0x20c435b85931071) (w 0xf642a9836c9507 0x1b2e36586fc950b 0xd9a516ca2d03c9 0x15141ec86c70e1a)) (q (w 0x1adc33088570eca 0x11ac4238a7f14ea 0x2a1e0c68a7894ff 0x107a544ca2509c5) (w 0x15141ec831d147e 0x28fe45d891911f6 0x28fa545c3d906cd 0x79251fc6b70d42))) (q (q (w 0x1c8420c41e58dde 0x23d2546c6610ddf 0x1c5c1c34a8f8a9a 0x2a4e15481f69523) (w 0xd9c330893b0e19 0x15141ec8593063a 0x11ac3da87bb0f5a 0xafc15781f6952b)) (q (w 0xafe3a7874c855f 0x28941b34a978e66 0xf6418e854509c6 0xc742a283669533) (w 0x2a7649886e49537 0x9d254fc02b04e9 0x1d3c3884aa1840e 0xf641ef87868e23))))))) (q (q (q (q (q (q (w 0x2a9603a81249547 0x23e2553c5ab0a21 0x2aa630e899502f2 0x1ba2555c46d0831) (w 0xb6434546e98e9e 0x29762c78a5c955b 0x1a2a557c2530539 0x18e448c4ab18ca2)) (q (w 0x1e9a55ac8d91567 0x8c00a4ab788da 0x2aee19b85149573 0x164c36387650cc1) (w 0x5e42a681ca8d8f 0x10d44b084e0957b 0x2afe19b842892c3 0x2b0641684a7107d))) (q (q (w 0x257237dc6fb04c9 0x2a12561c8dd0c72 0x1ab43244ac58e16 0x2b2631c891e958f) (w 0x186c5614acb91ba 0x2b0e074864d0c9e 0x2b0a566c05b0135 0x124c2154ac38a46)) (q (w 0x2b4631c88dc959f 0x21da4e8c9d11499 0x148c3274ad38c82 0x2b5e31d887695ab) (w 0x2b54561895d0c36 0x190446e4ac3940a 0x2b6e05a8a6a95b3 0x18ec46f4add854a)))) (q (q (q (w 0x18ec4664adf8c82 0x18c41f4ae18c3e 0x4fc0bc80fb0f36 0x2a5454c892902a2) (w 0x1adc05880b51232 0x23ec3f088bb147e 0xcfc31d846b0c3a 0x2b7c1a88ae101c6)) (q (w 0x299251fcac30dee 0x18e426c886707b2 0x19843b287670e5e 0x12b435b8a5710e6) (w 0x18e44334a9588d6 0x21e454a87c901c6 0x2b0c37b8a3f10ca 0x22ea51fc61f0c3a))) (q (q (w 0x1f0418e8139141e 0x1cb4526841709ba 0x10d439487730e3a 0x11ac07488df0952) (w 0xcfc47d88cd0fc2 0x1cb630f861d0626 0x4e409e8a0f0f61 0x1d943b3872f09ba)) (q (w 0x164c49486611152 0x234435b817911b2 0x12b41898639117a 0x740924a9581d2) (w 0x285c0a8829f01f6 0x10d439487730ec6 0x11c43d788bd143e 0x27d454a846508d6))))) (q (q (q (q (w 0x12b4189833f01d2 0xa9409e8a5a942f 0x11ac5418a46952b 0x285c416882b086a) (w 0x187419f84ad01d2 0x198250bc72d0c3e 0x1f6c3b18a478b26 0x10d439486b70ee6)) (q (w 0x11ac07487d3094e 0x1cb450b87d10fae 0x187c51f81ad01c2 0x12419f816b0c3a) (w 0x1ca65028ac30dee 0x1cb62cb82a30cc5 0x1ca23b1c06701f5 0x188432647298d42))) (q (q (w 0x187453f884e8ee7 0x28163b9833f0c9a 0x1dcc5028a0d1091 0x2b0c37b852306a2) (w 0x18e442e46f78e52 0x1ca442586a1140b 0xacc54946f78dee 0x148c3b986f68e53)) (q (w 0x11c40a08a5a8a47 0x285e502884a8def 0x24a2291c52315a9 0x18e44664a3f82f2) (w 0x1442541c8bd14ff 0x23ba549c515074e 0x2a6656a85230d72 0x2b72561c4070859)))) (q (q (q (w 0x1a8454c4add88ea 0x1bf41334a9995aa 0x199256ac76f0e0e 0x11d44a48adf8e42) (w 0x17f2570c2a5016a 0x198a571c6010746 0x1cec3b2850704b6 0x89e113808e95cb)) (q (w 0x1ca2573c1ff0329 0x2ba618383030472 0x142e339850b04e5 0x24aa575c6210c95) (w 0xadc33983030b56 0x9044954aed8ca2 0x145a577c3030612 0x63410282730c2a))) (q (q (w 0x2bc618183091256 0x19cc30881ff04e5 0x11d420c4af3840a 0x3fc080871895eb) (w 0x1d1e3a385e495ef 0xdfc1c083f50afd 0x2bee30f864a95f3 0x13e42954afd8d72)) (q (w 0x17340fb4aff8ab2 0x88c100824a9603 0xdba581c3070606 0x1ae43254b05947a) (w 0x1cf2584c621160f 0x141c33189ff93fe 0x2c3625c843a9617 0x2c3e18381590589)))))) (q (q (q (q (q (w 0x29e2588c6ed0391 0x10ea54fc24d153e 0x9c2589c40d0966 0x1a3258ac30903fe) (w 0x247258bc2d90976 0x243c3944b198962 0xae40fb4b1b856e 0x13043464b1d8556)) (q (w 0x49423d810c963f 0x5641848203023e 0x11d437786649643 0x93c0ca82728ddf) (w 0x181458b4b2383d2 0x2c5e35c884b160e 0x270a592c6050d15 0x9d453c80a50056))) (q (q (w 0xf1c2ec4b27849a 0x2cae27c85289653 0x1d2a596c5650c99 0x1da4333474b8eb6) (w 0x8413b4b2f8eb6 0xc1a598c0c901f6 0x1ae43274b338476 0x2d41528268966b)) (q (w 0xc2416a8b1c966f 0x2c745294b39860e 0x2ce4121823b03ee 0x2cee1f584f694a7) (w 0x1c843334b3d8912 0xc842cc841d167f 0x2d0e3ad873c9683 0x166c0ba86c90ccd)))) (q (q (q (w 0x22cc2ba890882eb 0x2d164e784fc8b37 0xc0c184824305a1 0x210458b885c968f) (w 0x2c5e31f863d0c6e 0x2c5a0bac2a702e9 0x2c5e35c864b0c42 0x2d263d380e90f61)) (q (w 0x2d2e1f384b909e9 0x3a443088710736 0x235c5298866969b 0x122c27b4b4f8ffa) (w 0x11ec2794b5187e2 0x2d445a68b538966 0x2cdc31e8b49169e 0x294439f874f0df2))) (q (q (w 0xa140af831d02f2 0x27861e689e09693 0xb6434585f1060d 0x21ac31b88fb169b) (w 0xd842c0815f1692 0x23725a4c285037a 0x21dc0748b4f8c7a 0x181458b8b49050a)) (q (w 0x1ae4325861d0c36 0x3a45a68a82962f 0x2c5c424828510ca 0x2cd40de83610b02) (w 0x187c30e860502be 0x2a0e35c864b0c42 0x218c074863d1151 0x190c2ba89a7050a))))) (q (q (q (q (w 0x23625a4c6b90c96 0xa1443980e90c7a 0x192c3108b4910ae 0x3940dc4b498d72) (w 0x2d46141816b043a 0xc1bf843906bd 0x35c1c4838b0652 0x114c052811d093a)) (q (w 0x19427a84f701f6 0x1845054b5587ee 0x21e4142885c96af 0x2654142887696b3) (w 0xa144274b5b8c36 0x18dc5ac4b5d90d6 0x2d5412582230d16 0xc1c181820116a2))) (q (q (w 0x182c302815f037a 0x192c310861f0c36 0x199a5afc5dd0d72 0x122c3b487a7054a) (w 0x1cf44a384650eb6 0x279427f84f509ee 0x2104430887102f2 0x164c31b8b590c7e)) (q (w 0x188430e8b5b16ba 0x2d862ee86b90c96 0x1cf41528475165d 0x5e450784ff0f82) (w 0x18dc42e88a5103e 0x18e44684a0f8b26 0x283e50788fb165f 0x3f404380891459)))) (q (q (q (w 0x4ec095812d01fe 0xb645078b4e810f 0x186c0af8b6101d2 0x1ae432586210c3a) (w 0xb6446640ff96be 0x2124142863710ca 0x17742c08b5f01fe 0x187c3108a831692)) (q (w 0x2cd4298864b0c3a 0x198a07fc6b9037a 0x18e44824a0f8b26 0x3a416c88d3145b) (w 0x1884428828510da 0x21b2541c6b90c96 0x18845a88851050a 0x2a0c183864b0c16))) (q (q (w 0x2a0e0af86b9037a 0xcfc29740ff81fe 0xda40cd85b516bf 0x13c1ee81c90bc6) (w 0x19844f085e696c3 0x1d9c3ad87490ed2 0x141c39d89e18e7a 0x21944398a7714ae)) (q (w 0x2d8e5ae828502f2 0x2d9625d86411095 0x1d3c21f8723082d 0x178c21d874d1096) (w 0x1a2423285b50a3e 0x2d965b2853109e6 0x21045b2863b16b1 0x1d6c39e84fc96cb)))))))) (q (q (q (q (q (q (q (w 0x164c3308b678ed2 0x2d941e684f708ca 0x215c4d38a750b26 0x2d6c5ae8b631092) (w 0x157c298815f0c86 0x181432785650ab2 0x192c310861f0c12 0x14841414b638d72)) (q (w 0x1bba5b2c2d90d16 0x10fc07d87a50162 0x269c4258925163a 0x2654424884510aa) (w 0xa7c310861f0c86 0xc742c98b0a96d3 0x18e446881791617 0x1c8c4a44b6b853e))) (q (q (w 0x1cfc05884750e9e 0x2c7428380fb0f82 0x5e418e8593124a 0x23ec452891311be) (w 0x9a25b5cab516d6 0x1dbc37ec7070dfa 0x2c743d68663016a 0x22b44598a7302f2)) (q (w 0x141a5b5c29f16d6 0x1cf40e485e706ca 0x1d9c3ad86e50e92 0x164c33187650ed2) (w 0x231c46088a702f2 0x726565829f16d6 0x2da21b2c9a30bcd 0x36c074824b0392)))) (q (q (q (w 0x8040cd816b0366 0x6f418383030506 0x15642af853102be 0x2d9430f861b0aca) (w 0x192c302860b16c6 0x2ce20e4c6b90c9e 0x2cdc3cd87c10482 0x1c343a486f916c2)) (q (w 0x1cfc3b3874f0dca 0x164c0fb85070e76 0x207c4898179063a 0x246446688bb11f6) (w 0x2b944f085068e77 0x1cf60bc831d0b26 0x2cda3adc90911e6 0x272420e49a38df2))) (q (q (w 0x1d3c39f8a8093c3 0xc7439e87bb1346 0x1ed2540c1bd02f2 0x18e44544ae595c2) (w 0x2da631c88bc96c3 0x1fe4409873d0fe9 0x1cf45b04b6b900a 0x1cf454088b48e7b)) (q (w 0x1764297473d96d2 0x2a0644a83910626 0x2d860fb8b1d1641 0x1d6e462875b1165) (w 0x22b44608ae511a1 0x287c5b0473d8e7a 0xa04540875b0e7a 0x1cec5b580db01ca))))) (q (q (q (q (w 0xb5416782d702be 0x15642af85311596 0x187c30d86070aca 0x3a40e4860516ca) (w 0x193c325860b16c6 0x2d940748a170d72 0x1814305862116c6 0x72635c864f0c96)) (q (w 0x193239dc74f0e7d 0x1d6e2ac873d8c3a 0x1ad450bc55f0c9d 0x1d941ee8364943f) (w 0x3fe0e480fe86cb 0xdbc2f3874b0e1d 0xc1a0e4c04f07ba 0x904168470f843a))) (q (q (w 0xc223a5c3030612 0xb7449587290482 0x7da3b2c16115d2 0xc2416782d50486) (w 0x1cfc5284a818606 0xc7439fc9a30e9e 0x6cc1414acb82f2 0x2d8616781f695cb)) (q (w 0x9c25b1c2d90505 0x270a5b5c01f0042 0x18ec43a4b6d8c5e 0x21e25b8c91d16df) (w 0x2dd61448b738c5e 0x2dde2aa853f115d 0x10b25bcc62f123d 0x2ae630b82511572)))) (q (q (q (w 0x24725bdc6a716e5 0x18e446d4b7d8c76 0x2e0631b890096ff 0x21d25c1c6a716e1) (w 0x2e1e46d8b858c82 0x6da5c4cb811239 0xa061128281008a 0x219a5c5c59d0ce5)) (q (w 0x19cc4874b8d8c66 0x7fc0fb858f0b12 0x2c6e58d8a790612 0x2e3e486828910e1) (w 0x26fa4dac6b31369 0xf429549bf843e 0xc240ff827a807b 0x93c4df4b918566))) (q (q (w 0x9ee184827504f6 0x21d25c9c6331709 0x2e5e4808b958c7e 0x2e66074888513e9) (w 0xb3c32f86b31635 0x18cc5cc4b1b85aa 0x57c1268b311733 0x2e76066842c9737)) (q (w 0x167412583e90135 0x6541cd8085007e 0x87c10280f71296 0x9ec139848908f2) (w 0x19d433983090606 0x57c35982b7136a 0x2bcc0fb824f052e 0x9ec18480c9043e)))))) (q (q (q (q (q (w 0x21dc4dac2b70606 0x246a5cfc15f10c2 0x2e7c144889d136a 0x3fc5c7815f037a) (w 0x21dc144891a936b 0x26d607f89b50d66 0x2e7e33089530bcd 0xe413a8b6b14f5)) (q (w 0x29ee15a80c513de 0x198a5c1c0ff1705 0x16c14f879706ca 0xba417f436596d6) (w 0x2e8e32088da9743 0x2dd63538b751705 0x2e0e297860d0d15 0x2e9657c89bd0679))) (q (q (w 0xdfc22983a50939 0x2e9e1fa84f509ee 0x1afc00080fd0145 0x12bc1c387170eaa) (w 0x10741918321010e 0x1d3c39186dd0daa 0x178c24e874d08a2 0x13d427983cd07d6)) (q (w 0x28e16385b50d0e 0x9ca07ec57f1749 0x3f2191c6070c2a 0x13d2051c0a30a5e) (w 0x11461938377128e 0x1a3a257c9e506fd 0x11444a385110c1a 0x24ba257c4af064e)))) (q (q (q (w 0x12bc2d883eb0756 0x24ac18382231706 0x18ac159872904de 0x814191851084df) (w 0x2bc44958451031a 0x2e9c13783030612 0x17345c1426f8c56 0x114615987291256)) (q (w 0x7e40ff83230145 0x114418183091256 0x18ec48e87650f2e 0x3f448a85470b26) (w 0x242c32f81bd174e 0x11d405888151136 0x1f744f588db0f7a 0xcc0228047129a))) (q (q (w 0x9644cd889d1296 0x27bc07d80c9019a 0x2452019c8f702be 0x24ac1b7824307ba) (w 0x13c18183090e1a 0x1c7c3cb84510ece 0x153418e87651202 0x2dc431e843f1292)) (q (w 0x2c447b8033116e 0x27ac46d87bd08ea 0x22744a58045008e 0x3ec06482591336) (w 0xce0af887513de 0x33432f826f16e1 0x252c023804513de 0x28e0af80fb113a))))) (q (q (q (q (w 0x1a1c19c839f09e9 0x1144297830315e2 0x2dc431e890109f2 0x236c019862b0146) (w 0x252c4f58045008e 0x57c07d80c9019a 0x2b9c1384033913a 0x3f61ee836e8147)) (q (w 0x3fc5ba8b8f0065 0x181c30a82768067 0x1a44111830683f3 0x2e72137c4bb1256) (w 0x2df2228c62d080e 0x1ca4159815f04de 0x1a3c22b810a895f 0x247426084f3026e))) (q (q (w 0xc1c11182210c76 0x1425780f305a2 0xad401c887502be 0x42e39482b30552) (w 0xc1c09bc2230d15 0x18ec48e84af9256 0x65412882770c0a 0xacc394810b002a)) (q (w 0x21d444e815f037a 0x28a085c03901ee 0x6f4085830916d6 0x1272051c0f702be) (w 0x17d427a84f708a6 0xe8c27b410b8b3e 0x42c2d883ab0aff 0x7e428b85151572)))) (q (q (q (w 0x18ac01080231662 0x636180008217 0x44c08a806d15ed 0x27ac5d1406d8276) (w 0x18ac53d8b910216 0x57c07b80390146 0x22745ba865f171e 0xce01980ff10ea)) (q (w 0x8ec183822d0bfd 0x42e31e89008147 0xa9c03645e391b6 0x4ac045808915ee) (w 0x4ec36b86db025a 0x22e4958b7c8113 0x2e32095c04f06dd 0x57c07d80c913e6))) (q (q (w 0x9bc43c412d90c2 0x2dac15987290c5e 0x2e34430815f13e6 0x8ec394412d825a) (w 0xcc144812c84df 0xce07f8b8f16ea 0x189c4ab828910ed 0xa0a019c033136a)) (q (w 0x1ca4153c2d50e1e 0x93407d89f516d6 0x1a3e06489f48beb 0x164c1b246bf913a) (w 0x2454315855311ee 0x24b435d8b31116e 0x3ec2fa80db13ea 0x2434126815f0d7e))))))) (q (q (q (q (q (q (w 0xd9601980ff113a 0xc2413882cf137d 0x57c15387290606 0xca35fc033049a) (w 0x3245cc46c39736 0xcc1b286bf0dab 0x1b5e3028aac8d7f 0x1b6e074863311ad)) (q (w 0x1afe1b280330d7e 0x72236ec63711a5 0x110445d879b063a 0x237c49689250b26) (w 0x18bc45288fb1232 0x15442a588f48e2f 0x1c5e06d80e90e2e 0x230c1778ae50e51))) (q (q (w 0x23344fa863716d6 0x93407d87171102 0x1aec35386d50db6 0x1b0c315862d0d7e) (w 0xd961b2803302be 0x22f235fc62f1225 0x2c6c18147178c66 0x246c4ab86b3056e)) (q (w 0x243c34785f48e9b 0x1d3436186271142 0x57c07f803306ca 0x1acc3538b788beb) (w 0xcc1b2874d0bea 0x2432019c15f01fe 0xacc16a81f715d6 0xd9618483070552)))) (q (q (q (w 0x17d64a5892501f5 0x8d43cb80e501b6 0x1ae435d889d122a 0xd96117815f06ca) (w 0xc2418382d50e51 0x1b0e35389b68d1f 0x1a3a1b2c3650065 0x1e6a36dc15f0db6)) (q (w 0x18bc3a6c919046a 0x1b5407d8b9900b6 0x1d3e11a878a8dab 0x1a9c35d815f0da9) (w 0xcc11783650db6 0x1afe16c86be86cb 0x1884486808b10e9 0x57c18383090566))) (q (q (w 0x1b563258b708117 0x1b54495864b1219 0xc2415983070116 0x2dfc48e408b82be) (w 0x8bc1b2808a8dab 0x3742fa408b8066 0x57c44e8ba301ce 0x245411a87970d72)) (q (w 0x22c35c86bb10ea 0x4b2019c3650066 0x190c1448b8f16f6 0x6e2019c3650066) (w 0x1a2c14185c90b82 0x4b617082930117 0x1992170c2e513a5 0x63c13b436588ea))))) (q (q (q (q (w 0x8a414145f58c56 0x1d961aa83828db7 0x3ca492caa104ed 0x1a4a496c0050006) (w 0xa4c30c49498b6a 0x1e41138acc9297 0xa0c3468947097a 0x253652e868a80f3)) (q (w 0x9dc216832b0329 0x1e6411a89169337 0x23fc11a8790936b 0x1e2411a88c693a7) (w 0x534168830693cb 0x27ce022828293d7 0x29ee07486330ff9 0x29ec550cb09102d))) (q (q (w 0x1fb41448aa094f7 0x4b2019c03314f6 0x8ec0fb825301ca 0x88c52e412d8402) (w 0xaec15681f694f7 0x2ab6074884a9543 0x2ae6019828b0c66 0xb12573c0b515e9)) (q (w 0x2ac2578c1e703de 0x1a2a58dcaa10446 0xa9c1118b758c22 0x251a5bcc2d9060e) (w 0x94c03c868d07e6 0x2de40fb8a5d0496 0xc0c1838201025a 0x6f431c891d05b2)))) (q (q (q (w 0x394070815f121a 0x1b0c55c889d13ea 0x13e429340799572 0x1b0e2da852e825b) (w 0x3ec44ec0230859 0x2de607488da928f 0x281203ccab900f2 0x8bc18382d90066)) (q (w 0x28160af807901fe 0x287c5418b171691 0x18f44e94a838bba 0x186c019856516aa) (w 0xc24327864b0c3e 0x141a4e9c0ff045e 0x1c343a0836f0bbe 0x1c7c39287670e6e))) (q (q (w 0xc743df80b50836 0x245c45c8b39087e 0x177e117890f11f2 0x23d459c8acb0f75) (w 0x22ea38fc909116a 0xc1c16c87258c72 0x1bbe05a86ee8ecf 0x23ca55ccb0b0f69)) (q (w 0x1bbc55c8b391616 0x177c38f8767087e 0x187430d8a8313a6 0x70c32785310c96) (w 0x8bc184829f037e 0x28140af807901fe 0x8bc18382d914fe 0x1e4325861f01fe)))))) (q (q (q (q (q (w 0x944fa41c382be 0x1941fb80fb013e 0x1e435c81c28bbf 0x2c2c2ef88a88387) (w 0x2a0c46c82350f16 0xc2446888bd053e 0x187430f88dd110a 0x8bc0df81c50c36)) (q (w 0x3fc325864f01d2 0x1e40e1815f0d72 0x2164144884080f3 0xa2c14288748387) (w 0x2a820e1c1c30bbf 0xfdc5aa809d0456 0xc24183856500ca 0x210238fc6b90c9e))) (q (q (w 0x2c5c42347678c82 0x193c50f857510a2 0x1a224fac0330d72 0x2c2c4234a058a3e) (w 0x215c11a877f0e3e 0x187c5ae884913ea 0xa7c5838b5b0c3a 0x6fc0e286b90612)) (q (w 0x215407f89d9045e 0xcc03c81c309a6 0x29fe31e886c93eb 0x192c58b861f10c9) (w 0x287c2ba886d10c6 0x70c14286b90c9e 0x2c2c5ae4ab98066 0xa7c0e18b5b0c3a)))) (q (q (q (w 0x104c38f88630c96 0xc240e281bf10e2 0x1e040af86b9045e 0x3fc55c8873046a) (w 0xa1403c80330386 0x2bec432471f93ea 0xcc0e186b90e3e 0x1e64fa828500f2)) (q (w 0x204c4e98b0b0fe9 0x1fe440d88051506 0x2bec30d861d053e 0x193c32583090ffa) (w 0x8bc0df81c501d2 0x3fc3f6815f0d72 0x1fa41458285102e 0x26da019c03300f2))) (q (q (w 0x172452e40798c66 0x22d207fc6910d1a 0x2a020e1c5550aa2 0xc220e2c68f04de) (w 0x145a137c2b30486 0x1a32347c6710c1a 0x1c7e52e81f705c6 0x9ec30885890ce5)) (q (w 0x9ee15b830304ea 0x274e57989b90ce9 0x27d645c831d11f1 0x9e01382090329) (w 0x2a0e30282dd0d19 0xa02020c041044d 0x5a4013422782d6 0x95e0b68256804f))))) (q (q (q (q (w 0x176a140c58f0cb9 0x162c2e945db8b16 0xd7e189835e8ba7 0x17522ebc58b0bad) (w 0xc4c1ae45d58b16 0xd6e189835a86bb 0xcf2208c3150821 0xc4419c433d8622)) (q (w 0xcee188833a8673 0x6ea0dbc16b036d 0x5ac0dc41bb82d6 0x17662c585d88373) (w 0x16c22d7c5890b5d 0x16242d645b18b12 0x6560b481948b5b 0x65a0c8c1690321))) (q (q (w 0x5a40cc419782d2 0x64e0b481928333 0x28ea32ec61b1551 0x5a44df4a3b8c42) (w 0x2aa62c58b28937f 0x19ea4c3c6b5130d 0x59c0d14ab9818a 0xd2618783488347)) (q (w 0x1dc22dfc5870b7d 0x207c4fc477180b2 0x284e3148a1293f3 0x2aea553c623154d) (w 0x18b45ce4abb8c52 0x1a3e311868e962f 0x278a579c2c115e5 0x7ac52c49e38622)))) (q (q (q (w 0x2c8e0f98b2294b3 0x2c2a0a5c14b0e95 0x11cc5a0474b8a8a 0x250e1cb89429617) (w 0x72254ac4711529 0xbe458d41c9846a 0x26ce0b489b29637 0x2bb2590c1e91641)) (q (w 0x1c6c1c34aed8c46 0x1b4639b86d0870f 0x1b6236fc7370dbd 0x1c1c36946d98e0e) (w 0x1b8e3aa86e28da7 0x1b3a370c72b0dc1 0x225400a46cf8e0a 0xe461c880148e0b))) (q (q (w 0x5218ac3150029 0xc2c00a43118622 0xc4e18980148617 0x5218bc3170029) (w 0xe5c00a438b8716 0x1c1e4138014872f 0x5238dc88d0029 0x220400a472b90fa)) (q (w 0x1d5645080148e6f 0x52413c8a50029 0x221400a487d9132 0x218643080149103) (w 0x52442c8910029 0x211400a48899112 0x1e163c28014908b 0xe6a00ac7ab0029))))))))) (q (q (q (q (q (q (q (q (w 0x1fc41cd40138026 0x26004839a8f57 0x1eaa007c00f0735 0x203c382439b901e) (w 0xc2e3f7830a8e0b 0x2a7a18bc16f062d 0x1f9438347ab8c42 0x1c6e402871a8e0f)) (q (w 0x1cda395c7f50e55 0x206c3aa47378ff2 0x1fc640f88268eab 0x2202413c81310f9) (w 0x1fb4430487d8ffa 0x2206404888490c3 0x2112442c8011111 0x1dec3c248458fd2))) (q (q (w 0x563d080148ef7 0x250a3c2c62715e5 0x154c0e44889871a 0x22361758b1a8393) (w 0x2c82448c6a51699 0x1a6c57648958572 0x228612689ec9133 0x141a452c17904cd)) (q (w 0x840ca494382f2 0x270a4f6c277124a 0x2434004800f0026 0x39406d89c2953f) (w 0x2bce02781ce95db 0x1dbc58dc6cb04c5 0x2c860bc85930cc6 0x2ca62cf83f10bf5)))) (q (q (q (w 0x2d0625a84bd001d 0x2d262d7820f0ce9 0x1dc40ef81ff0331 0xe0a3b8c1af0ad2) (w 0x22ea5a6c3f50af2 0x9da5aac8fb063a 0x2dee1268b5b830a 0x14d629a854311fd)) (q (w 0x13ba5a4cb490ce1 0xc425c6c4bd07ce 0x2e3e214895b0816 0x2e4621383a71691) (w 0x2e6607280db0e0d 0x2e6e07280db1089 0x1a34348820114f5 0x131c16f83070606))) (q (q (w 0x223416e830694f7 0x9045b0488d9542 0x2d8618483030472 0xc0a5cec2d5060d) (w 0xa7c590488d911a 0x2e9e0158272974b 0x7dc591cb23049e 0xc241818785043e)) (q (w 0x9c0924ba984f6 0x24c427f4bab84e2 0x2ebe1ec836e975b 0x16ba544ca8906dd) (w 0x26e25d8c3ab0416 0x26e633b8675040a 0x2ea25d9c6510d19 0x6525d4c2b70c4e))))) (q (q (q (q (w 0x9cc13a802b0416 0x2ed633b86750c22 0x2ede0b8819b038d 0x2c8e1278b2304e9) (w 0x2ee6120823903ed 0x2eee1e983d7070d 0x2ef60b38165038d 0x205c4868bb90f2d)) (q (w 0x21d407787dc977f 0x15442a388f69783 0x21e416f87c89787 0xb5c16c87e0978b) (w 0x25d420c4bc5978a 0x2f2626e872f178f 0xf245e5c4c3153d 0x2eca5e6cab11766))) (q (q (w 0x2f3e34d84c705be 0xcea5e8c1ff0329 0xd3c1bf4bd3805e 0x2f5e1d5867497ab) (w 0x2f363288985179a 0x2a7a5ecc34b1269 0x261433a83ab08fa 0x3c3f84bdb8ca2)) (q (w 0x2eca5eec9130012 0x119420c4bdf8d36 0x59427f880297c3 0x227c2c984fc97c7) (w 0x2eb25f2c30d1116 0xa419d4be78b26 0x18b44a74be98752 0x2fae1868416929f)))) (q (q (q (w 0x2eca5f6c69b1309 0x1ac45f685a51256 0x2fc61a8843a97df 0x21ca5f9c6971455) (w 0x21e443887ed17de 0x2fd634b8bb297df 0xb6418082b301fd 0xadc4dd4bf78d4a)) (q (w 0x17043004bf98c4e 0x189c15b8a7897f7 0x3c009886097fb 0x114c1d584c50012) (w 0xadc16d898517de 0x21dc43c88710c4e 0x21dc358887297df 0x1a6c358891897ff))) (q (q (w 0x245c352891e9803 0x17043484c019802 0x301631688ca9807 0x1584603c3510a4d) (w 0x131c3e44c098b82 0xf3c1b64c0b90f2 0x303e0178310981b 0x24009800f0e35)) (q (w 0x30163138c049823 0x303a296c5c10a59 0xe9424d4c0f82d2 0x16944c24c13885a) (w 0x305e31382c1182b 0xc1260cc0130625 0xb7c0a280ff0486 0x6cc2944c1b8d4a)))))) (q (q (q (q (q (w 0x90c07f4c1d8b8a 0x2fde35282d917ee 0x4c004800f10f9 0x28941b74c1f91ae) (w 0x1a4a610c4e1144b 0x14b429382270c1a 0x266a611c3510b82 0x18b412880c1124a)) (q (w 0x289c271499b929e 0x12542408a9e944f 0x309e39a84e2984b 0x30a6352892b01fd) (w 0x90c11d892b1299 0x2a740e5494d8d4a 0x26ea615c1a10a06 0x34e31682b501a6))) (q (q (w 0x10ea611c5611845 0x17045714c2d8a32 0x1a942e0894d0ac2 0x2fc62038bf0985f) (w 0x30c61f183ed153d 0xcea619c2931645 0x30d6215842d074a 0x19ca060c0050182)) (q (w 0x12b448f4c378caa 0x12b452d4c398fbe 0x30f60078c0e9877 0x10b41d280090675) (w 0x18342944c3f8856 0x157c34e85c10d12 0x1a2430685269883 0x157c62085c10a46)))) (q (q (q (w 0x4c5ee4c418d3a 0x131c3e54bdd9226 0x1a544c247cb9146 0x2a3e2a98a8e9887) (w 0x1a4a622c5930bcd 0x8ec0fb4c47878e 0x5a41394c498486 0x305c4954c4b82da)) (q (w 0x31363088276982f 0x1ca449585cd0d21 0x11ac43b4c4f8566 0x314e39784da98a3) (w 0x1b12512ca2509b1 0xd4c60c4c5588d6 0x3c4134c198696 0x137a62bc9090026))) (q (q (w 0x316e2f38c59952e 0xe0262ec407129d 0x6da62fc9bd067a 0x318629585270452) (w 0x318e1c189bd0801 0xe0e1c1802306f9 0x9d2632c33d06f9 0x8b42eb4ba7974e)) (q (w 0x310e5eb8c4298cf 0xdfa634c03906fd 0x17602e832907de 0xdfa635c4570501) (w 0x17243454c6d867a 0x168c247843098df 0x31ce235892898e3 0x21fa63ac7090691))))) (q (q (q (q (w 0x16643304c7797d6 0x69414145999276 0x31ee261843a98f3 0x149c54cca990a51) (w 0xf1c1ae4c7d8cfa 0x10e41ad4c7f8a3e 0x432640c047078a 0xe3424c4c838152)) (q (w 0x1cd43af4499893e 0x321635b864e893f 0x1ab44c04c878aea 0x11d4645c83d1913) (w 0x1e8c07d80cb1056 0x37c3838b5700c2 0xf8427a4c8d81b2 0x255225fc4bf191f))) (q (q (w 0x25ac41f4c918b6e 0x115c41e85931922 0x2425b84f308f2 0xd7c1bf83cd07d6) (w 0x15bc4198831097e 0x1ae432785310aca 0x1c1c03080fb005a 0x20dc06c80df01c6)) (q (w 0x12de64689871072 0x192a25fc639107d 0x88c31b883f164a 0xc1c10089870496) (w 0x193c2b288330606 0x175c345496b8d72 0xa4c31b883f097a 0x20dc4b582391772)))) (q (q (q (w 0xc1c18189870fca 0x1ae432785651066 0x11e400480d692d7 0x4740528af1090a) (w 0xfac1bd824b01f6 0x13d427983f707c2 0x193c183820112d6 0x261c41b86b90606)) (q (w 0x1aac4c0411d84b2 0x474575882092d7 0x2c9603280fa823b 0x134208ec6b90239) (w 0xe9427b84f10d3e 0xdfc19e8389071a 0x323634f864a89e3 0x208a649c6391059))) (q (q (w 0x18ec41f4c958c7e 0xeb408d8084992f 0x26c04e8203004a 0x2761e2835e810b) (w 0x1c1c016837f0872 0x1094278411b814a 0xc073804706fe 0x10b208dc0fb0236)) (q (w 0x2e6464a42038c3e 0x13d427b811b00c2 0x193c2b785651066 0x12ec079411b8d72) (w 0x192c30286891682 0x20fa278c6b905b2 0x2942788b418c6e 0xfac1bd85d701f6))))))) (q (q (q (q (q (q (w 0x261c41b811b07c2 0x1ae432785651066 0x3ec49680d68237 0x46c16e8b4086f7) (w 0x1ae432785651066 0x20fa08dc4b7023a 0xa5c339411d8c5e 0x1e1412581f70b3a)) (q (w 0x20dc15b8309043e 0x2e6225bc6230fca 0x3a464944f196ae 0x208c16c8987907e) (w 0x32407d4c93850e 0x18d44114c9580c2 0x32664108c951732 0x1a9c49582b31629))) (q (q (w 0x326e320882c962b 0x46c41d8c931931 0x1acc313827a9927 0x3276319882c84f7) (w 0x18402b870701ba 0x327e08d883b01f6 0x326608d8c991075 0xb429285210701)) (q (w 0x3dc5cc868b16a2 0xa4c147811d16c6 0xc1c578820103ee 0x197c3f288370606) (w 0x1a9c08e44f189e2 0x964143882309e2 0x324c08d883b1932 0x3a464e44f1993e)))) (q (q (q (w 0xa1c64fc8231933 0xc0c15b88211943 0x324c278883d0d66 0x1c1a08dc11b1076) (w 0x46a278c0d901be 0x1674338411b82be 0x328e102824a9927 0x19da446c2d91119)) (q (w 0x31245ce4ca39946 0x2a0654082ad1542 0x57c359888d0239 0x1f9441b896b1076) (w 0x2341f48084973b 0x1c1c25b800f00a2 0x2ea405d80c90606 0x1f9441b827b056e))) (q (q (w 0x21624484790d66 0x2084143896b1075 0x2165ce8823010a 0xc0c184821f13a5) (w 0xa1c4108627056e 0x20dc042896b1076 0x1acc5ce88230fca 0x2b7c20b408582be)) (q (w 0x164c28b8830811b 0x2d1420d44b78b22 0x10724e9c31d087e 0x2b7e27e874113ae) (w 0x1c1c06187a308ea 0x2944e9882d01ce 0x164c0af80fb0162 0xc74042883d1072))))) (q (q (q (q (w 0x2e7608d88291062 0x20ea652cb351075 0x2e64411828715fa 0x20ac07d89930196) (w 0x208a4c9c15f173a 0x18743254b9d9936 0x327a654c6b9194f 0x313c1814cab8c6a)) (q (w 0x20ea656c6a7162a 0x264c6548caf9956 0x14c42a78ca49327 0x46c41488391326) (w 0x329632088229327 0x17f418385a11255 0x32c62e0894c9953 0x208c59a82871075))) (q (q (w 0xa3c4a68b510be2 0xb4c18187291042 0x8ec35d815f1892 0x32ce41b87e51962) (w 0x32d641d82871045 0x12ec21d8c7f0d11 0x35c1bd8003196f 0x3ec3028609014a)) (q (w 0x20ec59a8c8d15f6 0x2c744118821050e 0xc2416c82dd0e52 0x20dc65989af060e) (w 0x1aec0af811b0fca 0x18f4416437b9326 0x20ca65dc0e31973 0x32bc50f8cbd8c6e)))) (q (q (q (w 0xdee1bd883f1326 0x20824c9c63b1045 0x18bc41d4caf850e 0x20b40748992997f) (w 0x16c1ff4cc18c72 0x3741ae8707143e 0x13d402383a1077a 0x192c30484f30876)) (q (w 0x32be65788229987 0xf2289c5910a25 0x1704654403b8076 0x20e441988311966) (w 0x20ec2a7853d0a92 0x1f9441b8531166a 0x1a9c0af811b1052 0xb743948cae807b))) (q (q (w 0x20dc183830905b2 0x18cc41d4ca98fca 0x331630e8c8c995f 0x32be660883f195e) (w 0x1c3412f89310a0d 0x1df41ee836f13a6 0x1a9c3f2883715de 0x97e2c9831d087e)) (q (w 0x2c744e980b50f45 0x20dc34585cd13a7 0x274a663c6a70fca 0x164c12f8cc705ba) (w 0x1f9441b88390b02 0x329212fc8311052 0x1884410825f1122 0x20ec59a8c8d0c0a)))))) (q (q (q (q (q (w 0x20f408d8caf0c66 0xdec025815f010a 0xf6660883f007a 0x2161de83c11859) (w 0x32a4659809707fe 0x13d4279883b0742 0xf441684bb1986 0x46c660883f0d4e)) (q (w 0xd7201ec37b02be 0x3dc1de8821195a 0x10ec27a82870072 0x3a420384bb1046) (w 0x57c08d87e5106e 0x1a9c01e882b06f6 0x25e41d811d193a 0x25a08dc0230e0d))) (q (q (w 0xf601e882b15fa 0x325c04bc6a10c95 0x2e6208ec2871076 0x2e64411425f8196) (w 0x32d208ec0cb023a 0x47608e861f04be 0x28ca12fc097107d 0x20b456084b70886)) (q (w 0x101c232883d1072 0x1ab435b83db0c26 0x192c3be82030852 0x16c01080231052) (w 0x187c04b80fb00c2 0x20e41ec8a2486f7 0x20a419d84430ad6 0xc641bc8465074a)))) (q (q (q (w 0x20b456082030856 0xdec38380dd0816 0x187c5068531012e 0x12c01c8ca11076) (w 0xf4417811d01f6 0xde649e84de823b 0x20e415283df0cca 0x1adc3d1877d107a)) (q (w 0x4e40a8815b0d5a 0x1e8c238883c86f7 0x192c0a886ad06f6 0x187c08e803d105e) (w 0xdee04b8ac0823b 0x38c3e284ad04bd 0xdec30f803d105e 0x47430f803d105e))) (q (q (w 0x97e356864a823b 0x296a1bdc0e91059 0x2fb225bc471054a 0x172455083010bda) (w 0x12b454a45ed9562 0x474650883a9123 0x223634d888c823b 0x12411485250371)) (q (w 0x24f634d8ab08a4b 0x3ea4e9c6b11501 0x2a060618a2580b6 0x4f409f87a30efa) (w 0x4e45cc80e10f8a 0x39411481b8985b 0x182c327828316ca 0x25c35086d70c0a))))) (q (q (q (q (w 0x326441d8987193b 0xdee21e837a9933 0x11ac52d825d1791 0x12b408e882b185a) (w 0x322441e82d70f8a 0xb6441f803d105e 0xf4417837b1932 0x20fc65f811d1056)) (q (w 0x193a16bcc9905b2 0xb5c5ce437b8d3a 0xf1c28f85d69793 0x181421d8a830d12) (w 0xf7c2f34a838c12 0xc243be822f185b 0x32663f2883715de 0x12be15c84af1639))) (q (q (w 0x32643a883df12fd 0x17742c98a830942 0x1f94577877d0a62 0x4fc6248839106e) (w 0x2bbc18482d30efa 0x38c3e284af0606 0x54430287e5106e 0x322441e846b192e)) (q (w 0x1874418864f1056 0x18fc41947518c96 0x1b3c0384c998abe 0x137c1ef83d71776) (w 0x40441f8a830942 0x44c31d817d02f6 0x1b6439a82690f9a 0x19a43b7876d0d96)))) (q (q (q (w 0x4f464c88390b26 0x20c42358835104a 0xa9441580b50c3a 0x1c407187c480e3) (w 0x193c32587510f46 0x325a038cc89107a 0x1c603881018d42 0x1cf20bec0570629)) (q (w 0x1c45e443d78ade 0xb5c41182871076 0x1c601e882f023a 0x4762f28a9709c5) (w 0xa1e137892b0605 0xb5e414853d1065 0x25c41f89871325 0x1adc32546cf8c42))) (q (q (w 0x32ac367883a8ea3 0x20ea038c0711042 0x14340ca46cf8c6a 0x27fc3344835805e) (w 0x3ec01c8706930f 0x2eee01c80fa9327 0xbec1384bc985f6 0x325e011802f01f6)) (q (w 0x26ba64cc44f14b5 0x293c3344ca18d4a 0x9dc4928194949f 0x32a63168274994b) (w 0x1922655c54f1071 0x148c2944cad8abe 0x13e428845238a4e 0x1a742b58648995f)))))))) (q (q (q (q (q (q (q (w 0x156427c8a6c9967 0x1b6e11686da996b 0x175a4f9c24d13e5 0x305c2f64cbf8792) (w 0x33061a284348bdb 0x6cc2e68b7516c5 0x330e02281b896eb 0x2982663c593127d)) (q (w 0xb6a664c2ab1772 0x148a665c2bd0926 0x1922666c55909f2 0x101c2134ccf8ab2) (w 0x52e664814a99a3 0x109a664c6a10d19 0x8740dc4cd38656 0x335e1fa860299ab))) (q (q (w 0x3366224831d083d 0x13d266dc53309fd 0xa544df4cdd87ea 0x13ca66fc3090606) (w 0xb42154ce18d72 0x339630f8ce3884e 0x31fa673c15f19c1 0x193c3448a830aea)) (q (w 0x228a541c6a1012e 0x10ec5418ce98c76 0x117422f846110be 0x2a0e02f8a0a88c3) (w 0x33ae2bd856706b9 0x303a5f5c46b17d5 0x33b6138827504a2 0x220a677c0a70615)))) (q (q (q (w 0x217c2308cf18c82 0x33ce35088a288c3 0x1a424e4c9c904c9 0x32c6774cf58b92) (w 0x298e09f8a6299df 0x118467bc6351135 0xd34293446190be 0x61c1384cf98b96)) (q (w 0x33f62e0868899f7 0xc2a67fc07f1289 0xf9c680c0130012 0x341605a82649a07) (w 0x642544c3db1511 0xfc46814d078416 0x342631a885e9a07 0x10b266fccdf04e1))) (q (q (w 0xe0c6324d0b8656 0x335c1fa85a318cb 0x194415d86728b47 0xc2a66bc5ab0c46) (w 0x290a053c0a701a2 0x322444d4d0d861a 0xfa427a4d0f9a12 0x344e36587429a23)) (q (w 0x1a545d94d1584ce 0x2d44f082649a2f 0xe9421649e1861a 0x101c60989b09a33) (w 0x34642154d1b8c3e 0x304e609842a9a33 0x2a22097c12f01f5 0x21ec3c184430282))))) (q (q (q (q (w 0x4bc025806100b6 0x4241868a0d0a62 0x304c44180af062a 0x1ea42388cef1a36) (w 0x187c443889f0fde 0x217c2038cf0825f 0x45c01180fa9513 0x187c544842b085a)) (q (w 0xc2c0538d091136 0x45e1ab8934814f 0x226c68780a7025d 0x29e05484611a12) (w 0x4be42f8bd919d1 0x1a4a544c93519d1 0x38c086829b052a 0xf1c67480a908c2))) (q (q (w 0x217c0978a891902 0x2a2614a8cc8825f 0x18ec45180e3021a 0x226c230885f086e) (w 0x4bc207860f1a12 0xa6c544412f9106 0x10de31f888e881f 0x320a544c0e31105)) (q (w 0x2a2431d88a3081e 0x33be5f28896881f 0xc0430e85310be2 0x1a84325868b0c9e) (w 0x320c148829b052a 0x1c8c39d84cd1a37 0x347644f888717d6 0x3474093863b0f95)))) (q (q (q (w 0x49e441887f081e 0x103e1a885651379 0x1cec31d8d1b1145 0x1a4c45147cb8e46) (w 0xfb421c85d70c76 0x346e1948385137a 0x64c68ec62104e9 0x103c68d856f0af6)) (q (w 0x18403f83290062 0xa4414d82950012 0x4240f481ef0532 0x224c0548c830616) (w 0x2a243e5841d0162 0x4bc093844910f6 0x118442f830d1106 0x221c2358d091136))) (q (q (w 0x343c44f80a710fe 0x29e30e8cb280ff 0x1fe42f864100fd 0x1a32084c8931a05) (w 0x33c2093c29b052a 0xb7c641412f8976 0x18140978cc9024e 0x217c67486b9191a)) (q (w 0x1fc684889b08c2 0x49e0bc8d1480ff 0x11c21d412f9a1a 0xc3c2248a8a8523) (w 0x101c1484295861a 0xa6e35a86468533 0x1452207c59d0a21 0x11429544618672)))))) (q (q (q (q (q (w 0x1fe073807e8f97 0x217a544c15309e5 0x1fe03f88830c82 0x1a32451c6391145) (w 0x782659c68918ce 0x19bc13a4ce980aa 0x340e58b84290c2e 0x2b3a685c6291a15)) (q (w 0x2b3e2038625018e 0x2712687c2d105fd 0xd541c049c58c1e 0x324e3118c929a2b) (w 0x13ca2bfc57f0ced 0x31da68dc6b302be 0x42263bc465090e 0xcac2144109801e))) (q (q (w 0x13da690c0cd1a3f 0x102c2154d2382be 0x34060078d009a4b 0x42261bc59d186d) (w 0x3402084c3e71126 0x87c2ff48939126 0x349e2058d0a9a03 0x2e2a694c4f90a29)) (q (w 0x12e44494b8b8c46 0x18946654d2b8966 0x34b60af84f49997 0x34be1df83c10d21) (w 0x1ea44f0c2a513c1 0x109c30786709a63 0x34ce312839f0746 0x2cd269ac06106fd)))) (q (q (q (w 0xcc01e8d378af6 0x34ee35c8d2c9a73 0x14c42b8857719dd 0xf4391864f0e76) (w 0x2d44f0841d0066 0x210a01ec89f061a 0x21fc3d4803d15d6 0x120c244848b09ce)) (q (w 0x348a01ecd3b08ca 0x10da01ec03d0d72 0xf444d44e78abe 0x192c44d403d9a12) (w 0x10fc44149e19a12 0x13d427b8d2b18ee 0x4bc05a87a902a6 0x159c43d88250066))) (q (q (w 0x275c31f888f0aca 0x21fc5f2888b0e82 0x187c30d861d1086 0x226c42f89e10c42) (w 0xf6298803d1a12 0x4be232847b1a61 0x342444d803d0c9d 0x225c50f8436807b)) (q (w 0x342444d885f007a 0xf6684889b0d72 0x192a4f0c40d0521 0x339c44d44eb89d6) (w 0x342444d84eb1a12 0x2bfc5f244eb807a 0x73431f819b111e 0x1c5438686ed1262))))) (q (q (q (q (w 0x154c11a804f06d2 0xef444b887b0f06 0x224c08483e107d2 0xcc1e6830d061e) (w 0x4bc43f41098cbe 0x188430f84631086 0x42427586050c12 0x342444d807f10be)) (q (w 0x227a03fc033007a 0x342444d807f12d6 0x1fc6958cf080ff 0x15dc44b407f90be) (w 0x4be2b3864c8213 0x13ae3278567086d 0x342444d885f0d72 0x217a03fc07f104a))) (q (q (w 0x13ae684889b09d6 0x223c65a896b17c9 0xda438689310c7e 0x13ac4128553009e) (w 0x226c42f830d061e 0xe8c1cf83cd1a12 0xfc444b83eb10f6 0xf403f83f30f06)) (q (w 0xf6684889b0d72 0x221c14a8afb10fd 0x1fe3888531007a 0x1fc43d8565086d) (w 0x198203fc64f10be 0x222c2c9807f0ed6 0x186c44f846b0c3a 0x187c43f803d110e)))) (q (q (q (w 0x18ec679403d8c96 0x318201ec03d10be 0x1fe2b283510f96 0x193a14ac9630cfd) (w 0x225c42f86b709ce 0x6f42c1403d807a 0x10de1ae843a86d3 0x346424d839308a6)) (q (w 0x544062812289cf 0x1e0e124809e89d7 0x33423e5c0cd1361 0xf467b48938656) (w 0x217e074803d90be 0x184c28a8d070a1d 0xfd41c249638c12 0x217c319888295ff))) (q (q (w 0x33be05e8d2698ef 0x18f4678c0e91105 0x33ce01e875b111e 0x33cc63bcc771135) (w 0x186c34a864a99e7 0x2f944e78bea99ef 0x33dc4514beb913e 0x2aa25f5c43d17d6)) (q (w 0x25ec36d8d098d42 0x2094303860b0a46 0x151c326864f111e 0x222c5f585310a66) (w 0x25a5f5c03d0bba 0x21fc4518d278c3e 0x226a451ccf317d6 0x27da451c8a30c66))))))) (q (q (q (q (q (q (w 0x157c6424beb80ce 0x226c31e888f1a57 0x33c445188970c66 0x2c1c443488f807a) (w 0x4244124897911e 0x14c44458d0d17ca 0x21ec21f836a8213 0x54c07d8b570096)) (q (w 0x107243dc30d061e 0x107618680b508ea 0x10743d480c310f5 0x275c07280db0616) (w 0x14c408487410e26 0x223c443896b113e 0x217c4418cf3007a 0x187c43f86211086))) (q (q (w 0x223c4438b35112e 0x1894213410998ee 0x18b413b430b890a 0xe34266441d819a) (w 0x1ea62b28b34899b 0x283242fc15f01f5 0x1adc57d487b8aee 0x220e0668bf890ff)) (q (w 0x18ac0c380bb04ed 0x68e37181a29117 0xdf41c183a70679 0x2400987368dc7) (w 0x482447c8c5001e 0x176244bc48b00fa 0x93c139489f8446 0x8dc4c548a3830e)))) (q (q (q (w 0x2f9630d864c9317 0xcf601684250679 0x11b4526813d14a9 0x31de017819094ab) (w 0x2678c4f912f5 0x3a679c0b3016e 0x7da686c3e107d6 0x19d4338820f051a)) (q (w 0x24240048c569a63 0x224e314889298af 0x280263dc40d18f5 0x4fc2704a01854a) (w 0x15746784d3b87b6 0x98c0fd866899e3 0x7ee49d89c10546 0x12bc69ec611054d))) (q (q (w 0xb643538303163a 0x34fe31c87fa895f 0x34fc074863b0fd5 0x350617d8b309a7f) (w 0x34fe3508d3f1039 0x17d2039c39d00e5 0x188412f439d8192 0x35161ec8a269a87)) (q (w 0x13726a3c2d518f1 0x1a845754d49895a 0x353631b88069a97 0x19826a5cd4b103a) (w 0x2ae43b5879f08e2 0x200c2c98be30e76 0x14c42af85591022 0x2c243ff8d4b0ee6))))) (q (q (q (q (w 0x9343108d431032 0x164c4938be29a87 0x3545ad49279006 0xc742814b5b8c5a) (w 0x1fea6a7c1651a97 0x350c40a80e90c66 0x2ef611a8bbc9a87 0xa0a595c1b31655)) (q (w 0x30226a8c1b305aa 0x12143e54d5389f2 0x185c13b4d558c4e 0x356631a87ea9aaf) (w 0xc0a6adc18d154d 0x189c3254d5d8292 0x35862038d0a9abf 0x20526b1c5c11561))) (q (q (w 0x1fac6af8d658c6a 0x13e46034d5f9a86 0x205434a881c9acf 0x1fac6af86350c76) (w 0x1f2c3fb4d5f9a86 0x14c4493846508d6 0x1ffc408864d0eb6 0x357c40c869f0d3a)) (q (w 0x207432087fb0c42 0x1fac31f88070c76 0x19226afcaeb1a86 0xce26b4c5770d3a) (w 0x11ac20c4d6b874e 0x57c06687629adb 0x266e205899a9adf 0x2f8e401859317c5)))) (q (q (q (w 0x228a687c1491a1d 0x2cca451c62b0552 0xa1c13787291256 0x1fac6af8d64850f) (w 0xb644f44b339a86 0x14a41e3835a93d3 0xa0a6afc97b1a87 0x5442574d6584a6)) (q (w 0xebc10885ae895f 0x1fcc6a788029ae3 0x35ce0ad83069a9f 0x13da6bac5c91541) (w 0x8142d74d77877e 0x18cc04b88149af3 0x193a6bdc639103a 0x18143058d7d96ca))) (q (q (w 0x18cc40a86a11af6 0x18e440e86410fd6 0x31f26bdc63d100e 0x157c2e086490c0e) (w 0x15dc327469d8d3a 0x1faa6c0c6b71aff 0x157c403863f01d2 0x32166bd87fb190a)) (q (w 0x2f8c6a6c5591a99 0x321440886f90e76 0x34fc3254d838a62 0x15ec6a74d3f8c3e) (w 0x34fc3fb85310ae2 0x164c39e88029a9f 0x20643ff846b0cc2 0x193c6c2c6ad0d72)))))) (q (q (q (q (q (w 0x1fdc64288111a9e 0x1dbc37c873b1a7e 0x36144084d4f8d96 0x1dbc69f87f7190a) (w 0x151c5f14d858d96 0x187430d88031032 0x1be439d8c851022 0x191a6a7cd4f0fc6)) (q (w 0x192a323cd4f1b0a 0x360c40c4d4f9a9e 0x353c35086ad103a 0x353449346478c8e) (w 0x207440c87ff08d6 0x204435086ad0d72 0x34fc3fb8531190a 0x15ec3a587f29a9b))) (q (q (w 0x3534325861d1006 0x20640b28c851022 0x353e69f87f71912 0x262c31b82d31039) (w 0x353c14f83090606 0x201c59b879f02a2 0x59440581630ace 0x34fc3fb8b330fce)) (q (w 0x322440c8d4d0c8e 0x1de40ad830882c7 0x71c5de829f045e 0x3a43f5828504c6) (w 0x1d0c37681630fc6 0x322430e881917c6 0x1fec0b281670c96 0x1f9c64288111af6)))) (q (q (q (w 0x353429886471666 0xd4418c838082c7 0x1fcc403850500ce 0x15142998b430fc6) (w 0x198449387690a8e 0x187423588030b26 0x2cd432688190ffe 0x35ec3fd81651912)) (q (w 0x34fc3fb8c851022 0x17c07d416382c6 0x1fec0748d5882cb 0x58e0b188151af6) (w 0x15fa0b3c02f0671 0xaf44e345058912 0x10a43148be88aff 0x304a323c42b024a))) (q (q (w 0xe9419e47798196 0x1e7e30f89b0867b 0x358a3f1c69b19ad 0x18b43e547e78d2e) (w 0x15fe358857e8f97 0x334a3f5c6a31719 0xe8469947f38c52 0x1fee3118c368fef)) (q (w 0x13aa3ffc621174d 0x55c44b44eb856a 0x200e2b28be482af 0x302403c47d1111) (w 0x444cd40c18c5a 0x166623985989017 0x26ca408c6511885 0xc3b848158d36))))) (q (q (q (q (w 0x20660668b8e8ee3 0x2fba40ec62517b5 0x189c5da488997fe 0x249e0168c96912f) (w 0x305a143c6a5050d 0x14e4615499b8d4a 0x17b635285ec9363 0x100a2d1c6af0b45)) (q (w 0x133a201c4050712 0x222a202c4cb0726 0x102c06044cb84a2 0x133e34a88108183) (w 0x30ba02cc0590ee1 0xb945ba4771871e 0x17b631385ec9023 0x222e29f854b11e1))) (q (q (w 0x30f24d9c17f17f9 0x2ddc16b49c78026 0x2cce6b8812485af 0x12f43444b378cee) (w 0x105a5bac6050b96 0x1a645154b05960a 0x2e3e1d38676971b 0x19220b3c3a502cd)) (q (w 0x344c2814bb58aee 0x143419d4bbd84ce 0x2f8e68c8bdb805e 0x2f96066862d162e) (w 0x844f680550629 0x42a5f4c1690c2e 0x23cc6084bef8c66 0x3046328861897ff)))) (q (q (w 0x77a60bc15909ed 0x2412615c0550356 0x18d443c4c2f8c62 0x2bac48e80e9186f) (w 0x39c06e87f0987b 0x237c68e80789887 0x182c3258078990b 0x30f46428c3d11be)) (w 0x187b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(19,125355601207437),(25,15099961385),(29,1044962122310688903),(30,1491011),(32,113260906135695),(44,8523422693281852891271),(46,923348437818286213),(54,25942836127355921462632720756362311845709443399697),(56,11274756136),(57,9887945740058838016004),(60,17047683159),(63,75264155684704446714396840),(66,9445881505704490705103),(67,389300641935207681905832887037490209366020),(68,38365811920806453636391324482660552923475228131345),(69,42540468498609103542788855944636022918),(70,4612100397977322422332),(75,17114800372),(78,1035950524204638342),(81,9445818463005818871968),(83,140204444623077),(96,1026937826452086931),(103,846776247090651269),(105,117110270763165),(126,812122821762932697843544236040),(127,77380661380303427791585442),(128,1157562004706615336),(132,67),(133,136354877866071),(139,1148544913002610895),(141,7268773850052505419816),(142,2292184663456931934276724996833312),(147,13171430162980866957332),(149,812120101089506725772176728081),(150,1071984270167023814),(151,136905574113449),(155,9445881521095975510191),(165,9445786897123208568977),(171,8301958157414907936913),(177,35),(178,92919471177861),(179,995412079304810661),(186,37782769240638636215836701),(190,7785431311700773118084),(200,810742502202318980),(201,1026919682631073957),(202,1026915284316102788),(203,1026919682362613892),(204,1026919682631049348),(209,14647174191377277050886),(219,819750800968704134),(220,1035923583082487942),(221,1035927981531652230),(225,1080973869852729385),(226,77380144839922725451743392),(228,34156139297190099395354641),(242,14610298719827390726178),(252,124806717800596),(253,15385147558008480768045),(257,1121513419298078868),(275,12819169447),(299,837769598330101906),(303,16980582644),(311,1153054007906115744),(312,103366241058964),(317,9335065910729866739860),(320,1144052860663316666),(323,9408924973757076095136),(328,122060220809351),(330,314470019017617729175188652064),(332,122060220833927),(333,1121530463808979169),(339,1153022121867600032),(343,8633927506343123763357),(351,3481969),(360,1053947327709200543),(363,1035937876733272169),(365,1148557009576755388),(368,9408893424920318804130),(389,1139534415078768836),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(401,124807187701924),(412,954875284611965060),(413,1026932878649892996),(414,125359158239381),(420,12027736550504854511622),(429,963883583378350214),(430,1035941177416278150),(431,1035945575865442438),(434,1711436583582269469),(436,9150634525732254580777),(444,14056855885013754445856),(445,140204444623080),(449,1044949476249747589),(451,15053020595190753755202),(453,923326993851793540),(456,932334193106534532),(459,986377388634980484),(461,119860593524899),(462,125906229543045),(491,16711983305),(513,1080987069898621072),(514,1144037465621446814),(519,76473561187228334476247204),(520,981902380739747986),(526,117110136520868),(532,120960574849172),(536,9445881522748330311893),(539,69521425950599287018160262),(552,118211795779765),(560,4949482416688578056024804088381572),(588,1135030266232471708),(591,3088737),(599,9408893443612016394397),(603,37782510954694208404062237),(607,139649251729448),(613,125906229469331),(614,9371954918370355814558),(615,9408979025203169960124),(627,2810226048824822037575875062331173230079017094),(629,120958427046042),(632,92369648123944),(642,9445872500153832145056),(645,5192923331761572817436508843057330),(649,1044961020786016365),(652,1153061708313116883),(657,9187550532977523703905),(658,131404995559591),(662,9408924972660920205478),(666,1080990362527146085),(703,139104395829405),(716,1878069770868924493),(717,1121525515468800072),(721,5132046386948918436923737523142832),(726,1135039063399366828),(727,1080994217999302828),(728,1135039063399170220),(729,5192920853161189796119410466226348),(735,13503584176538181550126),(745,1144046262788341966),(746,1144046262788341934),(747,1080995317645164718),(748,1144046262788145326),(749,1144045712428351662),(751,1116992766971650089),(753,136354878636152),(758,9408979020804452163746),(762,1031423832416747653),(803,544758000333995134207485255828),(814,1121531005711491109),(827,1153060608667254972),(829,1098977826827378836),(839,77380587570812985120686244),(846,140204444623079),(863,129205435555961),(864,14647012050793696116740),(865,1040455772025438319),(866,1878051628054650948),(867,1878069771674361948),(868,1715930838636208164),(869,3547445),(871,136350716583976),(872,3514641),(873,3547409),(874,139654621479032),(875,1153061708783009975),(876,3547421),(877,131403921899695),(878,126458199531606),(879,3514655),(880,3318049),(881,71637415128354257066598598),(883,3023145),(884,3481897),(886,3547433),(887,4612082381927867654173),(888,14905446625006743552034),(889,15089914065743839068194),(890,2531625),(891,37782510954694208873799697),(893,1927573629621936148),(894,1950091627557322772),(898,129202415255684),(899,756685010740740136),(901,2810185),(903,1153025969956905120),(904,3481929),(905,3514697),(907,117661972242516),(908,2150158270771006118241827568320546),(909,1026900988382969956),(911,633902377769191254640641196191),(912,3121493),(914,139651399213128),(916,1053946228801650850),(917,900800198816596040),(918,1711436585461260333),(922,3514721),(923,954843394345042004),(925,3481957),(926,16712007909),(927,2535551290036761647528482061975581),(931,14130714927699528908848),(933,37783101282028116576272420),(934,9372026932528314458153),(935,7895855044022208176169),(936,16712106225),(938,1134987379439861884),(940,3449209),(941,16711999717),(945,110512261300372),(946,8560329696077853819015),(947,100067638435892),(952,9408924972109419585698),(953,16712007861),(956,623995532539951397781544075397),(957,657604719426961424),(961,8892267480221159096456),(962,1153060604975915181),(975,1121517267924459668),(980,136904701649097),(981,1121499673590669445),(993,8859074590),(997,120960709206197),(998,703187724824897537175839735820),(1009,140204712960173),(1011,1148557009375518910),(1013,1148550411231920335),(1016,1143994578694602878),(1017,1031445275242807497),(1019,1153060607123661005),(1021,9445872508951535780027),(1023,1121499673456427141),(1025,139104932913353),(1027,9445872508950864896200),(1029,959377233696587923),(1032,1153061707843035311),(1034,77078356106875737340190885),(1036,8117526758669507674244),(1038,633902378470284644474674446456),(1043,1080944183911415920),(1050,1049447026616762533),(1058,810728206269186100),(1071,15100706952),(1072,819735405523927094),(1085,136905372639401),(1086,963850593599782998),(1087,16712081621),(1088,1035908187637710950),(1089,139102516601013),(1090,1008886589873487968),(1092,64986478234349958526271542),(1093,1035953266741813289),(1094,9408979016952738758816),(1095,981901280825409620),(1096,38388006895680449608409117),(1097,1031445275377049801),(1098,77379554269379043970416786),(1099,77380587534779238151790760),(1100,77078356106902125954744480),(1102,9002970490149545255045),(1103,1144046262788145329),(1104,579426063979117330642798624904),(1105,125906632220841),(1106,11363649243757330898964),(1168,954873080286290009),(1169,1008923978503233625),(1170,1098977826827509908),(1171,141300466098309),(1172,37783101282031965672382500),(1173,1148546560659128482),(1174,117659959279749),(1175,1148541614803255456),(1176,3416421),(1177,3023205),(1178,1148536116574019782),(1179,3383639),(1180,1481735960357691462),(1181,3416445),(1182,140204713033918),(1183,194072191795292),(1184,37782916796577930048897056),(1185,107598382910851808959569961),(1186,544759509646406076895413289100),(1187,9002970490150350651525),(1188,1148555358832672879),(1189,9003029036947452944562),(1190,9408924975959656243362),(1191,959382182841196677),(1192,1130520617948717189),(1193,3121521),(1194,37783101322573159686963280),(1195,134702322122872),(1196,141303955292256),(1197,120960574963893),(1198,141303955308668),(1199,140204712886453),(1200,29319919509905216216023072),(1201,70126147096801536703266948),(1202,140754200363221),(1203,1148541614937571488),(1204,3449141),(1205,16980582625),(1206,141295700902008),(1207,9445881521099398504638),(1208,140754200109225),(1209,9445552686847001804840),(1210,3416405),(1211,2892117),(1212,73753182891143743537709225),(1213,8560329705973257527465),(1214,8560329705974398525606),(1215,15827743316089871400992),(1216,17181942009),(1217,103064505213886385210654752),(1218,9445881522748867313852),(1219,1607853793696514108),(1220,81919253839900),(1221,1053944579265732770),(1222,990909029768831124),(1223,76473782561661419192287373),(1224,9445818456959310438560),(1225,6198826666080448053288),(1226,136905640345652),(1227,819737051435286580),(1228,136905573867689),(1229,77078356138430072796651682),(1230,9445872508951536042172),(1231,139104663568468),(1232,1143996227424780340),(1233,15643401971191922327581),(1234,139104663568436),(1235,1103491867922202676),(1236,1153054008510218409),(1237,7933005284632488460420),(1238,846776247359185044),(1239,140754602557599),(1240,255046175978743031858834210824),(1241,1139511323186798761),(1242,9298239956233342033961),(1243,139654620708951),(1244,5192923329947815094563755007525026),(1245,1098981675453816980),(1246,1044947826982305928),(1247,1053947328648847525),(1248,3416373),(1249,1116972980930379896),(1250,1153060607593439420),(1251,8634058124478226407589),(1252,1535760462040702996),(1253,1535758262815981588),(1254,26599504284289937011146772),(1255,2924885),(1256,240188176162224716726678061085),(1257,9335137997462372106400),(1258,240188176162224716727684694036),(1259,3514709),(1260,98966851813428),(1261,117658549485654),(1262,1085495064887853192),(1263,127554691555464),(1264,122060489285767),(1265,77379886544987041975279776),(1266,8855391997672062066729),(1267,1044934630963486856),(1268,9445881516147703357600),(1269,77379886544969447977009311),(1270,73752887527039391577047177),(1271,12147990664),(1272,14429741110),(1273,104465887043719),(1274,9298185943824139460677),(1275,1085478022457639048),(1276,139646836129846),(1277,140754468339869),(1278,169882935853116),(1279,3121509),(1280,1711436584387518493),(1281,959379434061930644),(1282,77380661420841874503745735),(1283,106389051217826614903808017),(1284,117659959025750),(1285,87971467427973),(1286,16712007893),(1287,1711436585461653564),(1288,9298113886230101631065),(1289,8560320698775009566884),(1290,7822320307240392400950),(1291,140754200436967),(1292,11363649245956555579433),(1293,1157562007659987028),(1294,9003029041897000100018),(1295,136905372786913),(1296,4612122898381125484573),(1297,3449161),(1298,87970863521925),(1299,2109610786955935926285395525107720),(1300,2109610787560398836092710112460808),(1301,1153061709319880926),(1302,139653412601943),(1303,5111771407403575510474127448834244),(1304,9335106447525834768546),(1305,37782916796577930048897104),(1306,229256563753020),(1307,194072191664188),(1308,37782510945687010961489952),(1309,1121496924677243028),(1310,2793801),(1311,309519165702405862788157579305),(1312,76473561146694288360972484),(1313,13134550210372348321833),(1314,9224471039422762541239),(1315,1711436585461653596),(1316,732891939054749636707565772838),(1317,732894659137843769623208861734),(1318,12544222867670566346781),(1319,309517654397557393561750044704),(1320,13134536684180303421481),(1321,77380144839922724176658589),(1322,29319919509904114892136477),(1323,8855464076159572877366),(1324,633898146676441616215547707565),(1325,37782510954696409776357408),(1326,1148555905367113890),(1327,2695465),(1328,9445786904819991306397),(1329,106389641527148872540086289),(1330,8523364145387318870070),(1331,12544240884268300673097),(1332,140754200363189),(1333,4612100382582213353492),(1334,9187541525778134745284),(1335,140750106255527),(1336,208919893876828),(1337,8855464086055177527368),(1338,8412616116498780954676),(1339,8412616117598292582454),(1340,1098981675453816996),(1341,9445881501852642836639),(1342,70730683680981960566825122),(1343,126456051720246),(1344,87971467501701),(1345,92919471251589),(1346,812122821504678280811744927752),(1347,9003042535651304448173),(1348,1153045214564941981),(1349,812122821762973238486863757380),(1350,4612172457770585071636),(1351,1080989261941514281),(1352,14610298737421724516418),(1353,9003056068993060806820),(1354,37782510954694208404054045),(1355,3023201),(1356,75264413966151874183225470),(1357,812122821652252239999162458182),(1358,2924841),(1359,1117012568181407864),(1360,1139539361270186146),(1361,900799097895395409),(1362,66497856775238581375606917),(1363,9335097462319832473764),(1364,1144046262788087982),(1365,12544222867670566150164),(1366,100617394241588),(1367,9224227824150620070042),(1368,1153061709319880894),(1369,139654083772503),(1370,139654084608112),(1371,6715317457704702353462),(1372,134152566751389),(1373,8560320698775009263749),(1374,732891031327367257607480066056),(1375,1031445275242299525),(1376,9371909852130196578344),(1377,1098996520874180756),(1378,849261022683239689058718654472),(1379,139104933019880),(1380,139654889177175),(1381,37782658488106155097006109),(1382,7674566190327676371077),(1383,139102651064477),(1384,138552827437180),(1385,138550679928919),(1386,1715902247910801428),(1387,138550679953532),(1388,138552827412535),(1389,37782326446705681700921373),(1390,562996686424023069),(1391,32644834507276464907911188),(1392,4612077878329112698909),(1393,9445818464106941358256),(1394,1040435979809603759),(1395,12544348968460132720669),(1396,77379886387346209127006353),(1397,17181909173),(1398,136351723847800),(1399,77380661348759536823173265),(1400,1135011022027219100),(1401,732891938021731965830582009873),(1402,12544348968460132524052),(1403,17613853160286055090968586459025743899),(1404,5030607103040759198264794079887496),(1405,17181909205),(1406,16711950549),(1407,8892375602350102446216),(1408,77077839598069161934553250),(1409,77380107968956423587758224),(1410,257519336712220040576608272392),(1411,16712106209),(1412,16711950517),(1413,4612140928724164378644),(1414,1013428127752904902),(1415,5192920848323715427542542430109868),(1416,130870057112246264401264648),(1417,123709756727494),(1418,631420150497886516220074918036),(1419,117112082825397),(1420,9372062948129113825311),(1421,1950091627758788644),(1422,1053946228331790493),(1423,9445881521098324426911),(1424,37783101282014371540017193),(1425,9003038032051945513128),(1426,110511657222289),(1427,74962403673992326500368504),(1428,77380144857964065217847501),(1429,8781695141208258961583),(1430,136905574113481),(1431,125358687903844),(1432,1098977826827403397),(1433,594282856124500891624589729940),(1434,16712007905),(1435,5192923328738667914020240177209492),(1436,77379886355818262956343453),(1437,9445746396615486808224),(1438,9445872500153832251552),(1439,1535796199658586172),(1440,139649251860520),(1441,3449189),(1442,1535786853541388356),(1443,77380144839925472955728031),(1444,633901773896676373164203933900),(1445,9445818456958974943392),(1446,8892344063958369771656),(1447,138552827412583),(1448,8486358058452854907048),(1449,9445746396066401747101),(1450,9371972920119111884869),(1451,110511657296005),(1452,9371765743541136334889),(1453,959366238378991749),(1454,8412535051706494820393),(1455,1071983720075149383),(1456,77379886378340109383893137),(1457,140200014921894),(1458,77380661420841874503426226),(1459,1715930838636208196),(1460,117661972291668),(1461,103366240837765),(1462,1116972980930379903),(1463,136351656697976),(1464,139654621216888),(1465,139650191532086),(1466,9445881518349948297423),(1467,1035937873579024425),(1468,136351723749462),(1469,9002835366219214913669),(1470,139654620708919),(1471,136353804181624),(1472,136354877923448),(1473,77380661366797577248817318),(1474,136351656640599),(1475,136353804632184),(1476,139654621610104),(1477,9445872513900143747260),(1478,1148557009174143198),(1479,9445872497405053149372),(1480,42540427933790804778730348264128422098),(1481,16644489303),(1482,136351656640615),(1483,136354878374008),(1484,100616589312040),(1485,100617394618420),(1486,117659959361576),(1487,37783101313563760603562032),(1488,628930366333503614540802424990),(1489,136353804124215),(1490,57126357171771942881370153),(1491,1098981675319574661),(1492,633901773306308472771840327840),(1493,564567155771003225575670390932),(1494,1878060425221546020),(1495,812122821762973238486863740936),(1496,1080994217999442085),(1497,1153061709319749822),(1498,1153058410181042345),(1499,89466672607154294797762601),(1500,1053944579265675409),(1501,10738630791),(1502,31435797858558812415623188),(1503,1116994974048518160),(1504,1117010913141375006),(1505,1117018059497611305),(1506,105011816611870),(1507,1878051628054650900),(1508,141299928957063),(1509,77078171589914098054824056),(1510,5192928284428571947153069450952824),(1511,140204712845471),(1512,1026918033095172228),(1513,1026932878649893029),(1514,7674777890300112208007),(1515,77380587633871627382005948),(1516,1148536116574019785),(1517,1049450876786745509),(1518,1144034165945630846),(1519,140204712902846),(1520,1531345375247114260),(1521,604185166959516967586600624276),(1522,8597142120531425140901),(1523,15385147569556574478372),(1524,604183655728324849371358314633),(1525,132504641413286),(1526,1148557009576886460),(1527,16644882519),(1528,1040453574143418569),(1529,1148557009375576286),(1530,1148557009375445182),(1531,9408924967160140701858),(1532,139100503318676),(1533,77380661380308928101482672),(1534,139100503318692),(1535,1026940575633997924),(1536,141295700902000),(1537,9445881516150925017278),(1538,134702322122836),(1539,8781695141208057897161),(1540,9408924972110828986569),(1541,8228216230858358964254),(1542,812120101421584151194838286344),(1543,108312969494662),(1544,9408979022453182972082),(1545,623995532539951397781544075412),(1546,77380661434358721370620077),(1547,1153045214430625949),(1548,579421832775745762476176982148),(1549,77077913330978620133597341),(1550,8892375605650314944687),(1551,981902380337037398),(1552,2109610787560398836092709978243080),(1553,77077913371529712034717864),(1554,9335169515514481582200),(1555,15827743314990091337760),(1556,9408924973759827640482),(1557,1044935730206638215),(1558,111225344855152483302244369),(1559,139653412798585),(1560,9150670547930928717944),(1561,9261364528668149719208),(1562,73752887671172173986431108),(1563,139650191573113),(1564,9372080983420290474079),(1565,314474552489432276833996636191),(1566,9445876983410883461246),(1567,4949487368146208599243965603578004),(1568,9408961006405741690977),(1569,139652406214782),(1570,111225787599528250737033264),(1571,9408965499558397796542),(1572,1085496165540438178),(1573,134153036538019),(1574,1130537659036631188),(1575,633902377769231813426707603618),(1576,9297978721614351212598),(1577,125731864331660682236395552),(1578,15385147560759407583300),(1579,1080983771162443888),(1580,13614134027244725207072),(1581,2292179711696774801765023678332960),(1582,968391031363379333),(1583,70126110207819738898301060),(1584,70126220951332925597876358),(1585,594281344819589377503037358216),(1586,70126110207823587592184006),(1587,1080995317645164735),(1588,936859236700815495),(1589,1144052860663341242),(1590,564564738657337360201624387716),(1591,9445881521099398168751),(1592,9445881522748665798861),(1593,37783101282034714451451940),(1594,15053002578593220976646),(1595,887308094182588581),(1596,855784546461147305),(1597,140202431144134),(1598,9408961004756541432034),(1599,1076488417469587590),(1600,14966915271),(1601,119859250970779),(1603,16712081609),(1604,2072825),(1605,136900472963112),(1606,140204444647649),(1607,9445746397715132653728),(1608,314474553079800153585719410768),(1609,9445872513900143747292),(1610,110513066606725),(1612,309521583406480150504376074272),(1613,117659018911784),(1614,1148554806929318056),(1615,92367097348136),(1616,140203907219615),(1617,5192923328738372621993826374189200),(1618,73752887527039391577047172),(1619,17181909221),(1620,959370086871089300),(1621,8855193826645483528232),(1622,1153058410181042407),(1623,9003074085041173471396),(1624,9408924973760431661218),(1625,77380661420845722727334094),(1626,1121526065091354820),(1627,5192928283521324094551494705610886),(1628,117659019305000),(1629,92369647886376),(1630,126455112523816),(1631,1080995317645303982),(1632,12618036868861905264713),(1633,126455515512999),(1634,140204444524769),(1635,1589839395522650204),(1636,1148555360644874430),(1637,140204712829085),(1638,1121527164602982497),(1639,1153058410180960485),(1640,1098999269787607236),(1642,1035925232349929606),(1644,102762421346446116274118676),(1645,13134590746619634556964),(1646,9445818456959444656288),(1647,77379886378339009738006676),(1648,1121520017173348512),(1649,1098999269653364869),(1650,1121517267790217349),(1651,136904298971356),(1652,1044931881915957383),(1653,9187528000683587739782),(1654,9002898420463094104198),(1655,125908377215123),(1656,1040457421293019305),(1657,123615801299355078483943430),(1658,9445881516150320775343),(1659,17114833145),(1660,9408884439714182586569),(1661,1031427680908943508),(1662,9445881521099398504670),(1663,4462669916623847844076646281920645),(1664,77380144857966262831538351),(1665,77682819061736641729568916),(1666,11363577188362517651485),(1667,1067452079008948356),(1668,9482747982151360766126),(1669,1031441426750709908),(1670,8634089656273023344775),(1671,8633922999994583105695),(1672,9445746397715132317841),(1673,2924853),(1674,8560329692229227577479),(1675,1148557009912316094),(1676,1098995421161300116),(1677,139103322226908),(1678,1121499673456427156),(1679,1031445275242733716),(1680,1031445275242733749),(1681,140752589652176),(1682,1098999269652856979),(1683,17114800341),(1684,9003056070092773687460),(1685,16712081639),(1686,140752589668560),(1687,1153061706366836926),(1688,5192923331761572821935160869372066),(1690,936859236700815493),(1691,136904298799273),(1692,136904298799161),(1693,106389051217824415410806801),(1694,1153059505598488736),(1696,9482725436111784919173),(1697,574474002033391393989526339718),(1698,2292169806060655839924442538180616),(1699,100617260753065),(1700,106390158035981836895911967),(1701,13134550210373489336356),(1704,127005875388591),(1705,9408924972111030313161),(1706,1139534415213011125),(1707,1098994319703179412),(1709,9335097462319832539309),(1710,140750240579743),(1711,4706091024657542299553403883536518),(1712,1031442526463664276),(1714,104466155495590),(1715,8781695141208259223753),(1716,1148554810553671849),(1717,1067469673342738564),(1718,12544348973408136634388),(1719,1013427027637084329),(1721,140750240481425),(1722,77078356138432824461467810),(1723,9445746398265760932000),(1724,1080994217999302833),(1726,77380661420850670596448434),(1727,140754200436905),(1728,16712081577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3216005800301ad 0x33d2512c0c91449 0x325e15987291256 0x76c39481a909cd) (w 0x52417b8399125a 0x18b407d8ce31826 0x93402f8003000e 0x61413882b5056e)) (q (w 0x2d6c30b894f019a 0x253e31e890289cf 0x24125adc63d11e1 0x76a669c8790c7e) (w 0x126c2174cd78452 0x33d61c583970622 0x34ce25684a911bd 0x34cc3e984a70fc1))) (q (q (w 0x30de3178c369a67 0x21da69fc471149d 0x11c452d4d4d8c6a 0x2fa467a4d4f827a) (w 0x2fa60b480cd0c5a 0x3566319863510cd 0x18cc4754b87970e 0x13226b8c8cf1ac7)) (q (w 0x1a2c34684090ba2 0x69c0ed45d18c32 0x35ee31988ce834f 0x22146c1c4cb0181) (w 0x36160668bbb0ec6 0x14d42c989870a0d 0x23bc64b8c4f11d2 0x37422988cf0c72)))) (q (q (q (w 0x25c44768c1311d6 0xa7c15b82fb0632 0x2384060846502e2 0x206420e8275085a) (w 0x2c128840b0996 0x200447380cd0c5a 0x2e2738d8502a2 0x233c072864110d1)) (q (w 0x139c005888501ce 0x14d617d8afa8017 0x140431d859312d9 0x4e426f872f1262) (w 0x24ac31d8c3c8a03 0x24541ef85010602 0x236c4fb85310952 0x22844c587970fba))) (q (q (w 0x56c0a480e7008a 0x1d8c48688f710ea 0xc4423280671332 0x10b44ad833b0632) (w 0x93c0b8817f1a32 0x26ec138861704a2 0x18b467d82751896 0x261c66d4501819a)) (q (w 0x15a448a89010b26 0x17445be48a18af2 0x2f943078613080e 0x1ef40fb84711142) (w 0x243447b88751236 0xbb417d853515da 0x18b40ec80fb0292 0xadc159829f019a))))) (q (q (q (q (w 0x5c40b482b50552 0x139c005850104da 0x33a45f44535830e 0xad415b84e703c2) (w 0x75407d45d1830e 0x19c06041d585ee 0x7540c381e10ba2 0xd7c63145d1819a)) (q (w 0x6a460985b30726 0x102c06080dd0452 0x193c48689c303ee 0x3ec0ad82fb008a) (w 0x14d40ea85d103a2 0x3343168169030e 0xad415482b70566 0x746273800b0a02))) (q (q (w 0x1544c581a703ed 0x9446098cf50732 0x9dc0d3c16d0c2e 0xadc15482b503a2) (w 0x33431685010566 0x69a005c00b09ce 0xacc15b82a9056a 0x334316827104ee)) (q (w 0xc5467a41a789ce 0x7560738b8683a3 0x185c128842d0622 0x33431682751376) (w 0x5a4005864309ce 0x11c464c4277834e 0x14063d888dd1152 0x2c32180e503a9)))) (q (q (q (w 0x37406d8d5883ab 0xadc15a81d503a2 0x2c0d3816904ee 0x2e066862d09ce) (w 0x69e3bb81410f39 0x69c09e813f0ee9 0x14bc2c58b00834f 0x22cc5dc878683a3)) (q (w 0x22a20eac3d907be 0x22d213bc445089e 0x13ca273c3df07b6 0xb7c58f45359aee) (w 0x17460d68b628b67 0x2c4a33fc7470cfd 0x14c636474786a2 0xfa400440538006))) (q (q (w 0x184c217477787e6 0x1b143ab479d8c0e 0x21e0b180869143 0x2224fbc16315ed) (w 0x58c036408982c6 0x60b1800080db 0x1bc2360c1630d81 0x58c37946f182c6)) (q (w 0x7960b181e48de7 0x33ca38cc1630e31 0x114c264416382c6 0x2e406189c295ef) (w 0x2c7e19683809603 0x14a25f2c55b1acd 0x2fa627c81ad0aba 0x30f646881791059)))))) (q (q (q (q (q (w 0x313e45c83db0f31 0x2bb2631c3d90bc9 0x3c4424c6d9506 0x325e47380130012) (w 0xd9a64cc001070d 0xe945c74ce98682 0x19dc3298496971f 0x35d449e4cf38ce6)) (q (w 0x359e1d0837e99eb 0x35d60f0802103b9 0x29f2617c62f185d 0x1dc04c4a7d82d6) (w 0x34126bbc05b1772 0x8440414d859382 0x361e18d8c988423 0xce4011802d01f5))) (q (q (w 0xcb406584289b13 0x10a400f837e9b17 0x5e46394d8d865a 0x36460cd8b5e9b1f) (w 0x1c126c9c2f315d5 0x3ec06180b9008e 0x1ee40cd804b0a5e 0x1bb44d18a4b039e)) (q (w 0x239c3a1873b0066 0xc740bc8d8f1286 0x242445988370b26 0x15942b3890f118a) (w 0x187c5ff85310abe 0x192c3ad864f1912 0x162c1178d9310aa 0x16341cc8395071e)))) (q (q (q (w 0x21c205cc2f305e2 0x2e448686350d7e 0x307c2ad8c068173 0x162c22684411166) (w 0x16341cc8395071e 0x162c1fa85fa85e3 0x92448446bf8b12 0x155c2944d938f26)) (q (w 0x365e0bc81ce9b2b 0x9d46768617162d 0x366631680cd1776 0x24326cdc6331219) (w 0x18f446b4d9d8c62 0x368605280fa9b3f 0x368e06d80e50e09 0x2e447e80e91b3d))) (q (q (w 0x11d42c98ade9b3f 0x369630d867295bf 0x23f46cf863f10e1 0x18dc48940b98172) (w 0x18fc43882d91b3f 0x16242c78da49b4f 0x36a657d88c49b4b 0x1c126d5c46b082d)) (q (w 0x367a6d6cda101ce 0x101c21b4daf8d42 0x165c38c4db18532 0x36d6350868a9b67) (w 0x163c2c580b91b3a 0x3ec0658dac9b3b 0x36766ce8d9e9b6f 0x217a661ccc30505))))) (q (q (q (q (w 0x36e60308d9f8196 0x3ea588c04f1621 0xd141b34dbb8196 0x13d40ac849c9b7b) (w 0x35bc0054dbf89de 0x1ae40b084f69adf 0x11941e681d511ce 0x24ec3a986610bce)) (q (w 0x203c11786e50dda 0x159c125853103ea 0x24242c981f103d6 0x23f42ac8bff0abe) (w 0xe541c783991b3a 0x73c37a82629b83 0x92a6e1c1790deb 0x364a6e2c5690ac2))) (q (q (w 0x7d440781d507b6 0x148c64b41d59166 0x186c3384d93966a 0x21526e3c5890b1e) (w 0x243c14f86211642 0xcc4b583030c96 0x8c19d4dc98d72 0x31c21480fb1b97)) (q (w 0x11ac23888c50f72 0x2ffc2c98a3308ca 0x37361ca838f0732 0x37346e7cc89121d) (w 0x372464b81d5094e 0x92c5ff883702b6 0x159c48985651212 0x36d46c9855f0ab2)))) (q (q (q (w 0x163c0f58633121a 0xe541c781f10b16 0x23f405c858d0732 0x38c3ec4dd19b3a) (w 0x325c0ea8dcd095a 0x32240ad890f1b92 0x24241258bff106e 0x15642b389130aca)) (q (w 0x7ac6da8d930abe 0x16340f8858b0b1e 0xe541cc8c1f0172 0x7566ce88fd071e) (w 0x18d43ecc0e910e1 0xe541cc8c1f1b27 0x37440ea890d071e 0x144463b850e83ab))) (q (q (w 0x375601980709ba7 0xc4c22080cb1189 0x159407d8da1121a 0xd6c46b880f06ea) (w 0x1aec35f4375872a 0x368403380650496 0x7ac1ba8db90626 0x367447e81f1101e)) (q (w 0xdd60af839506b6 0x243435fc5651419 0x23f41ba88e7088a 0xe541ad88d71b3a) (w 0x24343d488e686eb 0xdd44628441087a 0xd6c46b8d9d11fa 0xdd646b8dd1072a))))))) (q (q (q (q (q (q (w 0x6dc12585f90a51 0x239c02f805b09ea 0x3a406e844f0626 0x2bec07d890d1902) (w 0x162c0f582f905ee 0x22cc2c681f1101e 0x367447e837506a2 0x17dc29442f983aa)) (q (w 0x16c07481b70496 0x7ac07d830300be 0x2e42c681f10b16 0x24322fbcd9d11fa) (w 0xbf44738afb089e 0x37418942fd82be 0xbf440782f90bee 0xdd41a888b303aa))) (q (q (w 0xc4a17ccd9d11fa 0xbe46db801f017a 0xd44459880f05fa 0x7546ce88fd06ea) (w 0x24246e488f285f3 0x287c3ad815f106e 0x24344738b3519d6 0xbe4462844d0892)) (q (w 0xdd41a888b303aa 0x367447e80b9072a 0x235c21f8dd08173 0x2e41aa88b306b2) (w 0x235a17ccd9d11fa 0x23f405c83591ba2 0x2bf447342fd9b3a 0xdd62238443121a)))) (q (q (q (w 0x22cc17c88c505fa 0x2e41ac835511ae 0x14ba05ccd9d11fa 0x23f42c6858b008a) (w 0x368a17cc0b91b3a 0x6dc032815b1b76 0x14bc29381d31b8a 0x7ac1ba88b305f2)) (q (w 0x23f42c681f10b16 0x6da17ec0b91b3a 0x74c0748375808a 0xbf446b852f0a4e) (w 0x23f42c681f10b16 0xbf60ea80b91b3a 0x37140af8a250e09 0x22cc47380dd05f2))) (q (q (w 0x1104226844b11ae 0x75429381f103d6 0x2e42c582fd118a 0xbe62c68d9d11fa) (w 0x192c22486b911cd 0x24342b286211166 0x23140ea852705f2 0x23f405c858b05fa)) (q (w 0x239a17cc58d1b3a 0x11246e08a4b0066 0x22cc48788f31212 0x1594644875b0abe) (w 0x74c41b819b045e 0x23140ea85270a5e 0x23f405c858b05fa 0xbe442a858d1b3a))))) (q (q (q (q (w 0x14c07481b685f3 0x22cc4738dc507ee 0x113422582f111ae 0x74c17c890d0882) (w 0x23140ea852f0a4e 0x367447e80b905fa 0xe3c0f8858b03d6 0x101c18540538b1a)) (q (w 0x74e023835e8173 0xa0a0eacdc7121d 0xc7452141f18c16 0x119423581d485e3) (w 0xbe62248da883ab 0x215217ec47118b5 0x1bcc3a245f795d6 0x1bce2dd87188bf3))) (q (q (w 0x1d16235843d09b9 0x239c291863711f9 0x244c2c6858b0d72 0xe022c6c64f0d42) (w 0x3154397480f80ce 0xc745a28a669487 0x14c457d88c503aa 0xbe42af89090b26)) (q (w 0x292e2c685651166 0x1ee2640cc89121e 0x28cc6e6847102a2 0x164c27d8443094e) (w 0x36b2675c8b307b2 0x374512870500a2 0x1f2c462470582b6 0x8d45cf846508d6)))) (q (q (q (w 0x80a382c7050f26 0x5440638db71b96 0x231415284070f72 0x1c1442a8d8f1642) (w 0x14c41c78ceb11ae 0x243c2c984fb0b1a 0x1e4e45983d91912 0x244a6cec33b084d)) (q (w 0x242464086a10f26 0x159c2b2855f106e 0xf6464847938b1a 0x36bc47e4c818b26) (w 0x1e4e3c9864b1b47 0x20dc4598d8f1211 0x16342b385650abe 0xc7452184d89b5b))) (q (q (w 0x244c6d38db49487 0x36b447e858b0b1e 0x188442a861f118a 0x18dc644890f0f26) (w 0x21544628dad11fa 0x243c3c986210c3e 0x2c1c47347939912 0xa7c1314dad8f26)) (q (w 0x268c3dc81590612 0x141c3a1873b0d96 0x24240bc831d0b26 0x15942af88371166) (w 0x163429880530ace 0x2bec4628c89121e 0x21543c988e70d72 0xc023dccdad0c42)))))) (q (q (q (q (q (w 0x14c0fa81eb161e 0x18843dc88fd1b4e 0x1e4c47386b91b5a 0x329c47941eb9912) (w 0x156447e8daf03d6 0x7ae2c681eb11e6 0xb6443882850bed 0x244c6da86a103eb)) (q (w 0x159c41b858b0b1e 0x292c47945f78b1a 0x159c6ea88e70ab2 0x1e4e6e781eb0b1a) (w 0x1c1442a82850fb1 0x20dc2988ceb11ae 0x159c6ea88e707b2 0x7ac2fb85651166))) (q (q (w 0x1e4c356890f0b26 0x157c484855911e6 0x21fc24b45f78b1a 0x186c6d28671057a) (w 0xe641c7858f121e 0x15dc6ea86b70b12 0x19921ccc1eb0b1a 0x21540ea82f113fe)) (q (w 0x192c57d8621118a 0x23cc41b859b0a62 0x56c184829f0ad6 0x16242c585ff07fa) (w 0x14c2ba838f072a 0x15dc6ea88e70d6e 0x24241cc81eb0b1a 0x23140ea8a4285e3)))) (q (q (q (w 0x32cc17c8afb0942 0x17742fb83950b1e 0x22cc1ec857111e6 0x2604487858d0af6) (w 0x7546d442f985e2 0x243c17c89131902 0x17dc47e85311302 0x22cc2b888f305e2)) (q (w 0xc1a0eac58d0af6 0x23f4029815f1b4e 0x14e0ea88e70bee 0x163c48981f51b69) (w 0x17dc47e86370b16 0x14e0f58053106e 0x14e02985f71b45 0x126a0eac4a709b1))) (q (q (w 0x109c10181eb818e 0xbc60b881ce83eb 0xbe6330872114cd 0x105a1c7c465173d) (w 0x1b021cac31d08d2 0x198a1ccc1e5033e 0x11a638c83fd8542 0x10a22c4c04706b5)) (q (w 0x14c6cd458b8046 0x14c6c9890c8b1b 0x1b12029c58d11ae 0x188c288458d863a) (w 0x166e05b86c08b1f 0xede1dd83b70bc9 0x241a1ddc2df17bd 0xae407f45f78bc2))))) (q (q (q (q (w 0xfd41be46639836 0xad45d546c58ac2 0x1ecc382c151018a 0x16742b686028f27) (w 0xc7c1a08c988f73 0xadc35983088fb3 0x68e0d181e4906f 0x14b242ac1b50a55)) (q (w 0xee42f0452d8ac2 0x57c41b43b5876a 0x155c2e0812c8773 0x21fe150826290e3) (w 0x21e448c815114a5 0x22ce029881f0f82 0xc6e18d83470fb1 0x21ac3ecc2d917bd))) (q (q (w 0x5b40b58282918b 0x13e42e08d9491af 0x23ce16c868c91cf 0x23f61a3804d06d5) (w 0x143a484c0e50ea9 0x155c287490d8c1a 0x57c58a8302921f 0x16ac0c8491380a6)) (q (w 0x243e27c890e9497 0x7da495c0531255 0x14c4f141f780a6 0xb4602982d093c7) (w 0x298240ac0531029 0x14c1574a6180a6 0x28be0298a2e855f 0x2c72394c0530e51)))) (q (q (q (w 0x14c44c4b0f80a6 0x2c760298b389133 0x71259cc053168d 0x14c4df41c580a6) (w 0xb8602982e0937f 0x2a824f5c05313d5 0x14c5184aa180a6 0x1c7e029871e9463)) (q (w 0x22574c05315d1 0x14c5d4400980a6 0x2d860298b60968f 0x26e2577c05315dd) (w 0x14c5dc49b980a6 0x3e029800e9753 0x2532009c0530025 0x14c61f494d80a6))) (q (q (w 0x2ee60298c289757 0x17b258ac0531629 0x14c62445ed80a6 0xa1e02982869837) (w 0x32c24cdc0531335 0x14c4e94c2980a6 0x2236029888c93a7 0x3062529c05314a5)) (q (w 0x14c66f4c1980a6 0x52e029814a987f 0x34c2257c053095d 0x14c4c54c4980a6) (w 0x32060298d0c9317 0x343a3bbc0530eed 0x14c4e34c9980a6 0x329e0298d76938f)))))))) (q (q (q (q (q (q (q (w 0x33d253ec05314f9 0x1ca4138405380a6 0x337e11781c69963 0x1eca675c2a71985) (w 0x71267ac15102be 0x2442241c58d76 0x2ae63158ab89a1b 0x2132687cb6310c1)) (q (w 0x312c5a347938f26 0x21825a3c2b70c4e 0x1d52698c0090026 0x3c4404d778026) (w 0x32c26c9c0090026 0x9342e84d95830a 0x368e159892a9b37 0xc1c18482b91255))) (q (q (w 0x19c2bc8afe9b4b 0x34360078d0c9b4f 0x8f44954da98026 0x33d26d6c3030612) (w 0x5ac6874daf816a 0x440b68007001a 0x2054127898a9a1f 0xadc625827104ea)) (q (w 0x266c4d448158c4e 0x2400987069337 0x36e64c583069b6f 0xaec1568dc19256) (w 0x266a6e2c69b1b5a 0x189c15b8c4b0d36 0x371e0af8dc49337 0xc2418182cf1315)))) (q (q (q (w 0x372e03a80309b93 0x35da694c55d1a51 0x2d326bbc009001e 0x1f42d74b4d80ce) (w 0x1f6092867900f6 0x34a2283c5930a0d 0x26b26e6c62b030e 0xb9617282e1055e)) (q (w 0x36b415582b91b81 0x276215cc6a70557 0x343c44649ad89a6 0xb6446b82b89b83) (w 0x18440c3807c9b9f 0x189c161827504e2 0x37461e3868880fb 0x2ecc55883c90991))) (q (q (w 0x4c00780149baf 0x5c427f4dd98012 0x37761e6836e9bb7 0xc1a484c90910ed) (w 0x377e35382d9047a 0x37860a9815d0ee9 0x34c26dbc00f1b6d 0xb3c0fb4d31801e)) (q (w 0x16ee2dd85e49bc7 0x263a6f2c61512f5 0x1f40bf80810c22 0x189c138812504ea) (w 0x6b4141407d819e 0x263e14e81f68103 0x228c2b9898b03c5 0x8f41684de7830e))))) (q (q (q (q (w 0x27aa6aecd5d0612 0x357415d82ad1316 0xb546f149eb8d66 0xc7e18f8d869bc7) (w 0x361e0d7855d03bd 0x37a66788aa917d1 0x2c3a6f5c6bb14a5 0x37b66e48b1d046e)) (q (w 0xa9459f4def82a2 0x37c65738475167f 0x5a43f48a3b102d 0x350e6a1852a9be7) (w 0x2a5c2f24df58ace 0x37de2b38850952f 0x37e61f5832906fd 0x19ee12686210cf5))) (q (q (w 0x1c865338721148d 0x37ee0ac86b91bd9 0x2d8c57681a51b29 0x365612680b1123a) (w 0x9d46fecd470e51 0x2c41268d950c42 0x37fe31e88509b2b 0x182c04b4e018ba2)) (q (w 0x380642e8e011c07 0x37cc31c8d9510b2 0x25226cac6330162 0x18f44404e058942) (w 0xad40678aec9c0f 0x31433d4e098c66 0x2a414e467b9c12 0x6940d581f71386)))) (q (q (q (w 0x5fc0c28de30506 0x29c44dd82710c0a 0x11d457a89d70eda 0x205c1268bf91236) (w 0x39406489c28357 0x18cc3de81ab014a 0x1ca46f18c788357 0x18841268d1d124a)) (q (w 0x31e61268dfc95eb 0x1eac3b985671c0d 0x2bd405280e518f2 0xbbc3254af58356) (w 0x188457a88d71896 0x6ae6ca867b0356 0x6ac42c86391c01 0x325457641ab8c66))) (q (q (w 0x18cc47588b702be 0x15ec58488aa85df 0x10f417786210c9a 0x34dc42342ef887e) (w 0x10fc1778859109a 0x6ae31981ab087a 0x2a9a177c5670c91 0x254c507467b8306)) (q (w 0x36406f89c292a7 0x2bd62e28528954f 0x36561f483f3153d 0xbfa6fec1ab1725) (w 0x25643254e0182aa 0x382e5848dfc9c13 0x21e2706ca4710e5 0x1db470686391ad2)))))) (q (q (q (q (q (w 0x21a42358a6713ae 0x18840d5887710c6 0x31f26b4ce0b1bfa 0x35a263ec5670b9a) (w 0x1543aa4d698c82 0x1adc2d84e0b80be 0x144410783a70c92 0x188467d81f90a2a)) (q (w 0x29fa706c1870ae2 0x32443080551b0e 0x21ac0c384cb1c1a 0x6ac6fe8d690c82) (w 0x29fe6fe86211332 0x29fa563c567158d 0x299a53fcdfd1912 0x19044354d6992ee))) (q (q (w 0x10fc32088629b0f 0x238a706c6211332 0x383453f4e0f8c6e 0x21b253fcdfd0356) (w 0xb46b54dfd8c6e 0x24126b5c5150a22 0x16546d94e0d8d42 0x38462b38b349b67)) (q (w 0x6ae53f81ab0ecd 0x7fc6fa80030331 0x7fe30381df03c2 0x29fe23d848b0025) (w 0x164c5a2cb45082d 0x385616f8cc89c27 0x278a70bc1531bd9 0x369c5a6815f07ea)))) (q (q (q (w 0x12d425e8a9e93c7 0x386622984969b4f 0x343270dc5771669 0x36a2686c47b14fe) (w 0x209a70ec4790912 0xef41af4e1f81b2 0x37d2710c381070a 0x3643f84df5835a)) (q (w 0x2d0c6ed4e2381be 0x159c2bd88ae9bb7 0x389e0588a6a9c4b 0xc4a714c70d1535) (w 0x8740dd4e2b808e 0x38b60f181df043b 0x38be47586a700f1 0x18e44774e318c66))) (q (q (w 0x38d635c8e338d42 0x15c439e4e319c62 0x384e18e8e128e7b 0x29543de815118d9) (w 0x2e1c07087dd0952 0x38c431981ab0866 0x50c37086f098db 0x262c1798d648287)) (q (w 0xbcc6ba89f885e7 0x1a8440f8879035a 0x18f43208e0d0ace 0x38ba179cc6d0c72) (w 0x1b8631982f3087a 0x1bc6179843d1c6a 0x260a636cdef0f79 0x1ef43cb8a4d07b6))))) (q (q (q (q (w 0x260e09c815102b6 0x278e45b89e311d5 0x35d62e884bd0bad 0x297412988f30d16) (w 0x37be16c8ddf058a 0x37243de829f0ddd 0x385e48d88171c2e 0x26bc260823d0e3d)) (q (w 0xbac52e868c8e3f 0x385c5c342eb847a 0x6ac378843302be 0x37b43de4e2f8c66) (w 0x1f742548a551306 0x246c235881701c2 0x10644bb84d89bdb 0x23ac6f68b8692ef))) (q (q (w 0x6ac37884331c5e 0x1c7c0794ded8c66 0xae46d68af1190a 0x1d8c70b8da100f2) (w 0x10cc20988eb02be 0x22dc033881704b2 0x12a452a8c6c8e3f 0x2e1c40b80e10fba)) (q (w 0x6ac2198ded0e3e 0x13da38fc6330de2 0xfb43014c6d87e2 0x2a7c32b85b29bdb) (w 0x13cc27a83a11a5e 0x53616f84c1029a 0x35d2260c4b5153d 0x297434582eb04a6)))) (q (q (q (w 0x32146f780f285d7 0x53415c8dad15e2 0x57c3b18da100f2 0x23ac45b806713c6) (w 0x205c38f843d087e 0x96431984330826 0x19220a6c6f10356 0x1c7e2b882b98c3a)) (q (w 0x21b23b1c5670c9d 0x35d631e89e38c82 0x6b46fa803b03fd 0x1c7c2b382ef0c0e) (w 0x37be30e82ee83ff 0xc742c984751689 0x37ec45788ff0f6e 0x238c40489711c36))) (q (q (w 0x278c5a2c63d0ec6 0x5445878dac9beb 0x2b7e05a8ade9b5b 0x31f44748dad0f66) (w 0x21a431d88ef0d3a 0xc745a28e111002 0x2d166fa82ef0c0e 0x18f45a28e250c9d)) (q (w 0x2d160a686f10356 0x23fa6fac46b1c25 0x35fe21981ff1afe 0x37ee436869d10f1) (w 0x384e0a88b0f0611 0x35fc31c86411bf5 0x37ee6fa825906c2 0x35fc6fd864110e5))))))) (q (q (q (q (q (q (w 0x53437881ab04b2 0x18f45a28df506c2 0x11ac59f8a4c9aff 0x1eb43fa8dac967f) (w 0x1a7463e8a73167e 0xbbc30386391176 0x18f427d8971115e 0x1b5c0d28cbe967f)) (q (w 0x182c3028b6311e6 0x36d465f8cc898fb 0x32fe11e82371256 0x6ac5a28d7f167d) (w 0x2d6a59fc14d0de2 0x10cc38f897103fe 0x2cd44704b4584b2 0x6ac5a28d8696b7))) (q (q (w 0x1c7c378814d167e 0x253a59fc14d0de2 0x25c412c843303fe 0xaae0a882aa968b) (w 0x6ac59f8b4515a5 0x389259fc14d0de2 0x534378864f0c7a 0x25b20a6cb3f087e)) (q (w 0x122454f46f18c72 0x2c643ee4b3f88f2 0x205c0af89eb1b8a 0x27ae319814d11d6) (w 0x247440b81491b89 0x27ac25484a70fba 0x22da4f5c633029a 0x1e258cc8eb167a)))) (q (q (q (w 0x205c0a6815f1b8a 0x37925a2c63311d6 0x10d42b485d1067e 0x24dc45b8bef170e) (w 0x2934236871d1306 0x1e41558dc50f7a 0x205c0a681ab0866 0x2d144f586330dc2)) (q (w 0xab41688db8829b 0xab60a48d5d0576 0x16a4193890d0ce1 0x1f6448e42d18c46) (w 0x1b864b888ae8ba3 0x106238ec21f1371 0x1362486c1791396 0x13c07e49379ad2))) (q (q (w 0x260e1ed812a81fb 0x1a344dcc7e31255 0x27ae15e82da9397 0x2a122f8c5f11299) (w 0x273c4a14a85809e 0x1a2c1e48bb2939f 0x15bc3274b458ca2 0x1954127850a9abb)) (q (w 0x142e625878503ee 0x142a186c30d063d 0xadc0b088370472 0x1c9c36588a482c3) (w 0xa0c5378cc2863f 0xc0c102892a8a17 0xaf40a889fb130a 0x20de2d2892a840b))))) (q (q (q (q (w 0x26120c8c2070321 0x2a7a537c7e7106e 0x261416d83ab08a6 0x24f45a285cd1542) (w 0x205c3f1892b1766 0xaec5c747e38c46 0x14440178c770672 0x188c2ce85570a1e)) (q (w 0x114c6514c7789f2 0x1f9c5508dd70602 0xb64408814902b6 0x18e448e8dc10fb2) (w 0x205c219864110ea 0x3224319814d1202 0x22344db4ca389a6 0x21d4319815f102e))) (q (q (w 0x328c31988eb0c82 0x197c31986f11912 0x143c52585149947 0x20dc2fe4a4b8c46) (w 0x20de61485c10fce 0x12a44ba83df18a5 0x2934236879718a7 0x1ef409c815b0fba)) (q (w 0x20ec1558dc5055a 0x205c41b89151786 0xab664487e30a62 0x37146b4c15f11d5) (w 0x24545e1883b055a 0x25b448e87e3106e 0x328c298865f0c72 0xab66448901102e)))) (q (q (q (w 0x35fe47b85451229 0x20ec2d7806713cd 0x261448a8bc30756 0x24744af85ed0fc6) (w 0xadc40b85310c72 0x63c28a45af916e 0x1bc42d747e3865e 0x26944808ca30cbe)) (q (w 0x16be64482ad10b2 0x13e467d81871ad5 0x154c2a2883b11ee 0x26da6c3c3610a62) (w 0x361c48a86b1106e 0x269442c82b70b5e 0x104c40b8901055a 0xab665185311912))) (q (q (w 0xc9c4e383e30c05 0x144428786531836 0x180e14580708b5f 0x152c4028623081d) (w 0x14c40b4816f0fca 0x20160e18828881f 0x20de4ef898b03c1 0x2e2c3fd860d0b5d)) (q (w 0xab22d7c59d0c46 0x173449e42ad8c66 0x271e2e68528934b 0x19ec4c58a7d03b9) (w 0x77627c88a3030e 0x1b608a806f00d9 0x2692037c63d0559 0x45655082bb1256)))))) (q (q (q (q (q (w 0x378a156c56d0b5d 0xfd43dc45af9366 0x6f420788128cf7 0x3c395440f8aa2) (w 0x2a823dcc0130012 0x306a2fec5fd0b8a 0x29f44e347fb8ff6 0xc9c52049a583ee)) (q (w 0x17042e18bdc9367 0x157c2b088b6938f 0x194c240867893bf 0x29f62ab8cae9483) (w 0x27e2558c5d71561 0xe8c5a44bdd96ae 0x2ac65a28ab09947 0x2eba651cca30ce1))) (q (q (w 0x17345954a5f94be 0x16e62dc86f2995f 0x98a260c4c109e5 0x30c552417382e6) (w 0x2bc22f84108de7 0x8461d78210815f 0xe721d7c61b099d 0x1874667439d849a)) (q (w 0x133e35385b288bf 0x1f8a2d9c1591b9d 0x1abc33d47e38c56 0x2a960ac8dea8cf7) (w 0x37024f4c6a513d1 0x1c6534ccf84fa 0xc3e187831a994f 0x81218dc6a71225)))) (q (q (q (w 0x16146d942058d36 0x32fe1238cbe9227 0x16e20eec55d03b9 0x19ec2d145b98b0e) (w 0x198e16f86628b47 0x58203ec2c300f9 0x1aac57d41618c46 0x19ee0ad8ca68587)) (q (w 0x198a355c2a51b09 0x1acc0b046638d4a 0x106e18e841a82c3 0x23ea653c9991175) (w 0xc226c2c8bb0ade 0x16226bcc6731af2 0x33c65f48cf1078e 0x2e3c2fd85c51461))) (q (q (w 0x143c0c7833907e2 0x189c2ab84f914fa 0x7322e2c59d0d5e 0x2f5c4c2436386c6) (w 0x16fe2fc85be8bf7 0xcf607d833d06fd 0x13022fccc8900f1 0x12f464744c18a6a)) (q (w 0x22dc58c84c1167e 0x57c260c8eb0d32 0x10fc21e88eb0bf2 0x73a34ccc8900de) (w 0xe74576498594be 0x2c6605a87a694bf 0x2d44234bd79082 0x57c5a34d878f5a))))) (q (q (q (q (w 0x70c6558804968f 0x103e20787e4900b 0x1be34c844100dd 0x3c0098009062d) (w 0x185412989a48883 0x26960d682e10506 0x315a655c22d1bd1 0x27044524dad896a)) (q (w 0x2d263298b489b67 0x2d1254bca9709c1 0x45416d4db985b2 0x373e01584289b83) (w 0x223a6ebc1b303ed 0x284a6f2c4790912 0xc226f4c4f90ab6 0x2a7a38ec3030e3a))) (q (q (w 0x357a6f5c47d091e 0x62455d4d5f835a 0xc4c4bd4df589f2 0x32ac5f44dfb862e) (w 0x3c009831097d3 0x32ae19b83310736 0x2a3c45a85471159 0xe241c684c89c2f)) (q (w 0xc54188830a9c5f 0x3c00480130736 0x13dc29a880707e2 0x1abe35784851322) (w 0x2e1a53ec62314f9 0x454718c81d1b72 0x209a71ac8170866 0x4545374e37817a)))) (q (q (q (w 0x38e60588db294df 0xba2029c92b00a5 0x14a71dc1e703d2 0xa1403840538576) (w 0xb8c17382569c7b 0x345c098888c85c7 0x111c455413185be 0x111e25a8cfc85cf)) (q (w 0x21a2446c9b91689 0x57c4974d178c6a 0x38fe1f084ee925f 0xc522edc5db0bfd) (w 0x2c459b4e418736 0x17162e28c769c87 0x374a173c44505cd 0x267430682bb056e))) (q (q (w 0x1e6a63bc59d1926 0x30b648c874d185a 0x324e6f182391ae5 0x1fa26b9c1b50505) (w 0x2fac3fa4c4b9896 0x32c71b4beb82d6 0x38de05e87f09ba7 0x16162c285870bed)) (q (w 0x26a224fc49f0c89 0x16be15b85af0d62 0x218a2fbc5731425 0xc52722c8730a9e) (w 0x32c4b14e478012 0x392e31b881e9c93 0x39361f183ed0011 0x2aba6d6c4bd1b59))))))))) (q (q (q (q (q (q (q (q (w 0x18fc4804aaf859e 0x25964b28bee9c9f 0x1ab432f8b8112d9 0x23ac22188b69703) (w 0x18cc5c089649ca3 0x2e0631f88ae92cb 0x160e4b28c890b05 0x160c3198e3500f1)) (q (w 0x18cc32f896c8b07 0x2f4a2c1c5830c72 0x347430b8b171a32 0x10724b2c0cd04e2) (w 0x256c2148617106a 0x3344b282c10cde 0x387a337c7730c4a 0x37c6e980fb00b6))) (q (q (w 0x2eec08d4bd3828e 0x32242c1411b81f6 0x387e18e8c548b07 0x7da71ac4bb0875) (w 0x196460e852714b2 0x30a4345860d0cae 0x296616c86a50b82 0x21be43780e911a9)) (q (w 0x161648383d90b09 0x5e42a6831d1779 0x35606a85f4983b 0x2f9a729c4070875) (w 0x170c0964e5582f2 0x395e304843a825b 0x2b7a670c15919c1 0xe0c1884e59863a)))) (q (q (q (w 0x39762b285269cb7 0xe6272fc4ab09bd 0x39242134399833a 0x154c6314e498852) (w 0x398e31e88bc9cc3 0x306a1bdc57706f5 0x27245734e658552 0x8943874ae7816a)) (q (w 0xe4c40383fe8e1f 0x1fcc6514807871a 0x11e4329880707ea 0x201e464899f0812) (w 0xd72651c4791a35 0x5bc30c4d1b8522 0xaec33b4e6782da 0x12cc6514e698b4a))) (q (q (w 0x236c34c899e9947 0x39ae25a88f28d33 0x39ac736c62f11bd 0x39be65186b30ca6) (w 0x328c737896b11b5 0x201c6498aa09cdf 0x57c32584f7102e 0x1bc4cf86750576)) (q (w 0x194c23c86b31cde 0x10ea329ce6f0c66 0x12e471f46758696 0x324e18e84fc900f) (w 0x19da33ac4b90ce9 0x13dc37185a305ee 0x240445b8c3106a2 0x2f0c29c854d122a))))) (q (q (q (q (w 0x168e29886b311ee 0x22dc1688807153d 0x188c63b89150aa6 0x14c441d86b30b46) (w 0x14bc0b58dd685a3 0x2f1c37245a389f2 0x20142e282d68dc7 0x323a16bc6b3081e)) (q (w 0x3064362440f8972 0x2462b8d930622 0x236a2e2c00f0026 0x1342403c06f1cda) (w 0x13cc29a80e101d2 0x57c66786530d66 0x307c037888e8ca7 0x333c4b5880698ef))) (q (q (w 0x12142fc88bd02be 0x3a40af8ccf0ca6 0x194e03480fa8bf3 0x1c3c1ba40d781ae) (w 0x10ec309852e86eb 0x323e6178b96900f 0x323a6ebc6371185 0xf041ba8807171a)) (q (w 0x2425c84f5077a 0x25ac07380dd01ae 0x12240af85f90d66 0x220206bc479091a) (w 0x5c437a43758c7e 0x154c6e188c10d1e 0x13c14f88c713ca 0x14141f883a3073e)))) (q (q (q (w 0x223c41587891092 0x14d46918dd5114e 0x1acc0af84f30966 0x14c459a82d0891b) (w 0x1acc0af84f30966 0x1a3c37482f085a3 0x370c13288f70df2 0x24543de8235016a)) (q (w 0xe7c027829f057a 0x22dc28283f10746 0xb4441d8a9f0f2e 0x348c4c08dd50c6a) (w 0x57c27984b30a6a 0x21d2132c48d0d66 0x17e413282d1986e 0x57c27984bb1302))) (q (q (w 0x18ec42e42658d66 0x994347c84105e3 0x17e406b84f30976 0xfcc37ac6b302be) (w 0x12cc29a8d231b52 0x38fe359815f09e6 0xfcc737c6351a61 0x12cc71f82651b2a)) (q (w 0x17e469184f30a6a 0x104c359898102be 0xc4c18a843a84cb 0x3c009839b1b2b) (w 0x12241f484e50eee 0x30dc59f448988f2 0x17e427a84b90976 0x1396359898102be)))))) (q (q (q (q (q (w 0x994209848901ad 0x1bd206bc26509ca 0x12146f284b91a22 0x99606b815f0d66) (w 0x4c1cd83110171 0xfcc3bb888f001e 0x1abc3fb83fe8173 0x14d425980b9091a)) (q (w 0x35c1328d2309e6 0x1cda05cc15f0d66 0x12e468840d781ce 0x71c0d08d9284cb) (w 0x11340db86e30a52 0x3c6db8d3105ae 0x99459f889f0f72 0x9cc0b8850901ae))) (q (q (w 0xa5c12781610ce6 0x2c406481f70496 0x226410f846508f2 0xc0c282871d04f6) (w 0x312c11787850ff6 0xee45a382b701ba 0x2e412c8d550c4e 0x26040af85f91baa)) (q (w 0x18d45be40b98d66 0x26042fc80d785a2 0x2e435981ed1b8e 0x87e31d886082c3) (w 0x1fb4132c635102d 0x26042fc85051542 0x30da139c15f0d66 0x9cc1cd8a9f1b8e)))) (q (q (q (w 0x328c4c085f902c2 0x323a0b0c0b90d66 0x262c14b8d791a52 0xc2418181650056) (w 0x26042fc8aa10722 0x14d42428d891696 0xf045c680b90712 0xef472b80dd01ce)) (q (w 0x12e40af86b309ea 0x30dc40b427382c2 0x8dc38781da84f7 0x9cc02f81650056) (w 0x39c06e827b0722 0x12e427a83c1171a 0x57c2fc80b902c2 0x2a7a05cc6b31302))) (q (q (w 0x2e459e840f1cde 0x1acc0af89811946 0x14ec6de40b98bf2 0x172c1ab852682c3) (w 0x13e42ac852684e7 0x10b422a849a84f7 0x211a14bc62d0852 0x239a168c77f00ca)) (q (w 0x5ca024c8710092 0x185c68c41738546 0x185c21d42d78c16 0x11561528b208773) (w 0x2d9223cc5590a29 0x286c32586050c16 0x286c3274489919a 0x2eb43a444898912))))) (q (q (q (q (w 0x29741478b64891b 0xc1c181820103ee 0x2e7a147c2d91022 0x3a45b444e588e2) (w 0x1adc52944898912 0x94c60d450582a2 0x230c0748e628a13 0x16e42f044898912)) (q (w 0x19ce58783028b73 0x7fe2b38a6903fd 0x77c615805f1bf5 0x2772357c0db035a) (w 0x5bc29546b38aee 0x130c6d446e382d6 0x11472d46f5898a 0x1c3e1a880dd06fa))) (q (q (w 0x187428a8d0714d9 0x15ac15c47778ad6 0x1e1607488608573 0x25823fbc6951561) (w 0x20461a283d90886 0x2182447c59d14f9 0x346a148998c6a 0x107244fc16f02d6)) (q (w 0x2aaa0b6c16902da 0x1a5c5c5441d8896 0x2cc2cd49618ca2 0x5a42b68a128b37) (w 0x18e43fe498182de 0x29b61de835c9427 0x392a53ec4831675 0x312a555c63f1a1e)))) (q (q (q (w 0x2ac63f482b70c4e 0x13d2255c4ab09b1 0x2a4a59dc6a70976 0x284a549c16f02d2) (w 0x235c16c881f13e2 0x34003801110c2 0x2cf655588809427 0x284a521c46b1485)) (q (w 0x18d45094b3f8c82 0x2aac3ad8808968f 0x2e2e5a3881716d3 0x3672521c3d91485) (w 0x25c140838d08ae 0x101c30f8b8d9cce 0x322440d8a430e6e 0x2d1c40b8b8b0e36))) (q (q (w 0x1c0088b3f10fa 0x2cfe1b081f3001a 0x207c25684a70f85 0x2cfc30f8007012e) (w 0x2cfe31a89c28f87 0x3400380110f86 0x4459e47c39426 0x20225a3c00d000e)) (q (w 0x324454d85b516be 0x387c2c9870d12aa 0x5ac644881b08d6 0x1c6c2a283d902de) (w 0x1fe400680070022 0x76c3f24b5f8f86 0xdbc117804b0382 0x164c38687490bce))))))) (q (q (q (q (q (q (w 0x5ac0b48e1f18e6 0x1fe418e854507b2 0x33dc40d41c18f86 0x1c6c5af881f0382) (w 0x2cfc00680070022 0x284c00680070022 0x16562ca86608383 0x702132c2651425)) (q (w 0x18cc4e141c19716 0x284e59f8a128f87 0x101c5b48c891719 0x205c39b887d0c3e) (w 0x70422784490886 0x34003801106c2 0x342432741c183e6 0x20242b2852b0a52))) (q (q (w 0x7b40b7816b1556 0x2d7e3018b2083db 0x2ac25b4c4670cc1 0x7b41324b8b84b2) (w 0x7062ee81c10fea 0x11a20f6c5dd03d9 0x85411983b507aa 0x2af40e7836b06de)) (q (w 0x307405880fb0096 0x5e440687ef072a 0x1d2438987430dda 0x275c39d876b1262) (w 0x15142c989430e82 0x7044008033063a 0xc241cc8cde842b 0xa7c15080b70166)))) (q (q (q (w 0x27c4131826702e6 0x56410a843f10fa 0x1bb436589a30f42 0x5e44a187430e76) (w 0xc743258621108a 0x1fbc0198afb0ff2 0x1cac2a286b9101a 0x25ac40d859303da)) (q (w 0x4438d81c11002 0x20220acc00d000e 0x1f945558b350ace 0x5660e0880102b2) (w 0x1ae40ac845f168d 0x13ca0acc1c11002 0x284a0e0c4b308ee 0x34008800702b2))) (q (q (w 0x7b62248a4282b3 0x176210ac4730b29 0x99e29585270452 0xc2210fc0e9043d) (w 0x13621dac303137e 0x15941ba43d588d6 0x3a40f688610f72 0x193c39b871b0942)) (q (w 0x2bec3aa861d1b2a 0x38d464b8cf70c96 0xe4418a83130d42 0x1fc40ac838b072e) (w 0x38e459b421f843e 0x270c074889888d3 0xa3c079421f843e 0x5642ee81bd0b02))))) (q (q (q (q (w 0x133c59a8cc502be 0x16561b08c8d0c0a 0xc0c16c86390fe1 0x18fc5908861053e) (w 0x15942b788810e36 0x307c0af8b350d72 0xe5c1c58391043e 0x307a395c03302b2)) (q (w 0xe443d0c21f0c66 0x1fbe0ac83970716 0x1fe62b7861d145d 0xe5c3f7872b153d) (w 0x1cae0ac838b0722 0x121e30f8487084d 0x1cac3aa830b18ed 0xe4410f83150622))) (q (q (w 0x1cae0ac83970716 0x20361ef82350bcd 0x54407d80650ef6 0x2a3405880b51bb2) (w 0x151c0bc8be70e92 0x1fe4235871b0b26 0x1cdc63b843d0eaa 0x307c18883170bba)) (q (w 0xe443958c97043e 0x24c60ac83970716 0xe2c1cb865f03d5 0x187c21382030e56) (w 0x24c40ac8311062a 0x7ac644875483d7 0x7ac3f789c283d7 0xe2c1c883970f72)))) (q (q (q (w 0x1a9c63e41eb82b2 0x2a7c2bd880e8e57 0xc440f587070fde 0xe441cb87b90626) (w 0x203a0f5c1590716 0x1ee42bd83130622 0x5641c58391072e 0x203c3d089c2901f)) (q (w 0x5641c58391072e 0x1fbc04b8a9e8f43 0x5641c58391072e 0x24c631d87f0901f) (w 0x25c140480f901e 0x177418887f91866 0x211412686190f42 0xe441cb87b903d6))) (q (q (w 0xc5c0ac83150716 0x1fbc54f880f10c2 0x5641c58391072e 0x2c5c63b47a18cbe) (w 0xc5418887a10eaa 0xe2c1c88397043e 0x1e860f5884502b2 0x307c3d086210f85)) (q (w 0xe5c1c58391043e 0x7ae0f5884502b2 0x22045ff8dcd0e0d 0xe5c29d85450aa6) (w 0x5641c583910622 0x2c5c39b47a183d6 0xc4418a82590356 0xe2c1c8821f183e)))))) (q (q (q (q (q (w 0x2c5a3dcc159072e 0x1fbe0ac83150622 0xe4410f863d183d 0x22040ac83970716) (w 0x203e3108c8c8ff3 0x16442c98cb517fd 0x24946668194937f 0x255405885b51476)) (q (w 0x188423583d9151a 0x156461949f1849a 0x325c40782670502 0x18643fc89bf13e2) (w 0xc4418b85dd049a 0x1e8431083150626 0x307c39b843f0f72 0x1fbc63b875503d6))) (q (q (w 0xe441c58397043e 0x1c146ec428182b2 0x1c6c17c846508ea 0xc4c18b8c610ab2) (w 0x1d544df87b90502 0x1cdc21f831118ee 0xe4410f8c1f0fde 0x7ac0ac83970716)) (q (w 0xe2c10f8c1f1c0e 0xa060ac83970722 0x1e861ec8e1f1c51 0x187451785591c0d) (w 0x1bc18883170bba 0xe2c1c8821f183e 0x13423dcc159072e 0x16542328ce10296)))) (q (q (q (w 0x24a46ec877b0d72 0x5e456581c9192e 0x1c6c2c9831d1b1e 0x10fc03787550f72) (w 0xe2c1c8821f183e 0xa044228159072e 0x1904430459583d6 0x165438382f303fe)) (q (w 0x307c21f863d1102 0xe5c1c58391043e 0x7fe0f5836102b2 0x159c17786a104cd) (w 0x187c1c883130ff2 0xc5c0ac81ff0e6e 0xa9453542ef8bba 0x5423280b10eaa))) (q (q (w 0x121c21382030616 0x56418a83111baa 0x1cdc30f8281108a 0x109a00ac2ef03fe) (w 0x1d544df8a3308ca 0x220413385590b06 0x17743f88637094e 0xc541898311062e)) (q (w 0x7fc39b861f06c2 0x87c60f844305de 0xe4400a8c9707b2 0x7ac0ac83970716) (w 0x197c30f81f48617 0x1cdc00a83150622 0x5641cb838b03fe 0x7bc098825683eb))))) (q (q (q (q (w 0x32cc26482e30fee 0x1a5452586190ab2 0x7d43aa85830ca2 0x187c17780150616) (w 0x177414081ff0e6e 0x307c18a8311062e 0xe5c1c58391043e 0x560f5836102b2)) (q (w 0xe2c10f8c1f0f86 0x4c60ac83970722 0xa420f5c4b90521 0x57c4b341f58966) (w 0x95e2a9891483ff 0x10fc20b8a3d02c1 0xb8e065842c82c3 0xbbe126804516c5))) (q (q (w 0xc2e06d80e510f9 0x21f2243c0cd1951 0x21f22cac05b00a2 0x5234ac05500be) (w 0x32040098c570012 0x14d427b84b507d6 0x319200ac69f09e6 0x2c9239bc565069a)) (q (w 0x1dee6438c2d02b6 0x9c468c8bdb0405 0xa9457347b98c42 0x1fde32180788fdf) (w 0x189c308866b04e9 0x1fe62bd87728cd7 0x61c3fc82b712c9 0x10141e5480f8c3e)))) (q (q (q (w 0x17546218e23007e 0xddc1b8847d001e 0x19e467682d71006 0xb0410589250cde) (w 0x20d4017850d03ce 0x19ac35487731a06 0x187c161880f15f6 0x141c499877a8417)) (q (w 0x246447788fb0b26 0x15d427683190a1a 0x256c58b87b90a62 0x366424386170c9a) (w 0x82c48f861f02e2 0x3292105cafb107e 0x9b457d861f1a82 0x2f243f842c18416))) (q (q (w 0x20d432642c38816 0xb040c782c3162e 0x82c1038afb0c3e 0x3ec17d864a8417) (w 0x28342bd81d912ca 0x187c4d0820b030e 0x4b2105c85d119a 0x2f8c216412d86ae)) (q (w 0x82e105891c8583 0x258a161c02f1b9d 0xf0c04c42d78656 0xdde0aa8371813e) (w 0x2c3a15cc6b70571 0x27f413543cb8472 0x31c3e08471054a 0x2832276c1710162)))))))) (q (q (q (q (q (q (q (w 0x187c2038d610582 0x175631e88de8a1b 0x13b43ad89050a1a 0x27e2276cc89123e) (w 0x23bc0cb84ed1c7a 0x36120cbc25915fa 0x137c2c987391622 0xa0c1ef8c5b0336)) (q (w 0x1adc17a89190e9a 0x34cc496879b0a62 0x5240ad8a0d15f6 0x119430b84070272) (w 0xbc161842d01f6 0x23bc0cb80cb0042 0x5c4644891f15fa 0x342a0cbc83f0c3e))) (q (q (w 0x65c48e419b85ae 0xb0e2548810832f 0x13b607482d791be 0x13b4065813902c9) (w 0x241413e8ca713f2 0xb5a276c61f025e 0xb0407d84070272 0x81c5d042d79176)) (q (w 0x3d40cc81e703d2 0x15c40eb82d70196 0x187c09789050af6 0x246450687e109da) (w 0x65c57e825911de 0x65c48e887b123a 0x6640ec8a0c8333 0x388a0ccc91d032e)))) (q (q (q (w 0x101c2ea41d78196 0x28342bd81d70582 0x66430f812f120a 0x1d0a0cbc197123a) (w 0x6662c98cdb1636 0x82a0ebc4070405 0x30da0cbc8cd032e 0x81e0cb81d981d2)) (q (w 0x10ea105c22f0611 0x2216bc5270792 0xdde248847f06ee 0x13b6248847f0011) (w 0x31b2286c3571619 0x3a443c45718906 0x20dc12980808bab 0x11640864081835a))) (q (q (w 0x11661508398821b 0x81c46f87f7032d 0x81e0bc8bbc832f 0x11e630e84f908f1) (w 0x164c66d86fd0e85 0x19be1a886c48cd7 0x1aa60ef80451c59 0x9ea171c32d05c5)) (q (w 0x382213dc4f91532 0x169c6f646fd89a6 0xe241c9849a8ef7 0x10061df84008fef) (w 0xd2e60c834b0011 0x99c1c483c10e6d 0xe846d447379cba 0x10aa407c453077e))))) (q (q (q (q (w 0x104c23284711312 0x20de31c884a906b 0x1814267487b81c6 0x21ee43d885d191a) (w 0x24a61f983e91b51 0x25c499c63710b9 0x1ae430e845f10a2 0xe342458cfe92b7)) (q (w 0x1bf64ca86fc92cb 0x1406189651a19 0x262672b884a92cf 0x1814344863d18fe) (w 0x1ad459a8003191a 0x212a4d0ca1f10a2 0x268425d89bf8c7a 0x1dfa4d0ca1f10a2))) (q (q (w 0x23c36f8acd010e 0x9fc0ba80a30e06 0xb343d283ad0756 0x21044b38da90342) (w 0x214c42180e90972 0x2cd429880170006 0x21ec3e384d313b2 0x386c6ea88210d72)) (q (w 0x256c4278a1f10a2 0x1bf423289a110ba 0x5e229880f0942 0x2d2c00b8609086d) (w 0x287c42889bf0c96 0x134c4ec86b90006 0x2bc414682e8802f 0x2e7c1178309060e)))) (q (q (q (w 0x10ec4b38c7f0d12 0x14c400180e90a1a 0xbe2043c4650cbe 0x21c42580a3887e) (w 0x192c42486050c12 0x21ec4238b3515fa 0x5c42b859308ca 0xf3437e895b109e)) (q (w 0x134c4ec86b909ea 0x1cac63d80f2810f 0x2174065849d012e 0x29b431b81651506) (w 0xe8404388510b02 0x2cd4001800509ea 0x21ec26989d90cbe 0x5c37e895b0d72))) (q (q (w 0x2bf40518848810f 0x256c42785931096 0x3a434740a38dfa 0x21c40780a31676) (w 0x211c4ec801710ae 0x32ca00bc46509a6 0x12ec325840f0c0a 0x210431d885d0d3e)) (q (w 0x2cd42b2857501d2 0xb643058cea810f 0x21ec42e892d012e 0x276404386b90c6e) (w 0x1594428857b09a6 0x24ca00bcb35002e 0x159442889ad002a 0x21e00b8b350aea)))))) (q (q (q (q (q (w 0xf7414f89530bcd 0x743bf8125046a 0x3ec061859300b6 0x2cd4298895b109e) (w 0x21c42380170dfa 0x291a051c0c302a6 0x29d459a853116ce 0x256c4278593010e)) (q (w 0x1bf457e884908ea 0x212a051c0a30f4a 0x182442481ab196e 0x1a7c6468afb0c0a) (w 0x24cc0438b350006 0x28c410856710a2 0x276427b4087966a 0x5d66d480a387e2))) (q (q (w 0x215c2af863710a1 0x1a220d0cb35010e 0xfc42f78da90cae 0x5d217cc7eb09de) (w 0x21743f582f9096a 0x21c42b86b50342 0x5e2698b35002e 0x214431f8b9b1081)) (q (w 0x28a043c0170abe 0x2122051c69f09a6 0x1d9a0bacafb0356 0x1814305858116ca) (w 0x134c4ec8097002a 0x2cd434f817512b6 0x56425885d0146 0x1d9a051cb030d15)))) (q (q (q (w 0x25c30280a305b2 0x21c04881bd0d3e 0x2462af8dfe810f 0x1db4333829f15dd) (w 0x1fa421f8a6713ae 0x10c1af41758b26 0xb442b2837f0136 0x24442b8175108e)) (q (w 0x256c42780870efe 0x21e59a884b0d3e 0x212404381ab1041 0x120c1d283ad10b6) (w 0x119470e880f09d2 0x12f46d4884b002a 0x5642e84b50976 0x18ec00a40878c72))) (q (q (w 0x6860748840802b 0x56043884b002a 0x37da043c43f0391 0x339a168cb350c6e) (w 0x15941ff42f9802a 0x1a2466483c118ce 0xf763278c8d0c0a 0x2e7c16882351041)) (q (w 0x164c3bf83dd10ba 0x193c298895b109e 0x26b427a83a1079a 0xbe400a885708ca) (w 0x18e455682e885a3 0xc1c1848af1051a 0x164c33e8b9f045e 0x14c44ad887b109e))))) (q (q (q (q (w 0x26b427a83cd0c9e 0x2622174c01510b6 0x32cc34481750a3e 0x21244ad884f191a) (w 0x24a422b83e90c9e 0x13d416883f7108e 0x215c17c8465135a 0xba442e4175802a)) (q (w 0xb44494847b02ea 0x119400a89ad09ea 0x25ac42b885b05f2 0x374422417595f6) (w 0x5c32586090522 0x287c42889bf002a 0x255200ac6b902ea 0x265412f40178b26))) (q (q (w 0x54426417590b6 0x213c6f7885084bf 0x1c82168c5450a76 0x16d400b42e988d6) (w 0x3a431f884085f3 0x212425081ec87bb 0x187430f8689109e 0x2e7a207c1750c0a)) (q (w 0x154c2358c73037e 0x27a0dfc59307b2 0x28dc26c443782b6 0x13be69784f489d3) (w 0x1bd228fc4c70cc5 0x3104614855f15c6 0x213435087e90b82 0x142418045ef802a)))) (q (q (q (w 0x193c2f88da48cc7 0x216435087e902a2 0x1a3e0a88da48ccf 0x2ea43bf83df173d) (w 0x349c424846b05a6 0x193c2988015109a 0x192c30e884f0b26 0x8bc0ba866710ae)) (q (w 0x1fa442c86a10d1e 0xc0c1118b0e8ccf 0x181434786670d16 0x1a843f481510c96) (w 0x103c325422390b2 0xf6416880170b6a 0x211c427817508e2 0x215a00bc71f12e2))) (q (q (w 0x2134350801706f6 0x216411187a5002a 0xb461ee8850802f 0x213a1bdc8590bde) (w 0x5d430e840f05f2 0x154c32582f987b2 0x11c4350837b10ae 0x88c3d28015109a)) (q (w 0x5c410885902ea 0x193c2b282d0802b 0x21643508015108e 0x1a84048864e802b) (w 0x5e00a884b10b2 0x211a048c25f10b1 0x37fc298856505f2 0x11c435080970c9e))))))) (q (q (q (q (q (w 0x212c00b88570122 0x5d411187a5002a 0x181c326401590b2 0x5417840178a46) (w 0x5442e88370342 0x2ce411d8b0e802b 0x179a048ca61028a 0x2d820a2c5530466)) (q (w 0x193a0bacb1d0796 0x18cc00a41a18aca 0x5431a88408447 0x56111884b01d2) (w 0x88e11d8aa10ff5 0x10ac22b80ab0c31 0x13e43148407014a 0x32ac2cf890e8157))) (q (q (w 0x31ec4f0835c8467 0x97e24f84e28477 0x33f2168c1890bed 0x146449a42f18d4a) (w 0xdee1ef8a0685f3 0x272a111c6b10445 0x1a6c44643cb8d36 0x156c114852a87bb)) (q (w 0x174c2ec835109f2 0x115e6078380881f 0x13320bec06102f9 0x13145f9449f8712) (w 0x155c09644cd8b8e 0xdbc01a8348825b 0x14c60a434986ce 0x227228cc6b11772)))) (q (q (q (w 0x32c2c545238196 0x167e0a880fa8b17 0xc4a2e9c15b0f05 0xa667298299014a) (w 0x32ca2f7c6bb0ae1 0x1a9460146678cae 0x1b7e30f84268d6b 0x28aa37ac69718e1)) (q (w 0x19443468c49045a 0x339414c879e8dfb 0x1a5c37e4299880e 0x8ac04746978c4a) (w 0x8b611685d88457 0x54c00280c312c9 0xa41d483388dfb 0xd442b48c5e8753))) (q (q (w 0x2a4090476780ce 0x3741a884568243 0x1dfe2aa864488af 0x311a3c1c0791cd9) (w 0x21523d2c35b078a 0x83c53c47c786aa 0x26ea3f4c18d0a22 0x2b430c8293014a)) (q (w 0x2b6315824d09f2 0x13e40d987e903ed 0xa4e05680110c56 0x634288820f04f1) (w 0x1b6c0fb420f8c56 0xa4c29480a5041e 0x93427c8011015a 0x1f8c6b585f4815b))))) (q (w 0xe42149c62b031e 0x38ac2958267036a 0x2b412684f90526 0x7dc208894a8fd3) (w 0x35ac2d0839304f2 0x63c3f1851106b6 0x2d0c62b0006 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008532686258180),(4,119860593524869),(5,123159597981865),(7,119860593524871),(9,119860593524883),(10,1474612),(11,1121527164670107745),(19,125355601207437),(25,15099961385),(29,1044962122310688903),(30,1491011),(32,113260906135695),(36,1148550411634647175),(41,1148557009375174818),(44,8523422693281852891271),(46,923348437818286213),(54,3166850113202627106908418604445470220431294481),(55,16979255381),(56,11274756136),(57,9887945740058838016004),(60,17047683159),(62,626470203544961933733667250324),(63,75264155684704446714396840),(64,8560329686181041479816),(66,9445881505704490705103),(67,279807093085741852045445767185),(68,4683326650489069047411050351887272877389676561),(69,42540468498609103542788855944636022918),(70,4612100397977322422332),(72,1153054006630932637),(75,17114800372),(78,1035950524204638342),(81,633902378359568138588464087184),(83,140204444623077),(85,8523427206779434082451),(86,8560329707621518319763),(87,117661972979867),(92,16980386007),(96,1026937826452086931),(103,846776247090651269),(105,117110270763165),(106,1031441424804364421),(107,17047683254),(126,812122821762932697843544432657),(127,77380661380303427791585442),(128,1157562004706615336),(132,67),(133,136354877866071),(134,995397782834733202),(138,1148557008704086178),(139,1148544913002610895),(141,7268773857749825110056),(142,2292184663456931934276724996833312),(144,8117288054694178087052),(147,13171430162980866957332),(149,812120101089506725772176728081),(150,1085494519158989007),(151,136905574113449),(152,80273342496881),(155,9445881521095975510191),(161,262460819450183661710485979152),(162,111225344855139287552073769),(165,1153010575720292497),(166,9150346226077474152533),(171,8301958157414907936913),(172,1335409),(176,279805582112943788293202976836),(177,15089819494550180372486),(178,92919471177861),(179,995412079304810661),(182,14295670947),(185,11363757330148387823657),(186,9445557213542279782545),(190,950370033166598281),(200,851279296895164548),(201,1026919682631073957),(202,1026915284316102788),(203,139649050722388),(204,309519165776233357734605922340),(205,574473397090807682966138028164),(208,140754200355017),(209,262474118076966323544475885574),(211,711654512695975969),(213,92914571714612),(219,819750800968704134),(220,1035923583082487942),(221,1035927981531652230),(223,309519165702428380786294464553),(224,9445746396066402181280),(225,1080973869852729385),(226,8892344054061624213664),(228,34156139297190099395354641),(232,631419243840446821342454792354),(233,126458200178887),(234,106390158035981836896362576),(235,1121514519011033236),(236,17047412857),(238,9335092958717185171618),(242,1783483730447679532),(245,1013428127752904839),(246,37783101282034715055530057),(248,134702926586022),(250,1013430327111729287),(251,102266259734690),(252,124806717800596),(253,15385147558008480768045),(255,140202833854684),(257,1121513419298078868),(258,1148557009576280221),(259,31435797858558812415664148),(261,140750106132529),(263,70126147164347284642439316),(264,130302598054029),(266,1711436585461522509),(270,1035927981732978822),(271,968354193227153521),(273,1139543212245262498),(275,12819169447),(277,927846537203146886),(278,1144046262788145343),(281,604187585475324561788092661965),(285,77077507502626044510847176),(299,9150665990448251215913),(303,299612925157454736733382311968),(306,2031779),(307,76775645027646455489872070),(311,1153054007906115744),(312,103366241058964),(313,9408884439714182652111),(315,963880279541031001),(317,9187550532977523728510),(320,9187293780513253261425),(323,1148550408278655136),(327,77380661344279578105102496),(328,122060220809351),(329,70126147164364327274037381),(330,314470019017617729175188652064),(331,623989487504961895271482228884),(332,9187478468785342161058),(333,1121530463808979169),(339,1153022121867600032),(341,1153061703682113693),(342,77380587593330981982404770),(343,851279847053607069),(348,16712081637),(351,3481969),(352,73753072138612911082086548),(353,34155954870289455863037983),(360,8449626716386238996613),(363,70126220951342273326080198),(365,1148557009576755388),(368,1148522920622260386),(369,1098995421161267333),(370,631407152995754114171500994708),(371,1008916275814670423),(372,37783101282034714652876873),(373,23386869869015719981317701364006960530239127888034),(375,140200014946439),(376,1148555360108077278),(377,1157518018873057365),(380,77380661366792630587482310),(382,20771479613851007288923743741341335581),(389,117660026175574),(390,262470492295739760873408970758),(391,262470492369558262365773406226),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(397,9408852890874270728340),(399,12581134352622161305620),(401,124807187701924),(412,954875284611965060),(413,1026932878649892996),(414,68916926115773679280586888),(420,54504960150234700260387877024921362500),(421,8043748802220925706402),(429,963883583378350214),(430,1035941177416278150),(431,1035945575865442438),(433,6003850756274581760990178428919846),(434,1711436583582269469),(436,9150634525732254580777),(440,7637744768020833730696),(442,1035908187637710903),(443,547233879157993619320214716549),(444,14056855885013754445856),(445,106389641527148872808505361),(449,1044949476249747589),(451,15053020595190753755202),(453,923326993851793540),(455,66797763728692827791163440),(456,932334193106534532),(458,102763306808175503287689289),(459,986377388634980484),(460,2150098843603716459575852614696964),(461,119860593524899),(462,125906363785349),(468,116561655931021),(471,1148557009912176828),(474,1153024871183458464),(475,13577312602189103489072),(476,122060220711091),(477,140204712902815),(485,9408979025751919280290),(490,106390084249006641569767504),(491,16711983305),(494,1148557008570015906),(510,1711436585125765173),(512,8855446084306689687696),(513,1080987069898621072),(514,1144037465621446814),(519,76775645059170552631640265),(520,981902380739747986),(525,12544240882069075992596),(526,12544330959009425367060),(532,120960574849172),(536,9445881522748330311893),(539,936845489248239752),(544,124809201172684),(547,77380661420846272550281435),(552,118211795779765),(554,37783101282012172315336733),(555,70126220901794977823129734),(556,170158797070203461017491916287379673071620),(559,140754200355045),(560,4949482416688578056024804088381572),(564,38093241262727706014243065101012853215571116204073),(572,1121523316177797284),(579,117110606307506),(580,136903426236500),(582,1661887643107762212),(588,1135030266232471708),(591,1144037465621373086),(597,106389051208817216626221087),(599,1148541612319850653),(603,37782510954694208404062237),(607,139649251729448),(608,77078356169914583492591688),(613,125906229469331),(614,1148557009375387855),(615,140204511600799),(626,309519165960714329613159235613),(627,1080973868241920017),(628,37782510954696409776521276),(629,120958427046042),(630,995412629462950021),(631,77380661308245834894655648),(632,92369648123944),(640,41875022798103199739606694292454080544),(642,1121528810648649885),(643,107599010140684363212816420),(644,1085468127524167842),(645,77379738813397469150724264),(646,1040455223410835663),(649,1044961020786016365),(652,9408979022454189703330),(655,9408924963310440538269),(657,1098995421160743045),(658,131404995559591),(662,9408924972109151125670),(666,1153045214430617760),(696,9445818456958840709280),(703,139104395829405),(705,9335079439123485098071),(706,13577884560991651110985),(708,117661570236615),(709,120960574365829),(710,15385039471619571621961),(711,9335115478367811158180),(714,963850594338021462),(716,1878069770868924493),(717,14647097636781151133702),(719,10537304200),(720,22016455610475957889148579250821834030610138677381),(721,71939609694265668510605484),(726,1135039063399366828),(727,9335137969424691437730),(728,1135039063399170220),(729,1148541612319907997),(732,500914421643819640010504582637496452988972),(733,111225344837137533896097839),(735,311994441502579288907440308268),(738,4564081967666118052877509807964262),(744,9335169516062693638264),(745,1085481869137510536),(746,139652406165558),(747,1080995317645164718),(748,1144046262788145326),(749,5192925804921273132636621099106478),(751,1116992766971650089),(753,136354878636152),(758,1148557009375109282),(759,1085491219550281888),(760,1148550411768438946),(762,1031423832416747653),(763,8449626716386238996644),(764,16980385975),(765,77380661434362020106969276),(766,5192923329041194570895913798467746),(769,92367097372725),(803,544758000333995134207485255828),(809,60452489807397539049160836),(814,1121531005711491109),(817,77380144641767090760868002),(819,77380661375804228358594766),(821,309519165776233357734404456468),(823,8892371098751414640836),(825,9445588745336875384989),(826,1013428127752904905),(827,1153060608667254972),(829,837764648178663557),(831,314470926191642825358326612016),(839,1153061704151875741),(842,963863238788849750),(843,77078356138423477673304226),(844,1139547061610004600),(846,140204444623079),(852,8560325178182428033160),(853,15385147554160190070813),(855,8560329682331811217570),(857,1121528809709142152),(858,1148550411634589886),(863,136904701550793),(864,1787965337157812228),(865,1040455772025438319),(866,8892371098750475092164),(867,1878069771674361948),(868,1715930838636208164),(869,3547445),(871,136350716583976),(872,3514641),(873,3547409),(874,139654621479032),(875,1153061708783009975),(876,3547421),(877,131403921899695),(878,126458199531606),(879,1121517267790217412),(880,9445854488501685108808),(881,127558852591779),(883,3023145),(884,3481897),(886,3547433),(887,4612082381927867654173),(888,141295566651479),(889,8117414157133615865989),(890,1148557009375371469),(891,37782510954694208873799697),(893,1927573629621936148),(894,1013422626704695429),(898,1026941673467609245),(899,756685010740740136),(901,2810185),(903,70126220901798828530000034),(904,3481929),(905,3514697),(907,117661972242516),(908,262470492037476332793191841836),(909,1026900988382969956),(910,77380587606836832189563040),(911,140754200338601),(912,37783101282031965873807433),(914,139651399213128),(916,103915996954786),(917,77078060986019097074917545),(918,1711436585461260333),(922,3514721),(923,42208039780443733308574324501079728326),(925,3481957),(926,16711983273),(927,2535551290036761647528482061975581),(930,106390084249006641502658592),(931,1040455223679312073),(933,37783101282028116576272420),(934,9372026932528314458153),(935,7895855044022208176169),(936,16712106225),(938,1134987379439861884),(940,3449209),(941,16711999717),(945,140754200354985),(946,8560329696077853819015),(947,69823878766432928002285700),(952,9408924972109419585698),(953,16712007861),(955,616566985794377865346520776836),(956,623995532539951397781544075397),(957,77380144830927622167199917),(959,13872496527367905673257),(961,139654621479033),(962,968354193227153462),(969,68917036850263168278495260),(974,1022438075987951764),(975,1121517267924459668),(976,309519165702428382436367343686),(978,77078245336349749439611014),(980,136904701649097),(981,1121499673590669445),(988,616564567352370770334988017812),(993,1116972980930379863),(995,8560329705973458854023),(997,120960709206197),(998,703187724824897537175839735820),(1004,140204712902839),(1009,8560320698774204096645),(1011,1148557009375518910),(1012,5152326320672602235065974534873250),(1015,4612082381927599218717),(1016,1143994578694602878),(1017,1031445275242807497),(1019,1135030266232430748),(1020,136902688022697),(1023,1121499673456427141),(1025,139104932913353),(1026,1080973873006977129),(1027,8781690632659889864870),(1029,959377233696587923),(1030,111225344855152483302187025),(1032,34155954870293305093595168),(1034,1148557005348479124),(1036,8117526758669507674244),(1038,633902378470284644474674446456),(1043,1080944183911415920),(1050,73752334255292427660927028),(1066,8560329705973257527431),(1071,15100706952),(1072,819735405523927094),(1079,7181353014),(1080,1148550411634647238),(1086,963850593599782998),(1087,11363757331797856657444),(1088,1035908187637710950),(1089,139102516601013),(1090,1008886589873487968),(1092,64986478234349958526271542),(1093,1035953266741813289),(1095,1139543212379906212),(1096,38388006895680449608409117),(1097,1031445275377049801),(1098,77379554269379043970416786),(1099,77380587534779238151790760),(1100,819735405523927161),(1103,1044962121505898659),(1104,1697907642959831108),(1105,125906632220841),(1106,11363649243757330898964),(1113,9445876949321391718428),(1122,9408979013656820613174),(1131,12752183459),(1139,1148550411634647206),(1145,1153061709118423223),(1150,812120101089538250969568321543),(1156,1134987379305578550),(1158,250091696476507745731731595284),(1159,9003096605238333579460),(1161,309519165997544756919495245870),(1168,954873080286290009),(1169,1008923978503233625),(1170,1098977826827509908),(1171,141300466098309),(1173,140200551743650),(1174,117659959279749),(1175,140202833838288),(1176,1143994578694602807),(1178,1148536116574019782),(1179,250093207855174735694440038473),(1180,1481735960357691462),(1181,3416445),(1182,140204713033918),(1183,194072191795292),(1184,37782916796577930048897056),(1185,107598382910851808959569961),(1186,544759509646406076895413289100),(1187,9002970490150350651525),(1188,1148555358832672879),(1190,1148550412103983266),(1191,138553901154391),(1192,1130520617948717189),(1193,1661896989560578108),(1194,37783101322573159686963280),(1195,134702322122872),(1196,141303955292256),(1198,141303955308668),(1199,140204712886453),(1200,1148557009375502524),(1201,70126147096801536703266948),(1204,3449141),(1205,16980582625),(1206,141295700902008),(1207,9445881521099398504638),(1208,140754200109225),(1209,9445552686847001804840),(1210,3416405),(1211,29319919527920164816945172),(1212,73753182891143743537709225),(1213,8560329705973257527465),(1214,8560329705974398525606),(1215,15827743316089871400992),(1216,1085493418573504675),(1217,812120101421584147895967621137),(1218,153824911779821020458324547491185597644808),(1219,1607853793696514108),(1221,102266461036706),(1222,990909029768831124),(1223,619027450555899340452879679642),(1224,9445818456959310438560),(1225,6198826666080448053288),(1226,136905640345652),(1227,819737051435286580),(1228,136905573867689),(1229,1148557009375109289),(1230,9445872508951536042172),(1231,139104663568468),(1233,15643401971191922327581),(1234,77077581330114941900103842),(1235,1103491867922202676),(1236,1153054008510218409),(1237,7933005284632488460420),(1239,140754602557599),(1240,255046175978743031858834210824),(1241,76473561146694288360972489),(1242,9298239956233342033961),(1243,139654620708951),(1244,1148557008569884834),(1245,1098981675453816980),(1246,1044947826982305928),(1248,3416373),(1249,1116972980930379896),(1250,1153060607593439420),(1251,8892407130847169839230),(1252,1535760462040702996),(1254,26599504284289937011146772),(1255,103064911087296949554421801),(1256,240188176162224716726678061085),(1257,1139543209158131872),(1258,240188176162224716727684694036),(1259,3514709),(1261,117658549485654),(1262,1085495064887853192),(1263,1085495618804056136),(1264,122060489285767),(1265,126456051843159),(1266,8855391997672062066729),(1267,1044934630963486856),(1268,1148550408412930208),(1269,1148557009576755357),(1270,73752887527039391577047177),(1271,12147990664),(1273,104465887043719),(1274,9298185943824139460677),(1275,2150128559605231334346751075393563),(1277,140754468339869),(1278,169882935853116),(1279,3121509),(1280,1711436584387518493),(1281,959379434061930644),(1282,77380661420841874503745735),(1284,117659959025750),(1285,87971467427973),(1286,16712007893),(1287,1711436585461653564),(1288,9298113886230101631065),(1289,1116982327584538756),(1290,7822320307240392400950),(1291,140754200436967),(1292,11363649245956555579433),(1293,1157562007659987028),(1294,9003029041897000100018),(1295,136905372786913),(1296,4612122898381125484573),(1297,3449161),(1298,99516540919941),(1299,2109610786955935926285395525107720),(1300,2109610787560398836092710112460808),(1301,1153061709319880926),(1302,139653412601943),(1303,623995533130310267332200071364),(1304,1139514621721690274),(1305,37782916796577930048897104),(1306,229256563753020),(1308,37782510945687010961489952),(1309,1121496924677243028),(1311,309519165702405862788157579305),(1312,9335151509363181977757),(1314,9224471039422762541239),(1315,1711436585461653596),(1316,732891939054749636707565772838),(1317,626467786025566774630070681732),(1318,12544222867670566346781),(1319,309517654397557393561750044704),(1320,13134536684180303421481),(1321,9445818433865673605277),(1322,29319919509904114892136477),(1323,8855464076159572877366),(1324,9408924972660920082594),(1325,37782510954696409776357408),(1326,1148555905367113890),(1327,1117018613951668344),(1328,1153018272503029917),(1329,106389641527148872540086289),(1330,8523364145387318870070),(1331,12544240884268300673097),(1332,140754200363189),(1333,4612100382582213353492),(1335,77380661434358721370972322),(1336,208919893876828),(1337,8855464086055177527368),(1339,8412616117598292582454),(1341,9445881501852642836639),(1342,9445746392767196111008),(1343,1013431426018943123),(1344,87971467501701),(1345,92919471251589),(1346,812122821504678280811744927761),(1347,9003042535651304448173),(1348,1153045214564941981),(1349,812122821762973238486863757380),(1350,4612172457770585071636),(1351,1080989261941514281),(1352,14610298737421724516418),(1353,1099005867796832419),(1354,37782510954694208404054045),(1355,2292184663456931943283924251574304),(1357,812122821652252239999162458182),(1358,2924841),(1359,1117012568181407864),(1360,139100905914530),(1361,900799097895395409),(1362,1085491217536663709),(1363,136350113235064),(1364,1144046262788087982),(1365,1335399),(1367,1126003273486491802),(1368,16979877940),(1369,139654083772503),(1370,139654084608112),(1371,6715317457704702353462),(1372,125906229543069),(1373,8560320698775009263749),(1374,732891031327367257607480066056),(1375,1031445275242299525),(1376,9371909852130196578344),(1377,1098996520874180756),(1378,849261022683239689058718654472),(1379,1139547611298848937),(1380,139654889177175),(1381,37782658488106155097006109),(1382,7674566190327676371077),(1383,139102651064477),(1384,138552827437180),(1385,138550679928919),(1386,1715902247910801428),(1387,138550679953532),(1388,138552827412535),(1389,37782326446705681700921373),(1390,562996686424023069),(1391,309519165813126859626725679133),(1392,4612077878329112698909),(1393,9445818464106941358256),(1394,1040435979809603759),(1396,9445588749185166082193),(1397,17181909173),(1398,136351723847800),(1399,9445881487009235861649),(1400,1135011022027219100),(1401,732891938021731965830582009873),(1402,8892375605650314879142),(1403,8265145769249180598430),(1404,5030607103040759198264794079887496),(1405,17181909205),(1406,16711950549),(1407,8892375602350102446216),(1408,1116979029250982008),(1410,257519336712220040576608272392),(1411,16712106209),(1412,16711950517),(1413,4612140928724164378644),(1415,103915527094429),(1417,123709756727494),(1418,77077322895552824688771220),(1419,117112082825397),(1420,6715317451105015078933),(1421,1950091627758788644),(1422,9445557221238995419293),(1423,8560248627436069126277),(1424,37783101282014371540017193),(1425,9003038032051945513128),(1427,74962403673992326500368504),(1428,77380144857964065217847501),(1429,8781695141208258961583),(1430,136905574113481),(1431,125358687903844),(1432,1098977826827403397),(1433,594282856124500891624589729940),(1434,16712007905),(1435,5192923328738667914020240177209492),(1437,1148541614467711136),(1438,1035917534291869828),(1439,1116972980930379831),(1440,139649251860520),(1441,3449189),(1442,1153061709319626942),(1443,1884323),(1444,633901773675297423283573186764),(1445,9445818456958974943392),(1446,1085491218744918185),(1447,138552827412583),(1448,8486358058452854907048),(1449,9445746396066401747101),(1450,9371972920119111884869),(1451,110511657296005),(1452,9371765743541136334889),(1453,1121523865865715808),(1454,8412535051706494820393),(1455,415985636596371757652783833129),(1456,9445579743085422968977),(1457,140200014921894),(1460,1711436585126076507),(1461,103366240837765),(1462,1116972980930379903),(1463,136351656697976),(1464,139654621216888),(1465,139650191532086),(1466,9445881518349948297423),(1467,1035937873579024425),(1468,136351723749462),(1469,9002835366219214913669),(1470,139654620708919),(1471,136353804181624),(1472,126457259556919),(1473,77380661366797577248817318),(1474,136351656640599),(1475,16644751542),(1476,139654621610104),(1477,16980025507),(1479,1153060606586691772),(1480,42540427933790804778730348264128422098),(1481,16644489303),(1482,136351656640615),(1483,136354878374008),(1484,100616589312040),(1486,117659959361576),(1489,136353804124215),(1490,57126357171771942881370153),(1491,1098981675319574661),(1492,102266460979345),(1493,604183655986723406334272274580),(1494,1878060425221546020),(1495,812122821762973238486863740936),(1496,1080994217999442085),(1497,1153061709319749822),(1498,1153058410181042345),(1499,89466672607154294797762601),(1500,1148550411030200482),(1501,10738630791),(1503,1116994974048518160),(1504,1117010913141375006),(1505,1117018059497611305),(1506,105011816611870),(1507,1878051628054650900),(1508,141299928957063),(1509,77078171589914098054824056),(1510,5192928284428571947153069450952824),(1511,140204712845471),(1512,1026918033095172228),(1513,1080981019228774512),(1514,7674777890300112208007),(1515,6715425576530815139861),(1516,1148536116574019785),(1518,9371851300941021036598),(1519,140204712902846),(1520,1531345375247114260),(1522,1071983720276877513),(1523,15385147569556574478372),(1524,76775645023141754001875113),(1525,132502493880392),(1526,1148557009576886460),(1527,16644882519),(1528,1040453574143418569),(1530,1148557009375445182),(1531,9408924967160140701858),(1532,139100503318676),(1533,77380661380308928101482672),(1534,139100503318692),(1536,141295700902000),(1538,134702322122836),(1539,8781695141208057897161),(1540,9408924972110828986569),(1541,8228216230858358964254),(1542,812120101421584151194838286344),(1543,108312969494662),(1544,9408979022453182972082),(1545,623995532539951397781544075412),(1547,1153045214430625949),(1549,132503634845858),(1550,30528513220555479965835284),(1551,981902380337037398),(1552,2109610787560398836092709978243080),(1553,77077913371529712034717864),(1554,9335169515514481582200),(1555,15827743314990091337760),(1556,1148550411634221218),(1559,17047535737),(1560,9150670547930928717944),(1562,73752887671172173986431108),(1563,17047142521),(1564,9372080983420290474079),(1565,314474552489432276833996636191),(1566,8412679160296561352741),(1567,9445579741985777082516),(1569,139652406214782),(1570,111225787599528250737033264),(1574,1130537659036631188),(1575,9298059812248247607377),(1576,9297978721614351212598),(1577,6916581478613943833437058046877713),(1578,15385147560759407583300),(1579,1080983771162443888),(1580,13614134027244725207072),(1581,2292179711696774801765023678332960),(1582,968391031363379333),(1583,70126110207819738898301060),(1585,111225344864159682557190192),(1588,936859236700815495),(1589,1144052860663341242),(1591,9445881521099398168751),(1593,37783101282034714451451940),(1594,15053002578593220976646),(1596,851280947035054242),(1597,140202431144134),(1598,77380661398327724590162089),(1599,1076488417469587590),(1600,1013429776953188487),(1601,119859250970779),(1602,954862087519248519),(1603,16712081609),(1604,2072825),(1605,136900472963112),(1606,140204444647649),(1608,314474553079800153585719410768),(1609,13134568226422340100169),(1610,110513066606725),(1611,1008926177124515936),(1612,846773498512949407),(1613,117659018911784),(1614,1148554806929318056),(1615,92367097348136),(1616,140203907219615),(1618,73752887527039391577047172),(1622,1153058410181042407),(1623,9408884439714383716527),(1624,815247201072857236),(1625,77380661420845722727334094),(1628,117659019305000),(1629,92369647886376),(1630,126455112523816),(1631,77078245493992227595428002),(1632,12618036868861905264713),(1633,8486358058452854882472),(1635,1589839395522650204),(1637,140204712829085),(1639,140204712583328),(1640,1098999269787607236),(1641,139653413257342),(1642,1035925232349929606),(1643,8818336396986193051784),(1644,102762421346446116274118676),(1645,13134590746619634556964),(1646,9445818456959444656288),(1649,1098999269653364869),(1650,1121517267790217349),(1651,136904298971356),(1652,812120101089538254818597478468),(1654,9002898420463094104198),(1655,125908377215123),(1656,8523427204029648134313),(1657,5192923329947888899567644306800796),(1658,10805313564),(1660,9408884439714182586569),(1661,1031427680908943508),(1662,9445881521099398504670),(1664,77380144857966262831538351),(1666,11363577188362517651485),(1669,1031441426750709908),(1671,17114095670),(1673,2924853),(1674,8560329692229227577479),(1675,123157517115488),(1676,1098995421161300116),(1677,69521425950599287018160327),(1678,1121499673456427156),(1679,1031445275242733716),(1680,1031445275242733749),(1681,140752589652176),(1682,1098999269652856979),(1683,17114800341),(1685,16712081639),(1686,140752589668560),(1688,981897982156128310),(1689,1144031963700273247),(1690,936859236700815493),(1691,136904298799273),(1692,136904298799161),(1693,106389051217824415410806801),(1694,1153059505598488736),(1695,309517654397539374763851644957),(1698,2292169806060655839924442538180616),(1699,100617260753065),(1700,106390158035981836895911967),(1701,13134550210373489336356),(1702,138550679928953),(1703,37782510954694208873816093),(1704,127005875388591),(1705,9408924972111030313161),(1707,1098994319703179412),(1708,14362787961),(1709,9335097462319832539309),(1710,140754200338633),(1711,574474002033391393988452622470),(1713,136354475016279),(1714,104466155495590),(1715,8154384229017440518280),(1716,136350247354464),(1717,604184865318429938479321612437),(1718,12544348973408136634388),(1719,117111478722729),(1720,136354475982944),(1721,1040435979809603719),(1722,15436529751),(1723,1135026966690889852),(1725,123159664599136),(1726,77380661420850670596448434),(1727,9150666049822886010953),(1728,16712081577),(1729,959376683940782227),(1731,7379508363184359145493),(1733,120960574890117),(1734,8117526773515532419205),(1735,309519165702428380786294431785),(1736,1071983720074371111),(1739,732891939054749636707565772808),(1741,1148544910854889641),(1743,123709353427077),(1744,10738622600),(1745,1148522921024987298),(1747,9408956494009484279928),(1749,12544348973408136634436),(1750,9408920465212465315952),(1751,725132322269470741),(1752,8486502191235465855176),(1753,15385039451826013151252),(1754,1148555360645005502),(1755,981897982156013608),(1756,1153061709319626935),(1757,117108726890629),(1759,633901470742785174533928779980),(1760,9408979022453518598306),(1761,257522055762165886130237808648),(1762,1148557004543115424),(1764,9445579743085892747424),(1765,59243416400319521383055493),(1768,9445881521098123239623),(1769,1080981018557595760),(1770,15100870713),(1771,126458065313876),(1773,1896106160080879717),(1774,99139628415845147576139784),(1775,9408852888124954845344),(1776,123705862881296),(1777,105015642783906),(1779,8449514108801221148808),(1780,1040457422299799716),(1781,9335169515514951745656),(1784,4612172455571360227357),(1785,824248351939559476),(1786,8560329707623531487365),(1788,8301958181607116439685),(1790,126456052047926),(1792,855787295105851537),(1793,17114800307),(1794,1148555356684542047),(1797,1135000024628928636),(1798,1157562008867946598),(1799,126458870620256),(1800,136904701649065),(1801,1153018273308360861),(1802,1148555360644874399),(1803,1080989268317118505),(1804,8265145769249046364316),(1808,70126184003803232857030790),(1810,1121524411662123080),(1811,5497692734500429561909),(1813,109412279795844),(1814,70126183859670450447646854),(1815,1008928926440464542),(1816,633902378470284645024900022392),(1817,1157562008465047639),(1818,1148541614467727558),(1819,9371905338087692075134),(1821,1144019320927789214),(1822,92362802389045),(1824,65894242622850078675615876),(1825,5192923328738667914020240177209365),(1826,8855337975369738035254),(1827,65894242622850079749456006),(1828,604184865318402917431044898984),(1830,1085487370991116421),(1831,136354877866039),(1832,9150593976835685163095),(1833,122060220833990),(1834,126035128889807458126962729),(1835,134705074331846),(1836,309519165813126859627061223453),(1839,106389051208812818512216095),(1840,111225344864155832655675433),(1842,1085471426193268898),(1844,1153060609002799277),(1845,9445881521098324664503),(1846,139652339015766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fae0da80470a55 0x223c40947fb89f2 0x143a407c16902b2 0x1fa43fd859d0622) (w 0x93427c880f0526 0x21f23f4c0ad0c56 0x38ac29581b50f86 0x13e41268293015a)) (q (w 0xac40fb426584ca 0xcd410782790b62 0x168428a85111ad6 0x6d4189818f0fc6) (w 0x14a42938b2b02d6 0x2b4315824d09f2 0x2bc518898e8527 0x304432885cd05c2))) (q (q (w 0x93427c8d5b0fd2 0xce2057c2930c56 0x14440c78c0f0f8e 0x10441c685b1145e) (w 0x93427c8a5d0c32 0x170405780ad0c56 0x1f1c18840af8526 0x83c28a802d1ad6)) (q (w 0x18ac12684f9031a 0x29a4132420f815a 0x99c28782658bd2 0x1fec18983910622) (w 0xa4c056862b09f2 0x2be1ce820f015e 0x11c18987e306b5 0x2bc0d985cf0a56)))) (q (q (q (w 0x2be14980ad09f2 0x56440982650a21 0x13e414980af02d2 0x260444f40af8c56) (w 0x1622132c1591026 0x2aec18842938b86 0x29a45b643398a2a 0x104c0cb835b8bd2)) (q (w 0x6d419c818f0b82 0x18ac05682930a56 0x143c057826509f2 0x14ac0da8339181e) (w 0x2b431584f90526 0xce2149c0af04ca 0x149c0da8313031e 0x2b431584f90a52))) (q (q (w 0x209a208c0af04ca 0xce40c785898262 0x2b427c87eb0c56 0xdf22d0c0af04ca) (w 0xcac189850f0bd6 0x168414987c70fc6 0x13e405782650822 0x1142057c0ad0c56)) (q (w 0x2bc0568339181e 0x1f2a132c62b09f2 0x204c40788e718d6 0x9940b581f302b2) (w 0x93405784070c32 0x2152132c62b09f2 0x170c2d8429386b2 0x9e428880090562))))) (q (q (q (q (w 0xc440168c0f066a 0x271a016c62b09f2 0x87c1c5882706b6 0xb428a850f031e) (w 0x6cc10781f7143a 0x93429585270dc6 0xa4c13280ad0c56 0x16c2016c4f9015e)) (q (w 0x18640d98af50cda 0x2450e840d03ee 0x14446b5833504f2 0x83c189818f0a2a) (w 0x994056862b049a 0xd5c1a884f90526 0x1182056c0af005a 0x2b400381691526))) (q (q (w 0xa4c132802d06a2 0xb631584f9015e 0x145a056c1591025 0x2be315818f066a) (w 0x2b41ce80db1c55 0x168a0d9c02d0aae 0xaa4394820f8db6 0x18ac12689bb124a)) (q (w 0x6cc0168557015a 0x9962478678843f 0x18ac6f18729150d 0x2b41268d730db6) (w 0x6d4297802d0aae 0x83a0dac1b309f2 0x2e9c15487290566 0x87c0da80a50b12)))) (q (q (q (w 0x155c056862b049a 0x145a016c1b3005a 0x1bc41641b38752 0xb6417f41b59056) (w 0x22e456e87ac841f 0x1fbc3dd421f914e 0x22da13cc8c7122e 0x95e402883b04ae)) (q (w 0xa4e464806f11b5 0x113418e88a10c89 0x2f406583908553 0x243c0b3888e8563) (w 0x156413d41678b3a 0x9d4128813084f7 0xcd6138862b031e 0xb6449586350fd9))) (q (q (w 0x16742b6858e8673 0x564409816f02d2 0x11dc2418a9e82b3 0xd664c080ac82df) (w 0x1e0a1adc61b0d31 0x186c56343a98c86 0x113634d8db88823 0x3942230c55d1be9)) (q (w 0x2fac05642e785ce 0xc2e074830a8a1f 0x77228ac1e90cf5 0x53c37941dd901e) (w 0x14be31189b28a57 0x2cea2c7cb8b0b5d 0x195c73545a182be 0x7d620681f48b47)))))) (q (q (q (q (q (w 0x992042c4c50109 0x1a6c53742658c4a 0xab635882ac8b5f 0x1e8216bc35705ad) (w 0x131417c45c38892 0x173e1428dc285f3 0x1c3a1cdc39b0b89 0x6f45af45c582d6)) (q (w 0x81e29c82068bd3 0x1b229cc6291c91 0x884047406d8276 0x21c2110c09f0136) (w 0x41455745eb867e 0x3372082c65b161e 0x111a30cc6bb02be 0x2642223c6a30cae))) (q (q (w 0x1aec0af861908a6 0xb861708d648cb7 0x1622336c3890939 0x1adc534467b8012) (w 0xb3414a46998aee 0x378c1414295895a 0x1a9419c89a88dc7 0x37407388848de7)) (q (w 0x13e42ad897c8e1f 0x1e8606482708f07 0xa423f1c47b1511 0x2fc69247e98976) (w 0x19406680fa817f 0xa6e2ba829a8fd7 0x1a24327837318fd 0x35dc58989e10cae)))) (q (q (q (w 0x13cc27a83a1010a 0x15d60af84bb0d3e 0x240c074863f10ed 0x240c5a785670ff7) (w 0x201641e8b350ace 0x106a407cd1b1cad 0x15346cb441b887e 0x20863ad89029027)) (q (w 0xa3c15381b916c5 0x206c56981b981ca 0x15d446e8805037a 0x57c646860b0c9e) (w 0x201605a8c1c8aeb 0x74a413c6371205 0x13dc19e8439078a 0x5741fb806509ea))) (q (q (w 0x134219ec1a11aba 0x13d427b84530cda 0x247c0748ad689a3 0x247c56885750cdb) (w 0x15d626989590aea 0x20de20484770fe5 0x22e2420c6b71769 0x113c46588dd18ba)) (q (w 0x246a222c44b088a 0x21162ba88438c66 0x294a040cbe90101 0x2ec3aa484782a2) (w 0xae447c48498192 0x212e2a9854d122e 0x1e642368c531499 0x5240ad87bf0fbe))))) (q (q (q (q (w 0x23b421e813902a2 0x34f4125484d908a 0xc1c18182010146 0x197413440a385b2) (w 0x1c9c0dc86cb0c92 0x1efc1298a4d016a 0xa7c05181751752 0x216c42683070606)) (q (w 0x23b421e881b15d6 0x245c421883d108a 0x1a84320887705b2 0x26520dccac91086) (w 0x1c8c656873b14a2 0x11b431e8a671206 0x141445c89f50f7e 0x23b421e881b190e))) (q (q (w 0x23e435b883d108a 0x190443b81b90572 0x11b40b041b99086 0xaac38f87bf13ea) (w 0xf6440d8637123e 0x10f417989711172 0x211447681b91086 0x5843b1890282c3)) (q (w 0x2114476843d05e6 0x253a0b0c8430372 0x210c31c891f0d3a 0x24220b0c161122e) (w 0x6e613e8b7b01b6 0x232c6c18e0b10bd 0x584465800b02c2 0x94e0b088cb1ade)))) (q (q (q (w 0x19fc35f85b71205 0x283416685310582 0x9c41ef861710ee 0x245c4da84871376) (w 0x2bec35b896d05f6 0x57c476883d1236 0x5243ef815b0f32 0xb062b0835e84d3)) (q (w 0x1f7c254863304d1 0x232c0af814911da 0x9a61298161180a 0xb3629186171661) (w 0x202c64a8bbb0ea9 0x185c291875485e7 0x240c3ad89ed0182 0x3ec5dd896d0c6e))) (q (q (w 0xbcc319891b15f6 0x58460288cb04d2 0x1443aa40c184a6 0x1a945fd425380b6) (w 0x39c06e875484d3 0x192606088dc85e7 0x33407d82cd05e6 0x23b40af82cd8c5a)) (q (w 0x21dc07486488cbb 0x111412f4649819a 0x23e42a6891b0512 0xcdc45c8c4f15f6) (w 0xbcc232832d124e 0x30446e87cb08a2 0x1974066883d02b6 0x2c32482cd0272))))))) (q (q (q (q (q (q (w 0x355a060c65d09a6 0x18b406685230042 0x78c2f98c068513 0xb362bc8e2d0706) (w 0x15e416683511c59 0x23740748d4c859b 0x304465844582c2 0x19263fc891b0be7)) (q (w 0x353232ec6051899 0x19fe138881b18f2 0x237433f818505e5 0x19fe06088cb02c2) (w 0x247a0ddc1bb03b5 0x19fc48d8957012e 0x1c9e0b282f28d3b 0x4e40a482950fbd))) (q (q (w 0x16dc0dc88770e4e 0x284448b83d90d3a 0x4bc47685771206 0x246c4ab85750ee6) (w 0x232c0b088dd0cfe 0x6e632488b90182 0x23740dc80c905e5 0x6e606088cb02c2)) (q (w 0x27d2324c0e910ed 0x245c61085b71042 0x25b435b84ad052a 0x22e448d857511da) (w 0x1e64627804b027e 0x325451280fb1422 0xbcc3ef88771092 0x14c407180e901ce)))) (q (q (q (w 0x15d43b98aeb11da 0x58446e85f31236 0x3f2179c0c11196 0x1d6c45c8a1113ea) (w 0x17942db8903165a 0x1cc43998a23057e 0x1efc1ef846d06f6 0x30e43cc89b5122e)) (q (w 0x56c35b815112da 0x23b446580970292 0x2bac298891b0aea 0x30448d89570ee6) (w 0x3f617981b9107a 0x30606088cb088a 0x1b6c1e48d7d0bad 0x25c30286d711e6))) (q (q (w 0x6e670186a10bba 0x81e05a8e3d040d 0x138a179c02d11a5 0x1792222c3df027e) (w 0x1d7c39a84d91c0a 0x14a22ebc75d057e 0x156c27c8de9176e 0x19fe1a08c0c8be7)) (q (w 0x1a22199c3330851 0x1824407469d8c0a 0x19844ff8c928e4f 0x128419f8e568eab) (w 0x28a22e1c1ed0b86 0x357a405c3cf0682 0x13e42ae80810076 0x15740c186ae8103))))) (q (q (q (q (w 0x168a357c55d134a 0x2974522480f8d4e 0x5d4051481b83ee 0x5162cb81449043) (w 0x10a22cbc6a50555 0xe4c333439f873e 0x94405d8d1c8ccf 0x21161858a089087)) (q (w 0x1adc1818e65060d 0x88c5918c1a9093 0x213612382b70c4e 0xbca427c99d112d) (w 0xbce46d8b870c62 0x2d42428c2870029 0x52284c3070a12 0x228c00a48538e52))) (q (q (w 0x215e15b801490ab 0x216625a84bd183d 0x13d423b83e7183d 0x3a42dc57109e6) (w 0x1a320f5c1f503d6 0x11b446541f58cae 0x44400d807290bb 0x18cc454401b83fa)) (q (w 0x7f62628bca80e7 0x2a5243dc4830665 0x1f463e887af0952 0x22ea446c46b13a1) (w 0x1f3a447c919190e 0x32723e7c7db190e 0x10f4448489785b2 0xfe40448786913b)))) (q (q (q (w 0x14242688969058e 0x22ac019815f04d6 0x1f3c2588b0b113a 0xa9407088a902f2) (w 0x22e407489a708ea 0x2bac44787ad1b0e 0x225c2828c890ea2 0x4243218afb0912)) (q (w 0x20a469588b10fea 0x193c2b588ad0aee 0x218a1fcc8b50d6e 0x22bc1fc84d18c7e) (w 0x21ca1fcc8b51a56 0x159444b88ff0c7e 0x321c350864f12e2 0x18ec439450587f2))) (q (q (w 0x141444783f9190e 0x36606c85888a13 0x93417d80f51a39 0x1fdc1af456b95d6) (w 0x1afc1968d8b06fe 0x23642c4889d118e 0x3a407280db01f2 0x1db439a84df079a)) (q (w 0x23a423884ad1402 0x5409c87bb122e 0x5240a887cf0ad6 0x3224282888f02be) (w 0x1d461fc8c870a12 0x25a466182c70111 0x5e4305826b054e 0x20e432581a10f2a)))))) (q (q (q (q (q (w 0x34e469b86b9067a 0x227423a88e91616 0xa940588dd3118e 0x2d5c03087bb01f6) (w 0x1f3c46c85890962 0x42407080e901b6 0x245c1eb88f5120e 0x14144478c871912)) (q (w 0x14241fc875101ca 0x329405d85888113 0x93464a89990343 0x39404480150c42) (w 0x321c28483d70ea2 0x584465408987f2 0x2134184426b91ba 0x130c33342a7856e))) (q (q (w 0xcf656a8660858f 0x1fa1fcc4c71c29 0x31a42c4407f8c0e 0x141606e83510963) (w 0x1426152847513f9 0x26323a8c47703fd 0x39c2c447878906 0x32543fac0dd0f9f)) (q (w 0x22765dd8588911f 0x9c40c280df01b1 0x18b46768ac2913f 0x257c5d882709143) (w 0x2452451c2b717da 0x2362458c0890c6a 0x245407488ff8c66 0x22c645888730112)))) (q (q (q (w 0x1622483c44b14a9 0x198c285490981b6 0x18cc31888d28a17 0x2bfc1608df88cc7) (w 0xca41c4800300c2 0x2bfa194c0e90583 0x10a41af801f0ac2 0xfd400484771b1a)) (q (w 0x1b121afc32d0006 0x27430c434d869a 0xcb41af834d0006 0x2761fa832d1a6a) (w 0x57c27b8aa50939 0x1c1fa86bb0cb6 0x3a4194809d0bf2 0x18cc3d8409d9162))) (q (q (w 0x274319830a8653 0x306c2d385da813b 0xe241678de305aa 0x1aec0af8570859f) (w 0x18cc07488a885ab 0x142a04ec09d069b 0xa3c52c435f9352 0x34e0698014851f)) (q (w 0x1ac42c782b7109d 0x62e0c587a089ef 0x142e23584710f5d 0x33522edc0e91af5) (w 0x186618089a91852 0x304c491850b14b5 0x4e406080f501d2 0x1b5c250860f08b6))))) (q (q (q (q (w 0x1a941438bf70116 0x378c15a829f049a 0x8a40d881a50566 0x2b94617816b0e52) (w 0x9340b587291bc6 0x1b8a045c2b30bb6 0xacc0458b63103e 0x3a446f408b849a)) (q (w 0x18620d8c63302d7 0x1a941778b6311ae 0x18bc04581b105b2 0x54126809d1162) (w 0x1dec2b082ce8117 0x33ca0d8c2d907da 0x6542d281b11106 0x2e9c15683010232))) (q (q (w 0x2fe4153884d09ee 0x189c2c782b717fa 0x9340458ab10d62 0xd3404e88b1002a) (w 0x7e00f83908117 0x23ea08cc63311a1 0x246441f88ef1b1e 0x15144e741959176)) (q (w 0x20bc20d8593063a 0x6c645588cf11c2 0x8a635b86a10bb1 0x11e428883310b61) (w 0xa1e2ac84f90c3a 0x7d2167c57511d9 0x1a0c3274331896a 0x25ec29483c7045a)))) (q (q (q (w 0x6b42b3860703e2 0x299413341f1825e 0x18e443382d70b86 0x187c43c886910ca) (w 0x1a8435c86070c12 0x10443b1864d10ee 0x21cc3ad886b0ace 0x143469841f183e2)) (q (w 0x99e0bc8bac845b 0xbe62e5835705f1 0x2cb21a6c04f1309 0x5445ee407f80fe) (w 0x2f5c350863906af 0x2cb4310864f151a 0x10f439088630aca 0x1bc0b0859308d6))) (q (q (w 0x37721c8c75b10d6 0x11943a08c170e26 0x29dc21f87211286 0x1ae43d4804b10c6) (w 0x545eb815101f6 0x1bc0b085930a8e 0xe44434875b10d6 0x944652445b8162)) (q (w 0x37845128bbb10c2 0x1c840e484750f02 0x2cb44318a77087e 0x164c058845b0c42) (w 0x1d6c435806f02c2 0x7c4411839110d2 0x2c1c434445b90e6 0x1ea443144798722)))))))) (q (q (q (q (q (q (q (w 0x188400a831f0836 0x21a46ea845b08f2 0x21cc0f888230722 0x250a1c8c75b10d6) (w 0x49e2c98547024e 0x49c22dcb090029 0x25ac43b8dd51046 0x1bf4116412790d6)) (q (w 0x2c1c3c28b530c12 0x5445dd80dd0d72 0x49c0588b0917ae 0x1fc53b887301c6) (w 0x1d6c0f8839110ce 0x8b66448876824f 0x49c4348a1505d2 0xe44433807f10c6))) (q (q (w 0x21ac43981f10826 0x291c11641278eb6 0x4e426f872f1276 0x32c67280fb08ca) (w 0x39c06e87850a46 0xf6430f875b10d6 0x1afc431887310d2 0x8b60938865080e)) (q (w 0x1f24256809710f1 0x21a430f80e3045a 0x1e02116c12710ca 0x24b40e480fb028e) (w 0x10b461a83190a46 0x1cbc0ea439190c6 0x11c404b8bad10f2 0x265c06381790f4e)))) (q (q (q (w 0x164c432861f0a8e 0x1e0402d831483ab 0x5440e480fb1776 0x11c421487a70632) (w 0x21e42538a3308ca 0x110c1ec861f012e 0x164c0ea83910816 0x219c2c1844310ee)) (q (w 0x1d6c43580ad045a 0xf6430f81f11046 0x1afc431887310d2 0x219457e812710ca) (w 0xc7c25f4127824e 0x375444b87250836 0x2c7444a824a83ab 0xc74043422d815a))) (q (q (w 0x21e3d687a30eea 0x8b46f1860b15c9 0x2b435c88950c96 0x4c402d8087045b) (w 0x57c07d8bbb01b6 0x75405880b501c2 0x12242c98b09002a 0x1ea40938afd03e2)) (q (w 0x250c39d89a2810f 0x13c40941d582f2 0xc24376878b045e 0x141c14f874316c2) (w 0x22a461e874b063a 0x37540af80e9105a 0x2c2432780150a62 0x122404386b90f52))))) (q (q (q (q (w 0x49c056875b15fa 0x3a4597408783e2 0x1d6c043889711f6 0x15d2043c1f1024e) (w 0x8b2043c08712d6 0x3ec06d858900b6 0x2c40a980e11776 0x10fc56589cd0f76)) (q (w 0x22d418e80e911b2 0x23d400a81791baa 0x1ea441c896b0aea 0x21c5848afd118e) (w 0x21e09381f10eb6 0xa7c15b8c3b0181 0x25c0748ab4845b 0x1afc2c142b78c42))) (q (q (w 0xc7e03788c7062b 0xe4630f80971565 0x1a8416c81510ce5 0x18e456581950f76) (w 0x23d40568391118e 0x354445883611072 0xc7c48b82b7002a 0x1d6c0f88127010e)) (q (w 0x246470a87da832b 0xe4625084a70952 0x54406389471869 0x1e5220dc6170c16) (w 0x12dc3ed814117a6 0x246420d87bb1122 0x22d42218391112e 0x184418f89170d7e)))) (q (q (q (w 0x106e39d8d4a8723 0x22c42a68a670e46 0x231c235843d02f2 0xc7c48b81950722) (w 0x5441c88e911ea 0x7c40938087056e 0x106c37c41958eb6 0xc7e0748126856f)) (q (w 0x1cda0cac19511b2 0x1a041c8c56506a2 0x5c3038e570c9e 0x106e2b28b2d06a2) (w 0x247a23cc449126d 0x1ca227bc8bb05d2 0x144612687ab1aa2 0x122430f80970e49))) (q (q (w 0x15d635088208acf 0x361c0a886391176 0x9ac2c9846b151a 0x159c209843d00de) (w 0x159e4548259015a 0x160e03785830911 0x1e622b3c5671159 0x12c02780fb029e)) (q (w 0x36c02d81308b1f 0x53c2d2c0fb1776 0xd343c545c3818e 0x5444fd8175045e) (w 0xd3440287b0869b 0xc74135806f0d5a 0x5e420984491b1e 0x170c3a785e6869b)))))) (q (q (q (q (q (w 0xa9413387b10e92 0x322446e85931642 0x170c3e045d98912 0x8c438c85bd0f36) (w 0x179c2f0846f08ce 0x1d2469d84d90b0a 0xf6404b82670e5e 0xa8415185930c3e)) (q (w 0x12240848b21054a 0xd342ec84a90886 0x2bea133c3d9015a 0x99c32185858de2) (w 0x2b41a685d90912 0x18e43f0426787b2 0x99c070861f012e 0x2b41a684890bb2))) (q (q (w 0x99e2b383d91c2e 0xc7c321858504d5 0x1d6c0f881270b06 0x5e45d6872e869b) (w 0x170c3a645838b26 0x164c2f386390f82 0xf642c184d908e2 0x164c0bc848d0886)) (q (w 0x12340708d32891b 0x122430f8e17012e 0x159c133834d037e 0x1d6c0f88195063e) (w 0xaf43d841bf824e 0x11e4232846d0e3a 0x363c46e861b0d5a 0x8d41c7426787b2)))) (q (q (q (w 0x3ec2c9878b0b16 0x322406588dd0b4a 0xc2c69982670912 0x1392133c3d901c2) (w 0x322446e434d8b26 0x1e2c3d88235069a 0x6e4133815b02a2 0xf6470b80ad037e)) (q (w 0x7c4093831f0ace 0x23ea0dcc1950eb6 0x6e40dfcb2f112e 0xc7c09381f10eb6) (w 0x99e401826a8373 0x291a1a6c8030371 0x9ac2c9846b0d92 0x1afc31c88bd069a))) (q (q (w 0x6e40df81790a8e 0x7c40938195063e 0x1a84327434d8eb6 0x6e42b288df071f) (w 0xe3a23cc34d063e 0xd5c3e0438f8aca 0x11ac54680b5071e 0x164c23c834d087a)) (q (w 0x65418f81b9037e 0x12243ad81f1024e 0x99c09381b90d7e 0x6e618f81b90d7e) (w 0x6d641683150369 0x31c05f811b0851 0x119423887a302a2 0x187c04b8ac11466))))) (q (q (q (q (w 0x20b422183d90b26 0x6d441e86bf1052 0x6e44188195063e 0x1cda05fc1f10eb6) (w 0x1b6c35085651552 0x193c00b86070c16 0xba44148565165a 0x20f405f882b087a)) (q (w 0x6e4418882d036a 0x65409381f10eb6 0x14440d04017863e 0x93431080ad01ca) (w 0x1d6c00b8015017f 0x283a00bc12703e2 0xf44674411b9276 0xe540b18473070e))) (q (q (w 0x6c421f88fd082e 0x1c4c4eb80e9119e 0xd8418e85070e82 0x5e42a388e5110e) (w 0x233a0d0c8e1105e 0x181c47783910c72 0x6844558b2d112e 0x2fe05f80150826)) (q (w 0x2fe05f8c8911d9 0xc7c57d8e33119d 0x49c0ca80bf117e 0x5c043875b03e2) (w 0x21e0bc873e802f 0x5a05fc4431015 0x5e00b86b7142e 0x237a093c75b11f5)))) (q (q (q (w 0x2af20cac0170c82 0x24640258507153a 0xe64695815101f6 0x21fc05880b3016e) (w 0x1f0415b88a502e6 0x153418e8179010e 0x22ec488827d007a 0x6860938017050a)) (q (w 0x6860d08c89123d 0x23bc22484f7024d 0x20fc2088e111176 0x34ac48c41278342) (w 0x18840974127824e 0x6c6093845a8343 0x23ec48c82e912b9 0x2bac3b9875b0abe))) (q (q (w 0x23bc2248127002a 0xb32093c8bb0362 0x16420d860708ae 0x9f409780670ece) (w 0x6842b28413002e 0x23ba02cc195024e 0x9f403f80591c22 0xf5c0ca8127002e)) (q (w 0x1afc4664059824e 0x190400b412780b2 0x6c635b8cac8343 0x6d602c8afb1199) (w 0x5e44528d130a0d 0xb5c0f382288373 0x13e42ac827b050e 0x187c0d88407032e))))))) (q (q (q (q (q (q (w 0x65e3568059119a 0xcec24f80ed1c6d 0x33940da86b9032e 0x237c203879f0532) (w 0x164466881f0342 0x249c00a40ed824e 0x233430f81b0832f 0xfec21b41b180b2)) (q (w 0x8bc3a683770fee 0x164c1ec87490bce 0x25b441f88ef0d8e 0xa409786ad0d72) (w 0x23ec61a85450046 0x49c45d861f0c86 0x2334212842108ca 0x246407683a500b2))) (q (q (w 0x187c325875b0362 0x3342076c059119a 0x32c62141278c3e 0x16446680ed03ae) (w 0x13b41994059832a 0xd1c21a40ed8012 0x65623384e8825f 0x1620d8c2e911a1)) (q (w 0x6fe00b81b58c76 0x75e0df86a10ec5 0x5a0f8cb35119d 0x164c6f842298c76) (w 0x9ee4ff8a4684cf 0x20bc4558a3f11d1 0x1dcc59a8b5b002a 0x75c00b827d00fe)))) (q (q (q (w 0x6d2143cd2b0eb6 0xb5e00b82cd8d42 0x21fc02583991579 0x1bb436580fb02e6) (w 0x33d405880b3016e 0x250c0ea81b90e86 0x2bac00a8e3d02f2 0x23a418e859305ae)) (q (w 0x2384472882f1156 0x5c13e807f007a 0x204a0eacd2b0eb6 0x2864025829f0416) (w 0x2c437686cb01f6 0x5e428381b90e86 0x12ec5028e348417 0x181430482d7836a))) (q (q (w 0x14c40ea86b9160e 0x7560eb8017050e 0x5c67384bb0369 0x1c3c02d878c850f) (w 0x2c420a80fb0392 0xc742c98e3d0372 0x22ac47487930a9a 0x33d414388e1105e)) (q (w 0x34ac0ea846508ea 0x5c13e807f0eb6 0x68446741b983ae 0xc7410541c98372) (w 0x75432088a883ab 0x192c310801502be 0x375435c864f0a62 0x5c64d87a9002e))))) (q (q (q (q (w 0x7560eb81c90372 0xa7c09284650b19 0x204c2e7801d0dca 0x29840a5822f00d2) (w 0x12c60e80b106c2 0x2dd43f18c568297 0x18e40ab80591b5a 0x24b407980690152)) (q (w 0x2c45dd80fb0296 0x10fc0af8c1d04f2 0x2b446c8839151e 0x5c13e8a1f0c96) (w 0x375435c84130cbe 0x2241b084fb03ae 0x55e57580148297 0x1ae40dc81d50296))) (q (q (w 0x24ac6da414b8392 0x190446841d58b9a 0x1ae40dc801708be 0x22fa0a5c14b0392) (w 0x22f20dccb35141a 0x181430481a105ae 0x1ae400b8afb0c96 0x187c04b81b48393)) (q (w 0x6e40e488bf036b 0xb3a0a5c0170296 0xc420a5c14b1912 0x49c67280bd01ce) (w 0x52093c4070f3e 0xa8c22c41b99142 0xba201ec27d007a 0x163438641c98892)))) (q (q (q (w 0x3745b5889c8417 0x5444f780c5056a 0x544577879484f3 0xa7c38687bb1306) (w 0xadc131858d010e 0x5e42358449063a 0x22441c88f5118e 0x1b0a143c6a1015a)) (q (w 0x351408e833f044e 0xc0c3c7804f027e 0xb3e41883d915de 0xb3c10081d5161d) (w 0x1ed40a8868f045e 0x72422487d715ba 0x18141fc8607015a 0x14c400b8e3d050e))) (q (q (w 0x1a8457580150c9e 0x8a402c8d27012e 0x52c0eb8d2b0eb6 0x8bc55185e683ab) (w 0x1eb40a8868f15de 0x2eb414f82a50e92 0x20a453981791642 0x1a3a167c0ad115a)) (q (w 0x1d243d785e7045e 0x164c5908bad054a 0x754460882b02f2 0x9f403f82cf07b2) (w 0x5c71e8287015a 0x2bac00a864f0a62 0x8a402c8d270d42 0x52c0eb8d2b0eb6)))))) (q (q (q (q (q (w 0x1e243768af283ab 0xa7c2f38aef0ea6 0x164c59083d9045e 0x20ac0a8868f02f2) (w 0x11ac28588c1114e 0x14c471e828703aa 0x349c575864f002a 0x52c11480590d42)) (q (w 0x75c00b827d00fe 0x75669580ad0eb6 0x261407d82531369 0x1efc2c7815101ba) (w 0x30744fa846d0162 0x11940938a111196 0x245c45c884b015a 0x1d6c47c81791a56))) (q (q (w 0x190c64480fd002a 0x2ebc2c787be824f 0x307438680b1016a 0x22e422489f50b1a) (w 0x6d4465422991f2 0x5471e81270452 0x20f407e884b122e 0x34ac3ad81d51172)) (q (w 0x9f43218c8900fe 0x1fe0a581d7002e 0x1fc00b8c8915b1 0x2bbc6d18ae881fb) (w 0x16450d8aee824f 0x179c373881280b3 0x1643c489e5009e 0x20ac590829f0c72)))) (q (q (q (w 0x38f40a583d9015a 0x3f42c9801703ae 0x5443e840598a8a 0x68445441b58292) (w 0xb3432741d580fe 0x5e00b81d50aca 0x68422481b111b1 0x34ac3ad807f0296)) (q (w 0x110c0da41a1802e 0x22f446088c700b2 0x1a845758afb002a 0x1d6c695807f0296) (w 0x6fc07e81a1002e 0x2cc05b803c802f 0x16601d8764807b 0x36203fcd1d0029))) (q (q (w 0x3660a380df144a 0xfac1f08c811c8d 0xd5401d838081fb 0x51e0048e408077) (w 0x11ec0a5c00f0cf5 0x52a0d0c48b14fe 0x1314515414b8026 0x139c3ca41b18b96)) (q (w 0xd0449c867e836b 0x3c0a341bf894a 0x120424a814a828f 0x11f4247814a83ab) (w 0x2b417c8dc103af 0x94e23887b08453 0x193a143c3eb0295 0x374439342cd8d3e))))) (q (q (q (q (w 0x12ec167c6051cae 0x323439584d085af 0x15ec2bb8e25002e 0x18dc45d42cd859a) (w 0x5c45782cd05d3 0x5c17488ae859b 0xb3669b82cc85d3 0xbe61c983891b7d)) (q (w 0x23c218ac0171bad 0xcce00b831f8c6e 0x336c19dc63b10d9 0x19c07486a902e2) (w 0x19843b48b43002e 0x5c36e857b0b26 0x209c23586390112 0x1ab41eb80170666))) (q (q (w 0x5c707433392e2 0xd0419983148683 0x10f46d54315859a 0x192c30e85808667) (w 0x66a1a0c0170c9e 0x5f43b98e210006 0xcac2b780170406 0x5c65e419b99de)) (q (w 0xd3615a80148407 0x14641d784c31b6d 0x1f9430d84cd00a6 0xa944e4841e86ab) (w 0x11ac34787a3016a 0x17c416b882f0892 0x1adc00b87e500e2 0x541aa883d06c2)))) (q (q (q (w 0x187c415831d0c42 0x1774044861d1062 0x20ca1aac6b70c9e 0x192a1abc0171972) (w 0x2d0435b835706aa 0x19d21aac0171066 0xe345a44357880e 0x1ae41aa8340871f)) (q (w 0x2f6425d8cb28723 0x208a1cac6090c0a 0x32341ca8c9b112e 0xd5435c8391002e) (w 0x80e101883e8723 0x2dac4c943918722 0x1f121cac9ef018a 0x2894140813d01be))) (q (q (w 0xe543d181410efa 0x20bc1aa88391086 0x1df2140c1390722 0x4f40a087c501b2) (w 0xd5414082b50f46 0x2e7206cc391105e 0x2eec3838b9901ba 0x5414f8a6b0162)) (q (w 0xe44417846b01b2 0x1f12140c13900e2 0x16c3be813f1976 0x29ac05880fb0502) (w 0x11ac00b8833053e 0x20bc06c80150272 0xc0a140c0710722 0x38409988230202))))))))) (q (q (q (q (q (q (q (q (w 0x1df408f813f0f8a 0x30c07d805b003a 0x13c409c8391105e 0x5456e87a30502) (w 0x2bba06cc07101b2 0x4ce5a081018d42 0x3643e2813f0efa 0x20cc3f281390502)) (q (w 0x3661c8882f002e 0x5c41987e50265 0x5471380fa8267 0x1a841a0812700ca) (w 0x1c4099829f0406 0x20bc23583550fca 0xa842dc41278722 0x16643968b690236))) (q (q (w 0x20c429880150b26 0xd046ae864f15d6 0x5c41988250d42 0x1ccc15f872f1276) (w 0x20bc23580d909c6 0x80c1aa88390722 0x20e4093877d07be 0x3661c8882f06aa)) (q (w 0x5456e81510f45 0x36403880970c42 0x36600b88331682 0x80c06c8d271055) (w 0x20cc6938b4081b3 0x943834127802e 0x39c6d080fb0442 0xf7c3be815b00ca)))) (q (q (q (w 0x20bc1aa8839079a 0x1a3c3d141338722 0x316c397822f0d56 0x32cc250813309be) (w 0x182400a83f917b2 0x1a8404b8aeb0c0a 0x11ac4148637107e 0x1c4093882b0892)) (q (w 0x3641c8882f0fca 0x164c00b88330a66 0x1c61aa88391062 0x20ac30f8097097d) (w 0x20bc038882d087a 0x36c2038c0d90722 0x2d02093c7f708a6 0x5c419861d012e))) (q (q (w 0x1946d087068267 0x4fc3d1877d16ae 0x29ec07387c5027a 0x2bec415843d105a) (w 0x324441f86a10682 0x164c09c84d709aa 0x4cc41880710a66 0x5c41987e501b2)) (q (w 0xe4441783551072 0x36623e838e80e3 0x322a099c5b70529 0xf1c515407180e2) (w 0x362a101c4c5126a 0x195c60942818742 0x280a15ac60f052b 0x1c43674355818e))))) (q (q (q (q (w 0x1c464f883a871f 0x1814307842c80e3 0x1c61c780708723 0x14e21c7c6a709e9) (w 0x340434543958656 0x31400a43af8b92 0xe4c261823a818b 0x94612880148477)) (q (w 0x21ea119c6290465 0x1ac473443c78196 0x168435380848823 0x5fe0bf8014882b) (w 0x5213ac2750029 0x33400a42b38566 0x9c61388014819b 0x52067c0cf0029))) (q (q (w 0x32400a40bb8176 0x105e31080148193 0x5220dc6270029 0x18ac00a441f8c5a) (w 0x6160c280148843 0xb12126c24d0029 0x9b400a42c584b2 0x93e127801484db)) (q (w 0x520c3c1870029 0x63c00a418d831a 0x10d64a88014831f 0x520c9c2590325) (w 0x27bc00a443792ae 0x11664f3801488af 0x52157c2af0029 0x9bc00a445f9476)))) (q (q (q (w 0x119e12c8b5884df 0x52239c25916b9 0x2c5c00a447996d6 0x1146228801488f7) (w 0x5223ecb270029 0x17d400a448d9662 0x13465748014897f 0x52191c3230029)) (q (w 0x96457841f983f2 0x135e40c801489ab 0x52272c8890029 0x26ec00a44e797f2) (w 0x13c64af801489db 0x5227bcb150029 0x27cc00a45118bda 0x14e664a80148a33))) (q (q (w 0x522accd210029 0x1ffc00a455f99f6 0x159e61f80148acb 0x258a275c4eb0029) (w 0x317400a458384b2 0x163e3e580148b0b 0x52265c4cb0029 0x289400a400b8016)) (q (w 0x16e612c8c848b33 0x521cec39d0029 0x1c1400a431b8636 0x170e63c80148b7b) (w 0x522e4cab90029 0x366c00a45d99bce 0x179e65880148bb7 0x520e2c1c50029)))))) (q (q (q (q (q (w 0xb9400a407d80fa 0x17b640a801485cb 0x522fac99b0029 0x96452541dd83ba) (w 0x186652f80148c0f 0x1dda243c4870029 0x5b400a461b84b2 0xa5e14b801482db)) (q (w 0x52310c7730029 0x9640c846278f72 0x18ae65280148323 0x52177c2ef0029) (w 0x2bc00a462d8d32 0x19363fc8014815f 0x5219ac3350029 0xb400a40d581aa))) (q (q (w 0x196e3f58014805b 0x52060c0c10029 0x1e8400a465d8cba 0xa2614480148ce7) (w 0x5233dc89f0029 0xbcc00a467f911e 0x15ae2b5801485e7 0x52153c2a70029)) (q (w 0x62c00a46999092 0x8b611680148317 0x5234fc8a30029 0x9641ca401584f2) (w 0x232400b88c284b3 0x4d609a822a84f3 0x3562115c5b91775 0x176c1d443958bf2)))) (q (q (q (w 0x176e6ea85b98cc6 0xc1c26a82eb0589 0x377c16c89e91b92 0x176c1d486a7095e) (w 0x37540af83950ffa 0x159c27542eb9ab2 0x159e19c830289d7 0x28e16c84d10145)) (q (w 0x28c56e84af0651 0x9ac45e87fd0d4e 0x3564175815f072a 0x36441b640a38bba) (w 0x28c1d444d1839a 0x16e441640a3837a 0xea22dccd590146 0x16e456e83290b66))) (q (q (w 0x9ac45e80a3105a 0x28e6ac82eb072a 0x71456e8aa50651 0xbac6ac80a311b2) (w 0x22f41ca826b02be 0x216473640a38ffa 0x1aec051815f10b6 0xb5605188d905aa)) (q (w 0x234c4168cf111a1 0xd8429e85550a92 0x11fc248814a85d7 0xb6435384ee8653) (w 0xf1c1854395897a 0x1a9c1ca85a30296 0x28c16a85dd1cda 0x237a16ac8cf13b6))))) (q (q (q (q (w 0x15dc63e847f8c6e 0x1ae4325801711a6 0x13bc44b847e89df 0x236c00b81f111a6) (w 0x134c0f8c8cf05aa 0xa1e1f0828685ab 0x270a049c6d30125 0x6ac06788db01d6)) (q (w 0xa0c0d28045055e 0x33e05682e5049a 0x337414387470ccd 0xdf20d2c4bb09ea) (w 0x6ae45b89df1862 0xa0e1a88d350a09 0x246c4b681150ced 0x164c157c67d102e))) (q (q (w 0xb9609f823518b6 0x15a440382270d25 0x184c3078cf90b96 0x2802113c3510876) (w 0x13f2277c47106f2 0x64428b44f5930e 0x109c21486130196 0x109e0658abe8323)) (q (w 0xd8404e8d8b0261 0x2c4c143409d81e2 0x362c4e144fd9b1a 0x3ac57e80f1013a) (w 0x3ae30f829a813b 0xa6e1cd85dd0295 0x202414c86351201 0x2743a3886d0966)))) (q (q (q (w 0xe6e31a886c8533 0xa6414d409d813a 0x274480429986ae 0x101c14c83250dbe) (w 0x13f405284b0813b 0x1e1c04e866f06a2 0x27614c83eb064a 0xc4a052c35318d1)) (q (w 0xa666c580bd1556 0x362c05e8aab0715 0xfac1928787014a 0x3dc57c40a5813a) (w 0x16241888b4d01d6 0x224c20381eb0532 0x2f46c580a50a36 0xc4214cc09d1556))) (q (q (w 0x10a4196809d1556 0x294203829903d6 0x12cc0548462813b 0x181433a809d0026) (w 0x101c05282990856 0xdfc01c801e813b 0xcb43e7401f884a 0x12e472b801f085a)) (q (w 0x2b40a582870696 0x2742418477080e 0x18c414d401f81ba 0x7c075835702de) (w 0x7e04e84770906 0x1a4a04eccc706f5 0x20a052c68905ea 0x56c1598211015e))))))) (q (q (q (q (q (q (w 0x9c401881f902a2 0x63c29c8061065e 0x20e0ad88508063 0x2be32b84c30d11) (w 0x3ae244863f10c9 0xd92037c06f02c1 0xf8417c4161854a 0x7ae0308b1e82df)) (q (w 0x24040fcca59136d 0x10fc0a68531102e 0x23dc35780808423 0x2404108891503da) (w 0x1bc21983610c7a 0x1b3400d4081902e 0x316c04a86c1032a 0x4fc11a8347061e))) (q (q (w 0x3ec3cb804b150a 0xccc3de81510b4a 0x288c52a80b70166 0x2c401686d312ea) (w 0x240439c872f0e62 0x18f447b84d912ee 0x245412b81ed07b2 0x11ac44d890b087e)) (q (w 0x20441d836100de 0x155c0fc401b8952 0xa3a016c901102e 0x1d1448e81390d4a) (w 0x1cbc48088170c72 0x11ac21f8a6712ea 0x12a401688f700de 0x1e200dc63d0036)))) (q (q (q (w 0x6c4758817095e 0x20615286ee805b 0xb43de843f00de 0x16f43de402d8c32) (w 0x534390846508ea 0x1bc0e289150a8a 0x23dc0af8817087e 0x20ec4f48914829b)) (q (w 0x12bc3de8acb04ce 0x10fc03c815f102e 0xb447b814d00de 0x18cc43a801b11d6) (w 0x170c078847c8037 0x4f46a4402d902e 0x21d400d8b7881e3 0xe4c24e85348037))) (q (q (w 0xe840ff414d8712 0x248a0e2c4bb0b42 0x2d5c18541ed8146 0x11ac05188ce83f3) (w 0x1a5442f42118826 0x95e06684cb0016 0x99e314809705e5 0x33446d86271419)) (q (w 0x9d430b8d0b0c5e 0x99c46f80cd0c52 0x56c2cc88448533 0xbec5dd86528537) (w 0x11ec57d829b066e 0x95c06683a911b6 0x2bea12bc26711be 0xea406688db1792))))) (q (q (q (q (w 0x185c20580d510fa 0x35614c826704ae 0x217c0238d67052d 0xc4685887d02fa) (w 0x354195855919de 0x33414c834d10ae 0x13bc46e40d58ffa 0xf6c04b8c891a66)) (q (w 0x276c0ad87b10f16 0x35409c814902a2 0x211446f42578c52 0x219a133c629012e) (w 0x99c46d86350616 0x198c230860284cf 0x56c3c583db04be 0xa5e13b88a90272))) (q (q (w 0x1d7c1ed813f184d 0x180c2ca877f0f16 0xa5c0b280fb105a 0x1417580e10fa6) (w 0x9dc454842708ca 0x16d42f942979ab2 0x8d41ef85e50cc6 0xafc39c86ed0aa2)) (q (w 0x39341c242998e66 0x14840f5429b8ada 0x2d8c36d85251986 0x128469980a505b2) (w 0x23641ef829909be 0x56c496878b0536 0x20b430181390292 0xa5c03082d101f6)))) (q (q (q (w 0x185c1c8842708ca 0xcdc21684090c26 0x133c1d441eb8c52 0x7ac46781f1125a) (w 0x99c19b839101aa 0x1644010851683d7 0x233c1ec895501f6 0x14c446c85b704ae)) (q (w 0x237c45488dd0d72 0x2bec50682b911a6 0x5c04b83d71912 0x10b430981eb11b6) (w 0x99c213833708ca 0x18fc43341eb8c52 0x5c46981f104af 0x14ec72c426789a6))) (q (q (w 0x99e13388da852f 0x11ac29d85930ea9 0xe341fd82208533 0x38403a89450726) (w 0x53c00280030186 0x13b4064830a829f 0xa6e3fe84170b86 0x5c469809708fd)) (q (w 0x5440b242d191b6 0xc642bd8e2085d7 0x14cc14b8adf1152 0xbd646d801711a6) (w 0x268c17cc73b0a05 0x1acc18e853702e2 0x234c17a88d90112 0x1ec217ac8db002e)))))) (q (q (q (q (q (w 0xc2c02f82f505d6 0x39445e88dd11a2 0xb4430f835b0c3a 0x1ec2168c8db0536) (w 0xc2c07b80c305ea 0x39445e88dd11a2 0xa6c30f835b0c3a 0x94a07bc2d111b6)) (q (w 0x164c45e8c91018e 0x237c39e88d10532 0x322446e864b0d42 0x22a446c83d90a76) (w 0xb4407b89991082 0x99c467801711a6 0x5c469825711b6 0x82c09540f791b6))) (q (q (w 0x82e1ed8449063a 0x5c469889704ad 0x234c23f88db01ee 0x336207bc8db002e) (w 0x18d407b425392ea 0x99e128827484af 0xa6607b864305e5 0x544180829f0a01)) (q (w 0x1f9c25085610272 0x1ad452c828f1852 0x7c407b86a50ffa 0x3dc46c866305b2) (w 0x342a147c0f71ab2 0x2fbc0f5429b818e 0xe142ad856f080e 0x5f41bf834f0562)))) (q (q (q (w 0x7ae1958cef06b2 0xac63d382a510ed 0xdfc2ad81eb03a5 0x5f4203832b070a) (w 0x126a0e9ccef06b2 0x25fc37d41eb8742 0x1f742ef813d0952 0x11c41528aa715da)) (q (w 0x246c47587bd05a3 0xf3412c856f1076 0x347c058840701ee 0x74c07e81eb1b16) (w 0xbae1ac8cef0812 0x60c61883a30b61 0x18a42fb899912f2 0x74c20486130656))) (q (q (w 0xbac063859e85e7 0xbcc677835902fa 0xbce1de800885d7 0x7ac211817d0b3d) (w 0x33bc204835901fa 0x8c42dd42f583a6 0x9642ad8662861f 0x966175840705ea)) (q (w 0xe041d183bd028d 0xcac314857312f2 0xd640be84090c26 0xbca175c1d319de) (w 0x184c1c085830a5e 0xe8c0c8826485e7 0x183c314814703ae 0x31642f241918812))))) (q (q (q (q (w 0x50411a85b7094e 0x245448087970f7a 0x99607b883b11d6 0xbd648e896d1455) (w 0xefc33189010c6e 0x15b42ad81910782 0x96432f82f30ade 0x74c0be84070656)) (q (w 0xbac677840906b2 0x124c13282f48323 0x7aa12cc4650cbe 0x9661e682590b92) (w 0x156c12c863301a9 0xef41df83810a62 0x51c1f183c107ca 0x156406683a10336))) (q (q (w 0x74c07e82eb0322 0x185c204840702fa 0x356677832b06b2 0x120c6408bd50295) (w 0x15c3f9832b106e 0x3541718cef0b12 0x156c68a40fd8c52 0x5f60738662828f)) (q (w 0x6462b980470701 0x162402b814702f9 0x35431482e319de 0x15c0c8417d8656) (w 0x18a41718cef0b12 0x16220c8c32b01aa 0x18a41718cef008e 0xb4448d404781aa)))) (q (q (q (w 0x1ef447583cd03ae 0xa7c5f6419b9076 0x1b6415f830f00da 0x316c39c87330b22) (w 0x8d448584a909be 0x2a9c3ee406d8282 0x1e5c132891d00da 0x66c1d983e50fee)) (q (w 0x245448087bd1076 0xe04298856f11d6 0x11ec08483cd008e 0x51c2328d0b0162) (w 0x39c0be80f700ae 0xb8c677858901fa 0x35414d87f30c52 0x2fba023c1910656))) (q (q (w 0x3dc02383850ade 0x15c0a380e702fa 0xb8c1958cef0b12 0xc4a023c0d50c52) (w 0x1b61c2837d00ae 0xc5c1c080670c35 0x33bc1ac83131386 0x354171832b08f6)) (q (w 0x3f6023856d0c52 0xd4c2f18c87008d 0x3f402b81470702 0x3f6023832b0ada) (w 0x51c1c083530cc5 0x3f4023856d00ae 0x19c30340fd8656 0xe5c18b83810936)))))))) (q (q (q (q (q (q (w 0xe841fa80fd0626 0xb8c023856d00da 0x35423d829b0fe6 0xcac314835919de) (w 0x1b63528c6e808f 0x206acda7071d 0xf641ea4001806a 0x3f60c78672806b)) (q (w 0x51e1b983b10695 0x17120bec59b0831 0x3024262844107da 0xd446118c7b0a5a) (w 0x330446d418f8ac2 0x190407b4191916e 0x9c20cdc6350172 0x16a40a541d3830a))) (q (q (w 0x14dc17c872284b3 0x2132ccd9063a 0x61b783670032 0x219200cca5d0bad) (w 0x21743df429b98a2 0x2adc43242d18a16 0xbce0a0888c85d7 0x66e0cd85f910cd)) (q (w 0x198a17ac03706d5 0x2e1a17cc7fd022a 0x189416d81d7089a 0xa3c32185dd05f2) (w 0x233c20e87b085b7 0x19143ab8975117a 0x15440cd82db1246 0x46217cc28b051e)))) (q (q (q (w 0xa2c4f58db30c46 0x25d445e82f917c2 0xb6c49186450eae 0xa2c14785510336) (w 0xbe612b88668337 0x2d43d88151199e 0x66e16d88bd0336 0x9dc4918d8b09ad)) (q (w 0xbe607082f885b7 0x23ca187ccc70889 0x10d43fb82fb15ee 0x7b413b82db090e) (w 0x139c46e8471061e 0x93418582ef0192 0xa6446880f70ffa 0x5443d8815f0fa6))) (q (q (w 0x276c5c3815b0f16 0x237c14782f90c86 0x34c3d841ed81ee 0x34e1088471117a) (w 0x35443b48ddb0bcd 0x34c12686630cc2 0xc2c46e80c90b26 0x150c43381f1199e)) (q (w 0x3dc3fe828f04ae 0x237c0f6829911a2 0x23aa069c0f70c5e 0x37418841ed8c6a) (w 0x21a20b6c45102da 0x1a7a14cc0e90c76 0xdfa16dc41b0a22 0x1a840ab42f99c9a))))) (q (q (q (q (w 0xa6447781ed0623 0x1c214cc0e910d2 0x3a468b41e383c6 0xa6614c80d28627) (w 0x12ec35384f70d19 0xc5c22d80d6862f 0x3ec00380210cba 0x32414c815f01d2)) (q (w 0x1ad459e40d781a6 0x270c25d88510672 0x162435d826f08b6 0x1fc2137c15f01ba) (w 0x3744e1826f0c5e 0xd34138426f88b6 0x106c42b82748533 0x9bc06e8884862f))) (q (q (w 0x2fb206bc0d301ae 0x9be42b84f10756 0xcae1d383a306fd 0x35a137c41b04dd) (w 0x5b206bc0d301ce 0x37409842898512 0xcce06e8930865b 0x218a14cc0c50531)) (q (w 0xd2e2a885550116 0x1fb40348083186d 0xf6c0a08a3880d3 0x11443c0850b0f4e) (w 0x8c02d8299053e 0xd3e227802108f2 0xd3c034832d10e5 0x2c12034c0e910c6)))) (q (q (q (w 0x21b2196c86314ee 0x39c034434f8c62 0x18406e886080d3 0x18d403480e900ae) (w 0x34a034c0d701a6 0xacc0c5435381d2 0x21cc0c7834e8317 0x18bc3c08879061e)) (q (w 0x2194435815b0896 0x3242c280310a72 0x11c406e80e70f0a 0x38c22b87a70f92) (w 0x35c06983530c6a 0xc2c436403180d2 0x1e120c7c6350c62 0x18d407380bb0192))) (q (q (w 0x3a4432430f81a6 0x1a34116887886af 0x218c32e87c9089e 0x3a4017819705da) (w 0x114407381b902da 0x304c41a84530272 0x101c22b80e301f6 0x134c1ab841f0b1e)) (q (w 0x6d20b6c6350cbe 0xf6443941b59546 0x295a116c0e910c6 0xa7c07480e7066a) (w 0x138c51c893f10e6 0x112c11680fb0272 0x289a116c0e908d6 0xf6c027832d0bd6)))))) (q (q (q (q (q (w 0x214404181390f02 0x3a4431886d045a 0x11ac2258d0f0c62 0x1c431a834b02da) (w 0x5b40748b7282db 0x1a4018830f0c6a 0x30da018c0d701a6 0x2ec3e7406986a6)) (q (w 0x1ac4153416d8192 0x2ec1288316845b 0x33407381b8854f 0x2ac4116867e8373) (w 0xc3e0c587f4845b 0x81470c8bb30672 0x144434d84f104de 0x215c55881b900d2))) (q (q (w 0x34c01880c10836 0x3712018c0d709a6 0x1a605685ed01ea 0x196414e80a90f9d) (w 0x24ac17f898b049e 0x54414c81d302fe 0x2a605680c5069a 0x37407381650b11)) (q (w 0x131c0d38a5a82cb 0x5b40b242058942 0x18d420c886482cb 0x138c397897502db) (w 0x28e218bc921036a 0x295a196c139053e 0xcb42af893f0c6a 0x6d427183170162)))) (q (q (q (w 0x9c218bc1391242 0xce4176817f01ea 0x335c34542ed82ca 0x197442982fb05ee) (w 0x39c2c4818503a6 0x37403382ed01ea 0x142c0b2815b062e 0x2b403480c10152)) (q (w 0x1a607484d30016 0x17640c289ab18bd 0x19c2bc850f13ba 0x812054c36101ba) (w 0x5965dc850b053e 0x5fc04185970de6 0x24842fa80c102d2 0x134c00580690152))) (q (q (w 0x27742b1818e830b 0xc40698069030a 0x37444c418581ae 0xc4074818500aa) (w 0x165c0b2418581a6 0x3240c581d30106 0x2a44908185000e 0x34c03485f50182)) (q (w 0x35c26980310016 0xd340a884ea8063 0x134c35e82d1018a 0x31403e406988ca) (w 0x3160e987ce80fb 0x15f20b2c2a710ae 0x5fc22c81db035e 0x61602a80ad1932))))) (w 0x215c11680f50189 0xc5854e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67963434172371949241304661630266810386),(4,119860593524869),(5,123159597883444),(7,119860593524871),(9,119860593524883),(10,131955825025076),(11,2040039),(12,34439475933265725722422002384165080676787466928176),(13,9150125539249365631007),(15,123709488275657),(19,125355601207437),(22,74962403795589515633950772),(24,140195853418548),(25,15099961385),(26,871547570758171732195859406921),(29,8560329705973458960519),(30,2535563669436711720926666868187157),(32,113260906135695),(35,15369674953),(36,1148550411634647175),(41,1148557009375174818),(44,8560329705973928763527),(46,923348437818286213),(52,628949711434274942312010981428),(54,1148555360107741359),(55,8322211925),(56,1376296),(57,117661166936136),(60,17047683159),(62,76473413518665513377701940),(63,1121499673254854708),(64,562998337637621789),(65,1148550407003447348),(66,1153061706769506511),(67,309515538334565630801816657949),(68,16711024712),(69,824225259779063860),(70,4612100397977322422332),(72,1153054006630932637),(73,130869171668525777130995720),(75,17114800372),(78,309519165702428385735371628561),(81,1013427578130604118),(82,1148555359906676897),(83,140204444623077),(84,8892299034009611345972),(85,8523427206779434082451),(86,1966243),(87,1153061708313092311),(92,16980386007),(93,10000425012),(95,257520848090864494397089906696),(96,16912449588),(98,9335133483418592288820),(100,10000310324),(102,14295408692),(103,42374172997492432512010533628317179956),(105,14362001460),(106,77078171598917448884289656),(107,6443155508),(108,77380587606847829990662357),(117,136903425581140),(118,8043739796118229385349),(120,106390158035981836895903773),(123,14362280022),(126,125906698936372),(127,77380661380303427791585442),(128,9408960977264052535441),(130,8080516178032094101661),(132,67),(133,136354877866071),(134,995397782834733202),(138,1148557008704086178),(139,1148544913002610895),(140,125358687854692),(141,1878069771674361916),(142,2292184663456931934276724996833312),(144,8117288054694178087052),(147,5111736740246292567467504516530332),(149,812120101089506725772176728081),(150,1085494519158989007),(151,12617996333166656823303),(152,80273342496881),(153,2576145825246059559571180382060575),(154,113262516625542),(155,9445881521095975510191),(161,262460819450183661710485979152),(162,111225787599515054718165033),(163,39216952221852180765612690868226244748),(165,131956026753228),(166,77380550627775895078961308),(167,4868332968512300352789636749262981),(171,17181909044),(172,139103590490275),(176,1711436583582212125),(177,15089819494550180372486),(178,9335133483416444633140),(179,626471413245770012429454573768),(181,139650258681942),(182,102766516906452391509557268),(183,77380550627781392973029577),(185,11363757330148387823657),(186,9445557213542279782545),(190,983027153281856454813194559494),(191,95119098552372),(194,41210936212198379602802401190347857972),(195,125905424130100),(197,11610923060),(198,125905692565556),(200,846825948168123464490605592664),(201,1026915284316102709),(202,37782510954695860020707388),(203,141300465705012),(204,309519165776233357734605922340),(205,77078356016770753403199529),(208,1080987620459790493),(209,262474118076966323544475885574),(210,9445881507353758081184),(211,711654512695975969),(213,614091105789558053395126747208),(216,9445881522747994726607),(217,604186074244249553108496318605),(218,1080973871396167761),(219,819750800968704134),(220,118211795714100),(221,569507430690105025281710424198),(223,31435650374695259461984264),(224,9445746396066402181280),(225,1080973869852729385),(226,140202833797325),(228,4612194980717128228937),(232,631419243840446821342454792354),(233,846769648611401780),(234,1139542661952815261),(235,1139542661952872654),(236,17047412857),(238,1139537714687057972),(241,1044931881580167208),(242,1783483730447679532),(245,9298167940976811319452),(246,136354475016247),(248,117660025880662),(250,1153061707239350462),(251,102266259734690),(252,905324141154115670),(253,15385147558008480768045),(254,9408956492909435781240),(255,140202833854684),(257,9445881522746920943823),(259,3407699859590086617596699508809757),(261,257522057127387094765193732113),(263,1148521271354851488),(264,7895769480027804713045),(266,1711436585461522509),(270,1035927981732978822),(271,76170148956014583069737013),(272,515045321926098099812703469702),(273,1139543212245262498),(275,9408879931166014693577),(276,633902378470266644921249882325),(277,954851092402855989),(281,72846304058987637320040653),(285,1148544363515273416),(294,12282388532),(295,12550823988),(296,12013690932),(297,126034243374027727887212564),(299,14362001463),(300,9335133495515099644110),(303,299612925157454736733382311968),(306,255046177048816334215395442708),(307,1098981673104728116),(308,9408924972660920287408),(309,138552828133500),(310,103915862663220),(311,140204712763444),(312,103365100077108),(313,9408884439714182652111),(314,1098981675118002228),(315,963880279541031001),(316,116556286443604),(317,1607853794032132188),(320,959381633353982085),(321,8855477605105967636676),(323,1080987620258488521),(324,968391027068026932),(327,140202094755926),(328,122060220809351),(329,1139547059529613432),(330,5172638446580073990614477824032916),(331,309519165776233371479642120221),(332,11007139892),(333,9298113876332685008950),(339,16979746868),(340,36573843421024009725747256),(341,1153061703682113693),(342,9335137994714801209506),(343,77078171648469690242531448),(344,9297978754047796494389),(345,12684992564),(346,631425591623544188307430932628),(347,11400556267444791484452),(348,16712081637),(351,3481969),(352,8892344071105665376389),(353,34155954870289455863037983),(354,9298010295745312423989),(355,9445881515601102069975),(358,136904298537032),(359,77380661398322226495414472),(360,1135023664799686749),(362,123709420920918),(363,77380661398322226696741064),(365,9408979013652794474548),(368,9408681751339047633058),(369,1098995421161267333),(370,12806807952382636445074454378809441187420969531061308531925009),(371,1117015866312695895),(372,139654688473160),(373,7822239228153448603702),(375,140200014569524),(376,1148555360108077278),(377,309514329519480530407497375761),(378,812120101089475197824059637767),(380,72845824317529935047622789),(382,20771479613851007288923743741341335581),(389,12282003542),(390,262470492295739760873408970758),(391,131955825156148),(392,17114800180),(393,123159731708000),(394,9187433422340620279880),(397,9408852890872995545140),(399,126459139055716),(401,124807187562548),(404,1080985420899664029),(405,1067465825119158408),(408,1153061707440677054),(409,1144032511845761079),(412,140200551743609),(413,126456052047974),(414,37782916774039038573445140),(416,1153058409912271016),(420,54504960150234700260387877024921362500),(422,12684861492),(423,126456051998774),(426,117111747322013),(427,118211727753270),(430,1035941177416278150),(431,77380144821912175702892706),(433,6003850756274581760990178428919846),(436,9150634525732254580777),(440,7637744768020833730696),(442,1035908187637710903),(443,547233879157993619320214716549),(444,14056855885013754445856),(445,106389641527148872808505361),(449,1044949476249747589),(451,15053020595190753755202),(458,1148541613930635424),(460,2150098843603716459575852614696964),(461,126456051998822),(462,125906363392052),(463,990909030037299348),(468,17047404665),(471,77380661420846272885686447),(474,1153024871183458464),(475,13577312602189103489072),(476,122060220711091),(477,140204712902815),(483,123709353992325),(485,9408979025751919280290),(491,16711983305),(494,1148557008570015906),(508,1148555360644817055),(510,1711436585125765173),(512,8855446084306689687696),(513,1080987069898621072),(514,1144037465621446814),(519,76775645059170552631640265),(520,139104395952301),(522,140202833797327),(523,16712114228),(525,16980549684),(527,16443416628),(528,16443547700),(532,120960574849172),(536,9445881522748330311893),(539,134698496884788),(546,106389641527147773028458513),(547,1148550411634614491),(550,140204712779959),(552,118211795779636),(554,37783101282012172315336733),(559,1121496923536261172),(563,9371765713849691840553),(564,38093241262727706014243065101012853215571116204073),(569,8412535007723143995433),(572,103363288014900),(579,117110606282804),(582,1098976176351780916),(588,1135030266232471708),(591,1144037465621373086),(597,106389051208817216626221087),(603,37782510954694208404062237),(607,1031422181135917108),(608,77078356169914583492591688),(614,1148557009375387855),(616,29964084399560091706594281572719591840813959946248),(618,1135011021691519029),(626,64986477986650878703484980),(628,37782510954696409776521276),(630,1098981675453546548),(631,37782510954689810357551133),(632,140204712886324),(634,37782916828106975731023932),(643,107599010140684363212816420),(644,1391681010038906909),(646,1040455223410835663),(648,1148557009374953524),(649,1044961020786016365),(650,95117487751301),(652,104465886666804),(655,9408924963310440538269),(657,1098995421160743045),(661,990895282651799685),(662,9408924972109151125670),(690,1121499673254731828),(691,9445881487009906950265),(693,136901479899188),(696,9445818456958840709280),(698,631424684523076357346922070173),(703,139104395829405),(708,131951194325124),(709,120960574365829),(710,15385039471619571621961),(714,963850594338021462),(716,87970662096948),(717,14647097636781151133702),(720,140202833797328),(722,824246702672322673),(726,1135039063399366828),(727,9408979022454189777058),(728,1135039063399170220),(734,1026941672595103796),(735,311994441502579288907440308268),(738,8560329699926614810791),(743,257522055762161382530610438152),(744,9335169516062693638264),(745,1085481869137510536),(746,139652406165558),(747,513188183530213699380055531128780455804976),(748,8449514102203681407028),(751,1116992766971650089),(753,136354878636152),(756,37783396483985286678093865),(759,1085491219550281888),(760,1148550411768438946),(765,77380661434362020106969276),(766,5192923329041194570895913798467746),(780,1117018613951168564),(784,16712007732),(789,73752887513523093794488372),(790,136905372278836),(803,544758000333995134207485255828),(804,138552894521398),(806,136902687924276),(813,959377232287113268),(814,137999716352052),(817,15436791929),(821,309519165776233357734404456468),(822,139654889922684),(825,103365099954228),(829,8855283925029934497844),(831,1080982121559097396),(839,1153061704151875741),(843,77078356138423477673304226),(844,9187564020682030579764),(846,1153061708783010014),(852,8560325178182428033160),(858,1148550411634589886),(864,1787965337157812228),(869,3547445),(872,3514641),(873,3547409),(874,139654621479032),(876,3547421),(880,9445854488501685108808),(884,3481897),(886,3547433),(890,1148557009375371469),(891,37782510954694208873799697),(901,2810185),(904,3481929),(905,3514697),(907,117661972242516),(908,262470492037476332793191841836),(909,1026900988382969956),(911,140754200338601),(912,37783101282031965873807433),(922,3514721),(925,3481957),(926,16711983273),(931,1040455223679312073),(936,1148541614937563349),(940,3449209),(952,9408924972109419585698),(956,623995532539951397781544075397),(959,13872496527367905673257),(961,1040457422434017446),(962,968354193227153462),(974,1022438075987951764),(978,77078245336349749439611014),(993,1116972980930379863),(995,8560329705973458854023),(998,703187724824897537175839735820),(999,131955824935044),(1004,140204712902839),(1011,1148557009375518910),(1012,1148541614467727495),(1015,4612082381927599218717),(1018,16107888772),(1021,138553901899900),(1030,111225344855152483302187025),(1031,140202833830071),(1032,34155954870293305093595168),(1033,732891031327367257607949852680),(1037,631423172849414610433667858594),(1038,633902378470284644474674446456),(1043,138553901179004),(1059,1153054008040243357),(1064,1148550407003570228),(1065,103915527094324),(1066,125906632122420),(1067,16980090932),(1079,7181353014),(1080,1148550411634647238),(1086,963850593599782998),(1087,11363757331797856657444),(1088,1035908187637710950),(1093,1035953266741813289),(1094,309514329519480530407497400349),(1099,140204444147880),(1106,11363649243757330898964),(1112,16107044936),(1113,9445876949321391718428),(1122,9408979013656820613174),(1139,1148550411634647206),(1151,131955757621360),(1155,36573585135077929961906205),(1156,131953677353092),(1158,250091696476507745731731595284),(1161,309519165997544756919495245870),(1173,140200551743650),(1175,140202833838288),(1181,3416445),(1182,140204713033918),(1183,194072191795292),(1184,37782916796577930048897056),(1188,1148555358832672879),(1190,1148550412103983266),(1193,1661896989560578108),(1200,1148557009375502524),(1206,141295700902008),(1207,9445881521099398504638),(1208,140754200109225),(1209,9445552686847001804840),(1210,3416405),(1217,812120101421584147895967621137),(1221,102266461036706),(1230,9445872508951536042172),(1231,139104663568468),(1239,140754602557599),(1240,255046175978743031858834210824),(1243,139654620708951),(1244,1148557008569884834),(1246,1044947826982305928),(1248,3416373),(1249,1116972980930379896),(1250,1153060607593439420),(1257,1139543209158131872),(1258,240188176162224716727684694036),(1263,1085495618804056136),(1265,126456051843159),(1269,1148557009576755357),(1275,2150128559605231334346751075393563),(1279,3121509),(1285,87971467427973),(1289,1116982327584538756),(1292,11363649245956555579433),(1293,1157562007659987028),(1296,4612122898381125484573),(1297,3449161),(1300,2109610787560398836092710112460808),(1302,139653412601943),(1306,229256563753020),(1312,9335151509363181977757),(1315,1711436585461653596),(1316,732891939054749636707565772838),(1319,309517654397557393561750044704),(1321,9445818433865673605277),(1322,29319919509904114892136477),(1323,8855464076159572877366),(1324,9408924972660920082594),(1325,37782510954696409776357408),(1326,1148555905367113890),(1329,106389641527148872540086289),(1333,4612100382582213353492),(1336,208919893876828),(1339,8412616117598292582454),(1342,9445746392767196111008),(1344,87971467501701),(1345,92919471251589),(1346,812122821504678280811744927761),(1349,812122821762973238486863757380),(1350,4612172457770585071636),(1352,14610298737421724516418),(1355,2292184663456931943283924251574304),(1357,812122821652252239999162458182),(1359,1117012568181407864),(1360,139100905914530),(1363,136350113235064),(1367,1126003273486491802),(1373,8560320698775009263749),(1374,732891031327367257607480066056),(1377,1098996520874180756),(1378,849261022683239689058718654472),(1381,37782658488106155097006109),(1382,7674566190327676371077),(1383,139102651064477),(1389,37782326446705681700921373),(1390,562996686424023069),(1392,4612077878329112698909),(1393,9445818464106941358256),(1398,136351723847800),(1408,1116979029250982008),(1411,16712106209),(1415,103915527094429),(1420,6715317451105015078933),(1421,1950091627758788644),(1424,37783101282014371540017193),(1428,77380144857964065217847501),(1433,594282856124500891624589729940),(1435,5192923328738667914020240177209492),(1439,1116972980930379831),(1441,3449189),(1442,1153061709319626942),(1443,1884323),(1445,9445818456958974943392),(1449,9445746396066401747101),(1450,9371972920119111884869),(1451,110511657296005),(1457,140200014921894),(1463,136351656697976),(1464,139654621216888),(1467,1035937873579024425),(1470,139654620708919),(1471,136353804181624),(1472,126457259556919),(1473,77380661366797577248817318),(1474,136351656640599),(1475,16644751542),(1476,139654621610104),(1479,1153060606586691772),(1480,42540427933790804778730348264128422098),(1481,16644489303),(1482,136351656640615),(1483,136354878374008),(1489,136353804124215),(1490,57126357171771942881370153),(1493,604183655986723406334272274580),(1494,1878060425221546020),(1495,812122821762973238486863740936),(1500,1148550411030200482),(1501,10738630791),(1503,1116994974048518160),(1504,1117010913141375006),(1505,1117018059497611305),(1506,105011816611870),(1507,1878051628054650900),(1510,5192928284428571947153069450952824),(1511,140204712845471),(1512,1026918033095172228),(1519,140204712902846),(1522,1071983720276877513),(1523,15385147569556574478372),(1527,16644882519),(1528,1040453574143418569),(1530,1148557009375445182),(1536,141295700902000),(1541,8228216230858358964254),(1549,132503634845858),(1550,30528513220555479965835284),(1554,9335169515514481582200),(1556,1148550411634221218),(1560,9150670547930928717944),(1563,17047142521),(1569,139652406214782),(1570,111225787599528250737033264),(1578,15385147560759407583300),(1585,111225344864159682557190192),(1593,37783101282034714451451940),(1594,15053002578593220976646),(1597,140202431144134),(1601,119859250970779),(1604,2072825),(1608,314474553079800153585719410768),(1611,1008926177124515936),(1612,846773498512949407),(1616,140203907219615),(1623,9408884439714383716527),(1631,77078245493992227595428002),(1637,140204712829085),(1639,140204712583328),(1641,139653413257342),(1644,102762421346446116274118676),(1645,13134590746619634556964),(1646,9445818456959444656288),(1649,1098999269653364869),(1660,9408884439714182586569),(1662,9445881521099398504670),(1666,11363577188362517651485),(1675,123157517115488),(1676,1098995421161300116),(1681,140752589652176),(1683,17114800341),(1686,140752589668560),(1688,981897982156128310),(1695,309517654397539374763851644957),(1699,100617260753065),(1702,138550679928953),(1703,37782510954694208873816093),(1704,127005875388591),(1705,9408924972111030313161),(1708,14362787961),(1710,140754200338633),(1713,136354475016279),(1716,136350247354464),(1718,12544348973408136634388),(1720,136354475982944),(1722,15436529751),(1725,123159664599136),(1727,9150666049822886010953),(1728,16712081577),(1733,120960574890117),(1743,123709353427077),(1744,10738622600),(1747,9408956494009484279928),(1751,725132322269470741),(1757,117108726890629),(1760,9408979022453518598306),(1765,59243416400319521383055493),(1777,105015642783906),(1781,9335169515514951745656),(1785,824248351939559476),(1790,126456052047926),(1792,855787295105851537),(1793,17114800307),(1798,1157562008867946598),(1801,1153018273308360861),(1808,70126184003803232857030790),(1815,1008928926440464542),(1816,633902378470284645024900022392),(1821,1144019320927789214),(1822,92362802389045),(1825,5192923328738667914020240177209365),(1826,8855337975369738035254),(1831,136354877866039),(1833,122060220833990),(1834,126035128889807458126962729),(1835,134705074331846),(1839,106389051208812818512216095),(1840,111225344864155832655675433),(1846,139652339015766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ac19181b30425 0x2b464c818502fe 0x76207ac8570836 0x272018c0d30062) (w 0x1a43de8797095a 0x56c3ee88f70182 0x3144588015123a 0x19fc03380e30bb2)) (q (w 0x134c00583610c9a 0xba445b4069815a 0x72464888c2813b 0x2c18f83d90b26) (w 0x1884298801709a6 0x286c0e488fa818b 0x134c0058157018a 0x23dc2248720818b))) (q (q (w 0x2c04e80c51192 0x35c018806909a6 0x38c3ed40c581a6 0x31543dd872f01e2) (w 0x2464224831d002a 0x245404488c711ea 0x2c01880d3018a 0x2dba062c0d709a6)) (q (w 0x108439e891d005a 0x3160698031018a 0x3d43ee813d0265 0x262c14c85890f7a) (w 0x21540c380fd1202 0xa9c42b80ad03ba 0x134c00588c90892 0x3c648a88b707b2)))) (q (q (q (w 0x1f7406480df0b11 0x1cbc26c84ad02ca 0x21d407888f70b1a 0x22dc016844907b2) (w 0xa9c464891d122a 0x31406084371912 0xc403484d30016 0x1f2016c0d301ae)) (q (w 0x232423687bd02a2 0x1194269800b1912 0x1a400a82d080d3 0x2c01880d3005a) (w 0x6a016c0d709a6 0x18ec5e040698c76 0x134c00588c900d2 0x2a4316891d116e))) (q (q (w 0x2c01880d3005a 0x270a016c0d709a6 0x99a03ec0e701ba 0x3a45b740a98176) (w 0x37e01880d3018b 0x2472078c54d0415 0x1f3a06fc03101be 0x1adc0ad80dd0b32)) (q (w 0x1adc3fa40f582ae 0x10041bf413382ae 0x51a0b2c439093e 0x41c0b283b908c6) (w 0x93c2c085ad004e 0x19cc23c86110c2e 0x2d1c310856501fa 0x62c00280f5002e))))) (q (q (q (q (w 0x65c228849901c6 0x55c35b80151912 0x127c1ae83b8802b 0x9b428b85b10712) (w 0x19fc24685810c2a 0x65c071801505f6 0x1adc09980030316 0x32240ab8621082e)) (q (w 0x34c01680df002e 0x2e5a00ac0d709a6 0x37e188802d81d2 0xdfc48a83cd05c9) (w 0x3c445b81ab0656 0xbc038853111ee 0x149c25f88c90932 0x184415a865d0352))) (q (q (w 0x1a2c5c186050c1a 0x3ec0ad82fb0f2e 0x11c4159892b09a6 0x215c060834d0f7a) (w 0x205c42980df0b9a 0x1f740fe84c30942 0x3d60648311098e 0x100c52785910761)) (q (w 0x22dc428844907b6 0x3e43cb88c90932 0xa240308023003a 0x134c21c80f500b6) (w 0x3042388817053e 0x1f7409e81fd10ae 0xc441a687bd098e 0x76188807d0006)))) (q (q (q (w 0x181430882fb0919 0x2ee43fa86930d22 0x214c06f85cd003a 0xc4440b82b31256) (w 0x23dc0788070803b 0x5400e80d68047 0x8a00ec03101a6 0x302011c0fd03a6)) (q (w 0x37e232846b09e2 0x14445e6830f1255 0x19f4060843712da 0x1e5a07ac311102e) (w 0x2f9c0ad8749101a 0x3ec03885470b26 0x11e40e988f702e2 0x1f406480fd0ce6))) (q (q (w 0x7418880f5122a 0x34c06b8031002a 0x3e6188807c81eb 0x22dc261843905f1) (w 0x11e401780231772 0x37c13880f90316 0x20c3cb81b91192 0x270a011c311102e)) (q (w 0xc4401180c90176 0x5400e80f501ce 0x5606980d70062 0x13b45c3401d9726) (w 0x8e21080150866 0x2474017c2ef1709 0x2a44e180150c72 0x52018c0fd0842)))))) (q (q (q (q (q (w 0x91c64c408380f2 0x9c40b4817f0cf6 0x2a40118bd08153 0x52404182df05fe) (w 0x11e407d402384e2 0x9d2011c1490046 0x52054c6050c22 0x4f44a040d38c66)) (q (w 0x12a421e806f08d6 0x2d0c5e184fe81af 0x291c067876900e2 0x164c06b87bd170e) (w 0x108423587dd11ee 0x1fc13a88eb0046 0x5a418d81710866 0x5403785dd04e2))) (q (q (w 0x7dc09b8300819f 0x25c5c240d79256 0x54067860b049a 0x3042c982fc819f) (w 0x23dc5e183df046a 0x6343de879705b6 0x35c09c815102b6 0x1f74254824f076a)) (q (w 0x1c447580150046 0x2a470188c90016 0x9c40b4831b019e 0xb9c0ad865a8183) (w 0x1cbc1bd84dd0f2e 0x12a409e8471175a 0x1c45e188eb002a 0x35e47b85930016)))) (q (q (q (w 0x54408f810d0b79 0x5c401380d70f7a 0x2c01187dd04e2 0x2324060896d0062) (w 0x19f412782511c06 0x33c13881690636 0x1fc24388c88017 0x2e1a005c0cf0016)) (q (w 0x10cc60d830105b2 0xf2454f40278d4a 0x3fc3458e2f08ba 0x9c0f482d3053a) (w 0x1fc01189150d4a 0xc6c05480150866 0x2e005827102d2 0x25c005824d0039))) (q (q (w 0x2e069800b0c16 0x1e02011c63510c9 0x9e43487c9088a 0x2c00a807f00f1) (w 0x3ec01085888063 0x9346ba40219776 0x2c0418031002e 0x5c6ba400b802a)) (q (w 0x1e3200ec01d002a 0x69c3ea87b30276 0x1fe02388f68063 0x82041c56b0d31) (w 0x378c22f80830ad6 0x86005801d0566 0x37cc4298d5117dd 0x2c00a801d049a))))) (q (q (q (q (w 0x746f980050042 0x18ac20b8aec800b 0x1600e824d000a 0x2422010c6190039) (w 0xe7401085190106 0xacc6f98de3000a 0x214c6a3801d0016 0x74126800b1be6)) (q (w 0x18f400a400581a6 0x7602a80708017 0x2ec064802f1385 0x1e400a80050c66) (w 0xc445164005802a 0x2c0028017002a 0x35d2005cae1000b 0x1edc15581510aea))) (q (q (w 0x5c5a386a10016 0x5452989e2802b 0x2d1c00587b702a2 0x35d2005c0170d42) (w 0x5c00586e1112e 0x1ed2005c63d0d42 0x5c5a3871f0556 0x18f451640158d42)) (q (w 0x2e0058021802e 0x190c33e83150139 0x5c5c0402f8826 0x5c413d8cda80ab) (w 0x23ec354846b0b26 0x19c3508e0d11de 0x1cf400b857b12e2 0x38f4166802f00aa)))) (q (q (q (w 0x15613e8089000a 0x22ec35082ab043d 0x197c2098017168e 0x20e0178055000a) (w 0x2d5c0738da10b11 0x66415287c102a2 0x383447d86a902e2 0x15ec4b880670d42)) (q (w 0x1439e802f0106 0x190c00580f7002e 0x15413e80890bba 0x5445ab87f4805f) (w 0x1edc22a88f08107 0x141eb80830c7e 0x190c00580f7002e 0x1a841a040838bba))) (q (q (w 0x2242ee80831176 0x18ec017807100aa 0x1562848d04805f 0x5e415280b50cd5) (w 0x25cc3d38d5d10d6 0x14074886d10c6 0x3dc350802f0112 0x20e00b86430016)) (q (w 0xd040738b570261 0x1a8406e80830556 0x2c07b8017168e 0x20e04485dd0c86) (w 0x5c04ec0e91bf9 0x3dc01780830baa 0x218a041c6430016 0x12b427740a981d2))))))) (q (q (q (q (q (q (w 0x30607480f68177 0x25ca064c6430016 0x19ac43c81790d42 0x21ac1588b190c6e) (w 0x2a41eb80c910da 0x224017808302a2 0x3dc32f8017000a 0x1ed2017c6430016)) (q (w 0x1e6a041c78f05e6 0x187404b87c105e6 0x541a040838106 0x3a466980158d42) (w 0x7241ec8083021e 0x3dc00b80050bba 0x11241b086430016 0x3c447d4083805e))) (q (q (w 0x24646c082b900e2 0x1fba044c46b005e 0x4ac18e87b508e6 0xc426d87311446) (w 0x36043478071112e 0x134c5a380050be2 0x18741ed846b0892 0x18141fc864f0a62)) (q (w 0x1a8404b82cf0942 0x190c00580f7002e 0x94a018c02f06c2 0x136c3dd872f016a) (w 0xd0447a813f0556 0xfe425080310fb6 0x25c302861d059e 0x141ed80890d42)))) (q (q (q (w 0x2c07b8017168e 0xbc22483610c86 0x1dd2018c08308d6 0xc743c0868f040e) (w 0x1e3c03888970be2 0x1adc0538d810c9e 0xc43c887950f36 0x5c5a380050106)) (q (w 0x18fc3db4031805e 0x92444b868f0f4e 0x1a8400b8b471b02 0xd0415587ba8107) (w 0x5c5a386a10106 0x22ca041c02f06c2 0x241448c86b70c7e 0x310a041c0170106))) (q (q (w 0x72400a87c11502 0x2c07b80830bba 0x56c01783610c86 0x1cf471e40158062) (w 0x2b7409e87c90fae 0x11240e483d9111a 0x6ea044c0e901c6 0xd0430284d5197e)) (q (w 0x246435080970202 0x16c07d802b0112 0x2d1c07480dd0b12 0xbc1b0865f002e) (w 0x104c00a810f0456 0x2c07b803102b6 0x992015c0050c86 0x22638d888102f2))))) (q (q (q (q (w 0x14542e983c30269 0x83404480a780b6 0x135414680dd03ee 0x9240388309060e) (w 0xac35b8d810572 0x5408780b50456 0x14235803102b6 0x197c2098017168e)) (q (w 0xbc321800b01ee 0x29c1ba8784802b 0x8ac06e81f7041a 0xc1c08784d5051a) (w 0x1adc12480830612 0x5c5a380050bba 0x2c07b865f0826 0x23a015c15b0c86))) (q (q (w 0x90428a809f0786 0xc602d815b03ce 0x20e35c86a111dd 0xa5c3e08a831885) (w 0x23bc48c88fb02be 0x187400b8005120a 0x5404183410c96 0xd84321800b01ee)) (q (w 0xa5c4744089805e 0xaac47187b311c2 0x141a0808905ae 0xbc1b08017168e) (w 0x54041864b0c3a 0x226321800b01ee 0x1a3c18e80870f65 0x2d1c16b85f111c2)))) (q (q (q (w 0x193c0178361000a 0x2246c080710c3a 0x54041864b002e 0x21e321800b01ee) (w 0x21e40bc804f1361 0x23ec5aa84670f36 0x1c40748087120a 0x18740448d810056)) (q (w 0x5c00a80830c96 0x190c00580f7000a 0x348a00ac02f06c2 0x21a2015c48b07e2) (w 0x3a4439402f81d2 0x21e074886c8107 0x3dc00b863b0139 0x2e00a86430016))) (q (q (w 0x1fea00ac017104d 0x2c03780f71912 0x19b2005c643002e 0x322400588cb1a4e) (w 0x25c00a891e8113 0x56044826b0c3e 0x52044cb910ce1 0x3ac13c40159912)) (q (w 0x3da005c6430016 0x27632180e90c72 0xcea053c4a70181 0x27600b8637013a) (w 0x2c30f80970041 0xa9423886688043 0x101c2918c428153 0x544093849a8183)))))) (q (q (q (q (q (w 0xb8c67180fb1a32 0x2c1c00a865f0196 0x8407b80c1080e 0x187c04b809d0c86) (w 0x3dc62180170016 0x187c04b809d0042 0x1e12005c6430016 0x1c200ac0dd01ce)) (q (w 0x5c0f6402183be 0x9cc30682f0812f 0x25c434409d898a 0x5c6b1409781d2) (w 0xc1200bc097119e 0x2c02060c6a51256 0x33e00580c981ce 0x34e29d854f1201))) (q (q (w 0x34c206bc6510bf5 0x2cfa06fc4950902 0x3ae43e87850016 0x3ae075800b0f85) (w 0x95a07ac00b1425 0xfd414340f78c82 0x4600880f481f3 0xab207acdaf0009)) (q (w 0x7cc08240fd82b2 0x34606880ec81ff 0x362076c3890465 0x131411340d98c4a) (w 0x1b616e806c8203 0x59a082c15502e9 0x19441e541078c46 0x43e22181be821b)))) (q (q (q (w 0xc208fc5870b7d 0x152415440038006 0x49e03a83768063 0xd205fc4a5017d) (w 0x24ac0fa40358892 0x4c631282288257 0x1c2044c6250111 0x8fc0384133847a)) (q (w 0x4de0c08070826b 0x1c209dc23700e1 0x91c0384147848a 0x55e2ae807082ab) (w 0x1c20acc57300e1 0x15a403841678ac6 0x18e031807082d3 0x1c2033c06700e1))) (q (q (w 0x6a4038405f80be 0x5fe0d6807082eb 0x1c20c0c18300e1 0x76c03841838312) (w 0x1c60f08070830b 0x64a0c3c1bd036d 0x6f41254189837a 0x5960b284048317)) (q (w 0xd7a0c6c28b0009 0xa34162418f85b2 0x65e11281868327 0x72a0ccc6290a2d) (w 0x1c34372804d05ea 0x50408880948353 0x124c5f3891a8223 0x153423280f11192))))) (q (q (q (q (w 0x2cdc31d896c8283 0x1ef40a08c451236 0x1d4c45280b10222 0x1bb414f89c10da2) (w 0x204c2e786e50dd6 0x13c14285dd046a 0x15340bc84fb07b6 0x5061e98e5e8223)) (q (w 0x367a0d5c17f16c5 0x39407541ad80be 0xe407541af9b42 0x1e740cc41b3835e) (w 0x6bc00e80ea8333 0x6120dbc1ad01b6 0x2f40754137826e 0x1641c180ea830b))) (q (q (w 0x156c27c840f0782 0x1d5a02cc35117ca 0x5c47141b99caa 0x1a6c09841bb8c62) (w 0x2c31888ea8263 0x35c200bc01711c6 0x60c55d41bd8016 0xdfa0dfc15709f2)) (q (w 0xcdc56141c983d6 0x16606e805883a7 0x820d7cdbb035d 0xa010c1e3043a) (w 0x17c09b400380ee 0x95440d80eb0266 0x5fc30586150c2e 0x1e9203bc1ab01ca)))) (q (q (q (w 0x18540e8852902d2 0x79c0f785cd0c22 0x1dc0d580e502fe 0x130c64b407785b2) (w 0x6c4311810d01ae 0x333a09bc801022a 0x22fc1458c1d01ea 0x35c30586250356)) (q (w 0x1f642618c9704de 0x238440081150362 0x258207acd7b026e 0x34008413780a6) (w 0x11b44864007800e 0x36225828b016a 0x2312008c053031d 0x18cc147417f8c6a))) (q (q (w 0x6ae16f86b4831f 0x2162e380850c01 0x17f44ce80fd020d 0x3f611185570b3a) (w 0x10c2041c6350105 0x4340eb84c304b2 0x4c075410787ba 0x2ca2004c009001e)) (q (w 0xb7c001400f8aae 0x52c1ff83310256 0x10542d081c50fea 0x52a009c4bb015a) (w 0x36c1ca81b3078e 0xc22095c80f02be 0x8ec00441d182be 0x76e0e281d9882a)))))))) (q (q (q (q (q (q (q (w 0x220eec6570011 0x5541348ae307ce 0x77e2e0844702ce 0x34120f0c5a70bfd) (w 0x15c400441e7854a 0xf9c23b800883d3 0x57c696857109e6 0x6de0af81b683d7)) (q (w 0x7065a581c103d1 0x2d2c5a9802b0011 0x11dc07c402b82be 0x220f4cd2d09e6) (w 0x29f40f484bd096a 0x7402f80ea83d3 0xdc40208098803b 0x4d40f180710412))) (q (q (w 0x28d43a4404180c6 0x26618c8c5480e3 0x159a09ac3cf0955 0xaf40a881e38266) (w 0x21a0f6c69b0d1e 0x62043c6350c62 0xbfc11781330276 0x23b400888688033)) (q (w 0x29744a441ef8d4a 0x8bc099813b18c6 0x54450541f385fe 0x816043866283eb) (w 0x3aa103c44b002d 0x18c41cd420981ba 0xb1c06b80088417 0x2b434d83dd0c46)))) (q (q (q (w 0x8360a38e00815b 0x24ec3198211148d 0x84e1978e208423 0x3aa051c6330145) (w 0x36c07280e90426 0x52a109c15900ce 0x19c63d8101137a 0x2320a5c35102d2)) (q (w 0x197c4348a770536 0x1f2409e89d4811b 0x2f3c58c87a705d6 0x29dc43b83d903da) (w 0x5a6003887310c6 0x16d4117813d0239 0xc043d382eb0f92 0x2f3c4dc8115127a))) (q (q (w 0x5a41ec869b03da 0x21cc4318e4510ee 0x3a41038205000e 0x23b434d80f4823b) (w 0x81408e88ab10d2 0xc412d8c7281eb 0x21cc235886b011a 0x9740b6403190c6)) (q (w 0x7cc3a4807112ea 0x1c600386810d06 0x2c3c03881e30d1d 0x54410280070b9a) (w 0x297421c869280e3 0x144a046c2ff0266 0x9c397893f0132 0xce416f81810082))))) (q (q (q (q (w 0x55c0a8846b040e 0x2c3c0464041840a 0x544294852702ea 0x2c3c00c8644811b) (w 0x10404685cd00e2 0x54401884f902ae 0x39141ec80810f4e 0x814003887310c6)) (q (w 0x3a407a846b040e 0x125a00cc635005e 0x370406b84c303aa 0x1c08a8623021a) (w 0x62017c69b0362 0x2e1a00cc2050296 0x814003864300ee 0x27400440198032))) (q (q (w 0xc62e086a5015e 0x2b8c01885dd031d 0x5540b385c10d4a 0x4a00cc2050032) (w 0x10635381df0296 0x6610280190146 0x59c018cae30061 0x1c60aa86a50b82)) (q (w 0x1da00cc0190009 0x814011808d81d2 0x298a00cc019000e 0x1c52c40998952) (w 0x236003808c813b 0x1e9c0a880df08d1 0x1a6c43581b1001a 0x8140038115005e)))) (q (q (q (w 0x81c2a886450eae 0x3d643480190516 0x38c004805d004d 0xd4463d81010fea) (w 0x13411881ce804f 0x128c548817d0e32 0x47a084c109026a 0x39841db81c70432)) (q (w 0x8c411a8142821b 0xa841308109021a 0x5b40a2825f0cca 0x218c1ec8215006a) (w 0x1bb428d867d004e 0x1d5c49d89750ec2 0x1d7415f875f0e6a 0x10cc43785510c8a))) (q (q (w 0x81c145887715ba 0x81407a88690536 0x98408440278032 0x5143328d6d0542) (w 0x1bb410a803507b2 0x1d5c49d89750ec2 0x1d7415f875f0e6a 0x11ac14585510c8a)) (q (w 0x1341a1836c81eb 0x3a4013410987a2 0x4a013c0830c6a 0x4e353815f034a) (w 0x18cc0cd8027804e 0xf342eb40838032 0x83c5668a5d045e 0x2c3c04780750006)))))) (q (q (q (q (q (w 0x32bc67c87c70616 0x1114454878b0ab6 0xb6407087d301ea 0x1d7c39a88d5000e) (w 0x2b743d8815108d6 0x233c10888d109f2 0x154410386450eae 0x2e1c00c86330516)) (q (w 0x814321808304d6 0x23fc01380a3004e 0x22013c005004e 0x20e30786570a1a) (w 0x2b2047c02706ad 0x17340c340a3805e 0x1e0c2ad84f90076 0x23a01dc32717ca))) (q (q (w 0x9c38b408f8c6a 0x1f9c45c4027811e 0x642aa802716ee 0x222c3f388f8811f) (w 0x2b600c854b004e 0x14c2bf835f0f4d 0x128426189070012 0x1c3f38bf5099a)) (q (w 0x1774147867d1802 0xa3c324806f004e 0x14e03780270bba 0x1c029809703dd) (w 0x9c2ee806f051e 0x354c09b890280a7 0x1c29f808f015a 0x1392047c0270032)))) (q (q (q (w 0x19f4037828f01d2 0x1f7a04bc0270bba 0x354c43540ad81c2 0xc1207ac86310da) (w 0x211a086cc2914e2 0x2b208ec7b70d4a 0x2b604b887700a6 0x25c33e80531815)) (q (w 0x4401380ad17ea 0x19f460080ad0fce 0x4601385dd000e 0x2b74318811d10d9) (w 0x1ad400c80070516 0x14e0088005004e 0x9c00386310239 0xd3c00c828b15ba))) (q (q (w 0x1cd426e8139021a 0x19143ab875f1276 0x128400c80070516 0x1423580270d4a) (w 0x81c00880530376 0x37c20840118c6a 0x3416c8bb90f4e 0x1c266813702fe)) (q (w 0x3604b80270032 0x1e9a029c2d910ed 0xb645e2857f120e 0x3425084c30012) (w 0x14c26680970cfa 0xb64434400d804e 0xc32006c011001a 0x90c7094053809a))))) (q (q (q (q (w 0xb645dc82dd0f4e 0x1c1458add0d4a 0x25e00280270032 0xf3419c894d03c1) (w 0x1284013800709b2 0x131400486870d0a 0x63432240ad8986 0x25c05687310eb2)) (q (w 0x340dd801908d6 0x65a006c011040e 0x32008c8e70092 0x9c2ee828f0c6a) (w 0x6940ec400d8c66 0x9c35181c502be 0x33f40e280828093 0x9c02486a30976))) (q (q (w 0x18cc01385dd051e 0x2b7408e400d801a 0x22c04780498516 0x1c07a8a5905b2) (w 0x14fc29880270bba 0x20e00c854b0aaa 0x1c43680490115 0x1bc00c85550a7e)) (q (w 0x9c2ee8083051e 0x25bc1e281dc8093 0x1a9435a877110e2 0x21ac008886310d6) (w 0x9c003804914b2 0x342a585550a62 0x1992006c6350032 0x3c00440118542)))) (q (q (q (w 0x3e2e086a3088e 0x1c5c074800d0045 0xac469f400d801a 0x18d443b8a570f4e) (w 0x6fc0988bf1036a 0x3ec0ad813903ea 0x21c3fa80cb00be 0x218a00cc313001a)) (q (w 0x5c22780238c6a 0x340438bf10032 0x5c0208086802f 0x82a00bc00501d2) (w 0x5e074801700e2 0x1dfa00cc62903a5 0x218c435844f0372 0x18d40e1828b10e6))) (q (q (w 0x32c00c81311a9a 0x82c5f880170fea 0x9e0748d17001a 0x1261ae83690109) (w 0x45c34e80af1755 0x2ee412180490b82 0x3ac06580190d4a 0x190c729829101ba)) (q (w 0x9c00b800d080e 0x2fc41054017800e 0x14074800d002e 0x242238012802f) (w 0x3ac1e3820b0a1a 0x5c20387e901ba 0x22200bc0e9001a 0x1bd4247869b020e))))))) (q (q (q (q (q (q (w 0x9e00384070ca2 0x37407d80cb01d5 0x340138d4c8093 0x5c26284c30012) (w 0x344104402781d2 0x128425b87a70107 0x12ec43484c3098a 0x52042c00d002e)) (q (w 0x21409e87a701a2 0x21a4605844f01ce 0x131425d800d0cfa 0x5601380170986) (w 0x4e40d380630091 0x3a431a80148093 0x101c0668d18802b 0x130c0048063883e))) (q (q (w 0x540068017098a 0x18141d78b0e802b 0x10a468c8647074e 0x1c35280c702a2) (w 0x21624880c7073e 0x32c044c0e701d5 0x23e006808b817a 0x25e6c584390391)) (q (w 0x8e00a80e90045 0x19c06e809701d5 0x39c0418023064a 0x130c00484bb001a) (w 0x9c32f8017098a 0xa0c14080ea8107 0x25e19280e701ba 0x25c2f4863111e1)))) (q (q (q (w 0x5c26284c30012 0x1eda056c00d008e 0x25c05682a50c62 0x54458802306aa) (w 0x5c26284c30012 0x5e45104023801a 0x346431488ad012f 0x101c04287ad011e)) (q (w 0x5c26284c30012 0x8c006828b002a 0x543b88086802b 0x2404180270046) (w 0x1c00b84c50986 0x130c004800d00c6 0x12ec0dd8017098a 0x14c1b64015802e))) (q (q (w 0x1bd40fe401786ce 0x22da011c0070d2e 0x2404069853300fe 0x14e05e8088804f) (w 0x18e09680ed153d 0x261f483f30011 0x2ee203fc0ff153d 0x1c208857f03fa)) (q (w 0x22659088f68107 0x23e374871109a1 0x101c2158ce300a5 0x1f2029c8c9133e) (w 0x54406480fb00be 0x14c23687bd00bf 0x2b648d88eb08ca 0x246c05ec46500a5))))) (q (q (q (q (w 0x3460748b94819b 0x27ac069c0c51239 0x1ef448d84650c46 0x37e47580cd08da) (w 0x4443cb852b00f9 0x21d40a882bd08ca 0x245423687bd01d2 0x320a076c8eb11ee)) (q (w 0x2ccc33c8a410caa 0x54415e80cf0246 0xa434d8164819f 0x14ac0308125166e) (w 0x395c073807d1602 0x3b445b8351019e 0x37c068890101c6 0x11b43de82bd02a2))) (q (q (w 0x23ac23280ad019a 0x294c5b840299236 0x11b43de81510106 0x246c01486b1017a) (w 0xa600388eb08ca 0x2b607d80dd0039 0x362c5f881fd0665 0x240432380e706aa)) (q (w 0x21d4590863f053e 0x1194215862911ee 0x54405685df080e 0x11ac46480e9018e) (w 0x23ac01484710f7a 0x3366c5807c817b 0x191c587806d16f9 0x181405e8915019a)))) (q (q (q (w 0x544074842b10ea 0x23243de8407018e 0x23ac014846b08e2 0x612014c00708ca) (w 0x1ef2036c0e7035a 0x1b446484750192 0x2e448d815f015a 0x22c464406d8052)) (q (w 0xa405c891b08ea 0x245435d81c08117 0x5e437c873b0a0e 0xc6447b8a190a9a) (w 0x22c21584290c52 0x2324203801f116e 0x57c2328475054a 0x1b401980b91236))) (q (q (w 0x1aec015406d8052 0x22e0ed8b888057 0x21d4015801316f9 0xa403687bd01d2) (w 0x37ac01140298016 0x2e9447b4023899a 0x2b6003892a80db 0x297205ec00703ed)) (q (w 0x1c55040cd800e 0x3460038c28819f 0x294a06fc00713a5 0x1c2d740ed800e) (w 0x3fe003811481eb 0x3702083c0071371 0x1c347410d800e 0x41600381048223)))))) (q (q (q (q (q (w 0x302048c0070121 0x1c03b40c1800e 0x456003851e80ef 0xb8207ec00701f9) (w 0x25b41014007800e 0x3a443a863b123a 0x2324029840703ae 0xbc72740538cbe)) (q (w 0x21d42098b6f123a 0x125a08ec05301d2 0x182420689c501ae 0x2f7c05682bb0876) (w 0x1f7409e84db0942 0x18ec48e896d179e 0x1c443978a9b067e 0x23dc66c872312ea))) (q (q (w 0x11240748875023a 0xa40298413016a 0x245445b83d90f7a 0x3aa029c65f11d6) (w 0x3a42ef40ab8156 0x8ec3bc807c815b 0x6fc03e40d7880e 0xa5206bc62901ae)) (q (w 0x32c07d80a50c0a 0x128406e807d003a 0x1cd42f084df0b6a 0x2a43b5876d057e) (w 0x35c47b8d7f0b26 0x1f7402480bb123a 0xa420380e701c6 0x246c45b83d90f7a)))) (q (q (q (w 0x20200ec91511d6 0x2324475891b0892 0x14c3de88b7003a 0x12609e80ba803b) (w 0x1f400cc0cb0031 0x2ee05684548103 0x1ef404080d791ee 0x2b456e40819236)) (q (w 0x246c00e80811192 0x7648a87bd00a6 0x27c07d802500f9 0xf7c3cb815b028e) (w 0xaba012c067079a 0x2e3c14183a30742 0x40407f8c7b153e 0xd44062891d12da))) (q (q (w 0x14e00e865f005a 0x178425085b50149 0x1814397874909be 0xb8c2c9811b01f6) (w 0x37407588f70196 0x101c0738047004e 0x1f2013c02500ce 0x19c07380210306)) (q (w 0x27da010c21302b2 0x31142f08141042e 0x1b6415f87350226 0x1dbc3b5876d0642) (w 0x19ac05484f502f6 0x8447b85930a66 0x247401388c9016a 0x38c3ee813d0092))))) (q (q (q (q (w 0x226c4858029004a 0x864808915054a 0x3a415285df15b5 0x2ec47b80471192) (w 0x24543de80290042 0x247402487dc8043 0x24540a5802501c6 0x245402c80d6804b)) (q (w 0x177c01d8088804f 0x40463d8a9f01d2 0x841a88025004e 0x74029891b054a) (w 0x7647589150f7a 0x2322010c04116f9 0x8443a801b036e 0x22dc04580e30fba))) (q (q (w 0x232400c87f4804b 0x23dc3b786cb03ce 0x940198b210cca 0xa405c891b054a) (w 0x9600e87bd122a 0x82013c6a70349 0x18dc0f389010066 0x1dbc07486cb10ea)) (q (w 0x246c013891d02c2 0x7c46480b902be 0x763de801d004a 0x7e00e807116f9) (w 0x74464802316f9 0x3f460e88f68043 0x1ac40108413016a 0x8645b801d0f7a)))) (q (q (q (w 0x39c03180190155 0x6404b88f68033 0x246c475801d0f7a 0x6456e88c88033) (w 0x7c2ef80211236 0x3a43de8875172e 0x74471d81928033 0x2e40aa830701c6)) (q (w 0x15200fc6bb02be 0x1ef4152801f0066 0x7435d81c11192 0x2e448d81db02be) (w 0x6c3ee40218032 0x9613e80ef0047 0x2df200fc071003d 0x7c56588f7001e))) (q (q (w 0x232401288750042 0x1aec48d8b4b0382 0x1ef400c80b902be 0x1712007c8b7003a) (w 0x34c2968c7b1862 0xb400cc56106a2 0x2322007c00f003a 0x17c007401d8046)) (q (w 0x13346128082803f 0x4410a87188043 0x390c60e40239276 0xbc0d888f703aa) (w 0x54401680ff0d36 0x2012c8c9001e 0xe1c00b823106c6 0xd409a84a30e32))))))))) (q (q (q (q (q (q (q (w 0x1c0c37487110e6a 0x9fc2a983d90e02 0x2f1c05b80b30732 0x24ec0fd8011042a) (w 0xa844894001850a 0x5a013ca6b151a 0x9c059816318ea 0x128c13f819d033e)) (q (w 0x1c343978035026a 0xa142a983d90dfe 0x226c01484330002 0x22dc016851b1216) (w 0x246c00f88c911d6 0xd425180228003 0x1bac38987350212 0x13433282610396))) (q (q (w 0x2dc059859b0732 0x24ec0fd81e50832 0x5e142855312ea 0x1cbc01a812909c5) (w 0x416482cb002e 0x7c485889b0052 0x232445b88eb07b2 0x18a403640019236)) (q (w 0x45c194842b0c8e 0x101c48d863b123a 0xb400bcacf018e 0x177c43a8151122a) (w 0x8e00f800f01d2 0x1a400080251239 0x8c46480e30fba 0x177c43a8915116e)))) (q (q (q (w 0x2322000c01f01d2 0x177c0008449002e 0x3c0a880e910ea 0x7c47588b7005a) (w 0x16d40474001922a 0x45406940178e66 0x2dc2011c001001e 0x3c0a880df0042)) (q (w 0x2140578a9e8043 0x101c2e086a5022e 0x3a4012c87516fa 0x9e000800f005a) (w 0x34435285c10061 0x12c1e685d2805f 0x30455e834900f6 0xa7c01e81350e12))) (q (q (w 0x1cbc0d481630f2e 0xadc13186e50e1a 0xc742c68c1d01e2 0x14c42ab88f702f2) (w 0x18ec48e80d1005e 0x242c44d80290866 0x3c0a8802d0a36 0x6c14280211236)) (q (w 0x8c3ee80271192 0x22dc475801f0002 0x3a401288c88043 0xb400780210892) (w 0x600088eb116e 0xac000801301a5 0x2cda000c00f0002 0x28c34d81d50192))))) (q (q (q (q (w 0x2b3c15e80d30202 0x3c0a88001005a 0x8e0bc833c8043 0x270c11a805d0f2d) (w 0x8c01e80e71492 0x164c5908be70dca 0x23dc5e188c902f2 0x31ec54f803b06aa)) (q (w 0x8448d80d30202 0xa407488750bbe 0xd4406e800f1216 0x7c48a802d0002) (w 0x864ff8506801f 0x23dc5e18a4702f2 0x2e4009891b00b2 0xc6400f89150052))) (q (q (w 0x3c3a380f90506 0x400c8001005a 0x2a2a000c00b005a 0x3e1a3812f0e16) (w 0xc0a009c0010da9 0x52416f813b019e 0x2e1200cc69b135e 0x1f741618901011a)) (q (w 0x236c48d80130032 0x1f7200cc8b70002 0x236c25084a90776 0x41c47b401f8002) (w 0x1b2c6f58b451432 0x13844808739021a 0x4c34d801f1022 0x246c4cf82930032)))) (q (q (q (w 0x446d82e700de 0x7e45b83d909a6 0x174200cc0191229 0x2072011c4a1014e) (w 0x1e434d844d01fe 0x177c01188111202 0x246c149801f0032 0x245445b800111b6)) (q (w 0x7e0008b7e8033 0x2e8a011c00101ed 0x38443a40258002 0x332c4db4025804a) (w 0x943ee813d0f7a 0x246c14988db0032 0x32c55340198002 0x1322013c14901f6))) (q (q (w 0x1f6422680d90292 0x7c48e896d199e 0x64023802310ea 0x448d829309a6) (w 0x247407a8bee8033 0x6400088db003e 0x236c48d806f133e 0x42f140198002)) (q (w 0x431e88da803f 0x2a41ef83788053 0x56c3de879708e2 0x1e5a015c13902a2) (w 0xdec03583cd0136 0x1b6439a87cd09be 0x4f4054876f0eda 0x3cc3de803f08e2)))))) (q (q (q (q (q (w 0x6bc6d080b1018e 0x164c254802b01f6 0x11c01388f70fba 0x2e1a013c00111b6) (w 0x1dc085402b8002 0x446d86d50056 0x298c00b8a96805b 0xf640278235027e)) (q (w 0xf6427440178aa6 0xd145628190805f 0x134c46d82e7116e 0x232406380fa8063) (w 0x11c43de815108d6 0xb9c3ee84a9005e 0x236c48a88b709a6 0x5dc58d40338002))) (q (q (w 0x3c5d786c10e2a 0x284205842f0632 0x1e5c028805b0b12 0x23dc27c8629002e) (w 0x154c44d82851642 0x446d84a9122a 0x162c2c4400f8096 0x3c43a80db0072)) (q (w 0x43c0188a911202 0x1ef406380330096 0x11bc23584711192 0x12a40ca802f08ca) (w 0xf642a980250fba 0x242c44d88b705ce 0x2454016801909a6 0x1fa007c00111b6)))) (q (q (q (w 0x32bc11080bd07de 0x5e27c855b19f2 0x372c33483190041 0x2f0c0c4859302f2) (w 0xc00f801711ee 0x2bb407280c300ea 0x1ef409c813f0f2e 0xac03c8a5514b6)) (q (w 0x9c464843d08d6 0x1f7400088db0952 0x5440358120802f 0x23243de8095018e) (w 0x119423584710da6 0x12a45318a5b0e72 0x3112010c13f07be 0x11c47b8bc312a6))) (q (q (w 0x8d4010843d1192 0x15c3cb858907be 0x5c025806500c2 0x245400780250fba) (w 0xb400c800111b6 0x129c0d5891c801f 0x446d810b0942 0x1ef437b8796802f)) (q (w 0x1a9465080910492 0x236c17380170026 0x1ef200bc4d30002 0x240406881111a9e) (w 0xb9c00986a50052 0x5c3ee84a909a6 0x2e1200bc00111b6 0x4c00f89df013a))))) (q (q (q (q (w 0x64007801706c2 0x28a2007c00111b6 0x38c200bc3450a82 0x3c14f867d12da) (w 0x4c48d80010526 0x40c5578b868033 0x4ec09980cd017a 0x4c14f82df05fe)) (q (w 0x6415287bd02a2 0x204200fc001001e 0x8344808797027e 0x12a401582d900ee) (w 0x22dc14f801f0fba 0x6415287bd0026 0x446d8915001e 0x12a401287dc803f))) (q (q (w 0x24a010c00111b6 0x2a5c39c811f0436 0x4fc04c80bf002e 0xb9c02780e10fba) (w 0xf6446d867d09a6 0x5e48a88b70aa6 0x1c0228b010b49 0x5c3cb8bbf0482)) (q (w 0x8c43a820f045e 0x448a801f0042 0xa8c1508013053e 0x6415287bd02a2) (w 0x3b45c34007801e 0x1ef40a880070d4a 0x40098019054a 0x2d5c0d94007801e)))) (q (q (q (w 0x544011887501b6 0x3c00c82a50f7a 0x362c5764007800e 0xfcc497400f890a) (w 0x1d4400440178906 0x57c00b80d51b4e 0x17bc6d381ea8013 0x4a00bc6a302be)) (q (w 0x1c47588c90256 0x6c45b40198056 0x1f7200dc02b04fa 0x64015801b01c2) (w 0x6e0038d688033 0x22dc00b80e10039 0x23ac00c802b04fa 0xa4a00bc013000e))) (q (q (w 0x62a007c8eb001e 0xc1c18184d50402 0x3c0af82d90d4e 0x1c47580010056) (w 0x3e0098017005a 0x88404d804306fd 0x3540a683ad074a 0xfdc00486a7125e)) (q (w 0x1304012815d00ca 0x1c475800f02ba 0x26009801706c2 0x7a40ff816f0341) (w 0x24ba007c1530d4e 0x3c6d383eb0916 0xd8400481530982 0x4c00388eb002e))))))) (q (q (q (q (w 0xac06d81b28013 0x6c66e8da70582 0x4c00486a30002 0x2c00388eb002e) (w 0x2003c6350003 0xa3c46f40098c5e 0x219c00a88788017 0x5c42c88198801f)) (q (w 0x4443f83fd08ca 0x1d5c49d87610d96 0x4e00a8c368023 0x5aa00ac6330001) (w 0x1c00a800f011a 0x1e000862f0002 0x198a007c00d0751 0x53a00ac001000e))) (q (q (w 0x21c00a4017824e 0x2003c001000e 0x237a009c0e90026 0x356400040158336) (w 0x2400540198026 0x11c08c400b8026 0x1c00480148037 0x2600988dd0002)) (q (w 0x175a00ac15103f1 0x8bc11c8465019a 0xc2c0018017029e 0x36c16c859501c2) (w 0x197c32181050d7a 0x9dc32285dd0012 0xf6400080070516 0x6f400c80151152)))) (q (q (q (w 0x440d140038026 0x14744688219006e 0x311463181cd0632 0x8d40278983150a) (w 0xafc0b980030f16 0x1d7437686cb0e26 0x19141ec87610ebe 0x31c00a82771152)) (q (w 0x9f400080070516 0x1ec400488d50032 0xe0058013037a 0x4001800d1cd9) (w 0x4c00c82d50026 0x4f407087d28007 0x9dc45483d904be 0x2c59088d1008e))) (q (w 0x1c14581f108e2 0xa9400c80130002 0x400780090006 0xe00086330026) (w 0x1554009801b00e5 0x1c00080030a96 0x140008013001e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h64 h75 h76 h92 h96 h108
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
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
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4000,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),Z2061,Z2910⟩,⟨⟨(R Z296 u69 69),Z4082,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u75 Z1384 75),Z2365,Z3245⟩,⟨⟨Z622,Z4151,Z622,Z622⟩,(R u96 (R Z1654 u92 92) 96),(R Z2564 u49 49),Z3577⟩,⟨Z921,(R Z1868 u108 108),Z2696,Z3902⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1158 85),Z2148,(R u121 Z2976 121)⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,Z1507,Z2382,(R u96 Z3297 96)⟩,⟨Z719,Z1729,Z2627,Z3710⟩,⟨Z945,(R u101 Z1933 101),Z2792,Z3942⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1222 96),Z2226,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z495,Z4116,Z495,Z495⟩,Z1544,Z2418,Z3322⟩,⟨Z792,Z1770,Z2657,Z3782⟩,⟨Z1001,(R u101 Z1987 101),Z2837,Z3960⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4052,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1305,(R u101 Z2322 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u76 (R u75 Z544 75) 76),Z4133,(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,Z1592,(R Z2460 u64 64),Z3473⟩,⟨(R u96 Z823 96),Z1818,Z2679,Z3864⟩,⟨(R Z1040 u92 92),Z2042,(R Z2880 u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),(R u121 Z2096 121),(R u121 Z2933 121)⟩,⟨⟨Z308,Z4086,Z308,Z308⟩,Z1403,Z2369,(R Z3258 u123 123)⟩,⟨⟨(R Z666 u69 69),Z4155,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u96 (R Z1658 u92 92) 96),Z2574,Z3651⟩,⟨Z925,(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101),Z3907⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4022,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R Z2165 u108 108),(R u121 Z2980 121)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4104,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u96 Z1527 96),Z2389,Z3301⟩,⟨Z734,Z1751,(R Z2642 u123 123),Z3716⟩,⟨Z969,(R u101 Z1938 101),Z2796,Z3947⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1228 96),Z2234,(R (R Z3100 u92 92) u123 123)⟩,⟨⟨(R u76 Z499 76),Z4121,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1565,Z2430,Z3333⟩,⟨(R u96 (R u76 Z809 76) 96),Z1791,Z2661,Z3827⟩,⟨Z1012,(R u101 Z1998 101),Z2841,Z3965⟩⟩,⟨⟨⟨Z190,Z4056,Z190,Z190⟩,(R (R Z1313 u25 25) u58 58),Z2335,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u76 (R u75 Z548 75) 76),Z4137,(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,Z1605,Z2465,Z3512⟩,⟨(R u85 (R u65 Z862 65) 85),Z1841,Z2683,Z3876⟩,⟨(R u85 Z1062 85),Z2046,Z2887,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1112 85),Z2112,(R u121 Z2941 121)⟩,⟨⟨Z353,Z4090,Z353,Z353⟩,(R u85 Z1481 85),Z2373,(R Z3262 u123 123)⟩,⟨⟨Z688,Z4160,Z688,Z688⟩,(R u101 (R u65 Z1692 65) 101),Z2589,Z3656⟩,⟨Z930,(R u101 Z1894 101),Z2753,Z3911⟩⟩,⟨⟨⟨Z87,Z4026,Z87,Z87⟩,Z1189,(R Z2169 u108 108),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z459,Z4108,Z459,Z459⟩,Z1533,Z2401,(R u96 Z3305 96)⟩,⟨(R u75 Z757 75),Z1755,Z2647,Z3760⟩,⟨Z979,Z1957,Z2803,Z3951⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4043,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u121 Z1271 121),Z2276,(R u121 Z3132 121)⟩,⟨⟨Z503,Z4125,Z503,Z503⟩,(R u96 Z1582 96),Z2434,Z3397⟩,⟨(R u96 (R u76 Z815 76) 96),Z1799,Z2665,Z3831⟩,⟨Z1018,Z2017,Z2852,Z3970⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4060,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1335 u92 92),Z2345,Z3205⟩,⟨⟨(R u75 Z558 75),Z4141,(R u75 Z558 75),(R u75 Z558 75)⟩,(R u96 Z1640 96),(R Z2483 u108 108),Z3524⟩,⟨Z883,Z1847,Z2688,Z3880⟩,⟨(R u85 Z1068 85),Z2051,Z2892,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4013,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1142 21),(R (R Z2140 u41 41) u58 58),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z400,Z4096,Z400,Z400⟩,(R u85 Z1490 85),Z2378,Z3293⟩,⟨⟨Z710,Z4164,Z710,Z710⟩,Z1712,Z2593,Z3668⟩,⟨Z934,(R u101 Z1901 101),Z2770,Z3916⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4030,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u96 Z1216 96),(R u75 Z2214 75),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R u76 Z486 76),Z4112,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u96 Z1540 96),Z2413,(R u96 Z3309 96)⟩,⟨Z777,Z1760,Z2651,Z3764⟩,⟨Z985,(R u37 Z1970 37),Z2812,Z3956⟩⟩,⟨⟨⟨Z177,Z4047,Z177,Z177⟩,Z1288,(R u101 Z2311 101),(R u121 Z3144 121)⟩,⟨⟨(R u76 (R u75 Z539 75) 76),Z4129,(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,(R u96 Z1586 96),(R Z2456 u64 64),Z3458⟩,⟨(R u96 Z819 96),Z1811,Z2675,Z3860⟩,⟨Z1031,Z2028,Z2856,Z3976⟩⟩,⟨⟨⟨Z286,Z4064,Z286,Z286⟩,Z1339,Z2358,Z3209⟩,⟨⟨(R u76 (R u75 Z596 75) 76),Z4146,(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,(R u96 Z1647 96),(R u121 Z2516 121),Z3568⟩,⟨Z898,Z1860,Z2692,Z3898⟩,⟨Z1076,Z2057,Z2904,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4001,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1105 85),Z2062,Z2911⟩,⟨⟨(R Z297 u69 69),Z4083,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1389 u92 92) u123 123),Z2366,Z3246⟩,⟨⟨Z647,Z4152,Z647,Z647⟩,(R u96 (R Z1655 u92 92) 96),(R (R Z2565 u49 49) u58 58),Z3578⟩,⟨Z922,(R Z1869 u108 108),Z2697,Z3904⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4018,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),Z2150,(R u121 Z2977 121)⟩,⟨⟨(R (R (R Z429 u11 11) u25 25) u41 41),Z4101,(R (R (R Z429 u11 11) u25 25) u41 41),(R (R (R Z429 u11 11) u25 25) u41 41)⟩,Z1518,Z2386,Z3298⟩,⟨Z720,Z1732,Z2630,Z3712⟩,⟨Z962,(R u101 Z1934 101),Z2793,Z3943⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1223 96),Z2228,Z3052⟩,⟨⟨(R u76 Z496 76),Z4117,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1545,Z2420,Z3327⟩,⟨(R (R Z798 u12 12) u32 32),Z1772,Z2658,Z3783⟩,⟨Z1006,(R u101 Z1988 101),Z2838,Z3962⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4053,(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R Z1310 u25 25) u58 58),Z2325,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u76 (R u75 Z545 75) 76),Z4134,(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,Z1595,(R Z2461 u64 64),Z3501⟩,⟨Z830,Z1822,Z2680,Z3873⟩,⟨(R Z1041 u92 92),Z2043,Z2882,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R u121 Z2100 121),(R u121 Z2934 121)⟩,⟨⟨Z309,Z4087,Z309,Z309⟩,Z1409,Z2370,(R Z3259 u123 123)⟩,⟨⟨(R Z669 u69 69),Z4156,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1659,Z2580,Z3652⟩,⟨Z926,(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101),Z3908⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4023,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1169 85),(R Z2166 u108 108),(R u121 Z2981 121)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4105,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u96 Z1529 96),Z2391,Z3302⟩,⟨(R Z747 u11 11),Z1752,(R Z2644 u123 123),Z3756⟩,⟨Z970,(R u101 Z1939 101),Z2797,Z3948⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,Z1231,Z2235,(R (R (R Z3101 u92 92) u108 108) u123 123)⟩,⟨⟨(R u76 Z500 76),Z4122,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1570,Z2431,Z3339⟩,⟨(R u96 Z811 96),Z1796,Z2662,Z3828⟩,⟨Z1013,Z2009,Z2849,Z3967⟩⟩,⟨⟨⟨Z247,Z4057,Z247,Z247⟩,(R Z1314 u58 58),Z2341,Z3188⟩,⟨⟨(R u75 Z554 75),Z4138,(R u75 Z554 75),(R u75 Z554 75)⟩,(R u96 Z1634 96),Z2475,Z3514⟩,⟨(R u85 (R u65 Z868 65) 85),Z1842,Z2684,Z3877⟩,⟨(R u85 Z1064 85),Z2048,Z2888,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1128,Z2117,(R u121 Z2942 121)⟩,⟨⟨Z378,Z4092,Z378,Z378⟩,(R u85 Z1482 85),Z2374,(R Z3263 u123 123)⟩,⟨⟨Z694,Z4161,Z694,Z694⟩,(R u101 (R u65 Z1698 65) 101),Z2590,Z3658⟩,⟨Z931,(R u101 Z1895 101),Z2764,Z3913⟩⟩,⟨⟨⟨Z88,Z4027,Z88,Z88⟩,Z1195,Z2170,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z469,Z4109,Z469,Z469⟩,(R u96 Z1537 96),Z2409,(R u96 Z3306 96)⟩,⟨(R u75 Z762 75),Z1756,Z2648,Z3761⟩,⟨Z980,Z1958,Z2804,Z3952⟩⟩,⟨⟨⟨Z174,Z4044,Z174,Z174⟩,(R u121 Z1274 121),(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨⟨Z504,Z4126,Z504,Z504⟩,(R u96 Z1583 96),Z2435,Z3399⟩,⟨(R u76 Z816 76),Z1800,Z2666,Z3832⟩,⟨Z1022,Z2019,Z2853,Z3971⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4061,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1336 u92 92),Z2346,Z3206⟩,⟨⟨(R u75 Z564 75),Z4143,(R u75 Z564 75),(R u75 Z564 75)⟩,(R u96 Z1641 96),(R Z2484 u108 108),Z3525⟩,⟨Z894,Z1850,Z2689,Z3881⟩,⟨(R u85 Z1069 85),Z2052,Z2895,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4014,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1145 21),(R (R Z2141 u41 41) u58 58),(R u121 Z2973 121)⟩,⟨⟨Z401,Z4097,Z401,Z401⟩,(R u85 Z1493 85),Z2379,(R u96 Z3294 96)⟩,⟨⟨Z715,Z4165,Z715,Z715⟩,Z1723,Z2594,Z3670⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),Z2771,Z3917⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4031,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1217 96),(R (R Z2217 u108 108) u123 123),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R u76 Z488 76),Z4113,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u96 Z1541 96),Z2414,(R u96 Z3310 96)⟩,⟨Z779,Z1761,Z2653,Z3776⟩,⟨Z988,(R u37 Z1972 37),Z2813,Z3957⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4048,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1299,(R u101 Z2316 101),(R u121 Z3150 121)⟩,⟨⟨(R u76 (R u75 Z541 75) 76),Z4130,(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,(R u96 Z1587 96),Z2457,Z3463⟩,⟨(R u96 (R u76 Z820 76) 96),Z1813,Z2676,Z3861⟩,⟨(R Z1036 u92 92),Z2029,Z2858,Z3977⟩⟩,⟨⟨⟨Z287,Z4079,Z287,Z287⟩,(R Z1340 u92 92),Z2359,Z3210⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4147,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,(R u96 Z1648 96),Z2541,Z3569⟩,⟨Z901,Z1863,Z2693,Z3899⟩,⟨(R u21 Z1083 21),Z2058,Z2906,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1106 85),Z2063,(R u121 Z2931 121)⟩,⟨⟨(R Z298 u69 69),Z4084,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1396,Z2367,Z3247⟩,⟨⟨Z654,Z4153,Z654,Z654⟩,(R u96 Z1656 96),(R (R Z2566 u49 49) u58 58),Z3613⟩,⟨Z923,(R Z1870 u108 108),(R u37 (R u21 Z2710 21) 37),Z3905⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4020,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1166 85),Z2161,(R u121 Z2978 121)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4102,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1519,Z2387,(R u96 Z3299 96)⟩,⟨Z723,Z1749,Z2639,Z3713⟩,⟨Z967,(R u101 Z1936 101),Z2794,Z3944⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4037,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u96 Z1225 96),Z2229,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u76 Z497 76),Z4119,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1551,Z2425,Z3328⟩,⟨(R u96 Z806 96),Z1773,Z2659,Z3825⟩,⟨Z1007,(R u101 Z1995 101),Z2839,Z3963⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4054,(R u76 Z185 76),(R u76 Z185 76)⟩,(R (R Z1311 u25 25) u58 58),Z2329,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u76 (R u75 Z546 75) 76),Z4135,(R u76 (R u75 Z546 75) 76),(R u76 (R u75 Z546 75) 76)⟩,Z1597,Z2463,Z3509⟩,⟨(R u21 (R u1 Z836 1) 21),Z1831,Z2681,Z3874⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2044,(R Z2884 u64 64),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1110 85),(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨⟨Z333,Z4088,Z333,Z333⟩,(R u85 Z1475 85),Z2371,(R Z3260 u123 123)⟩,⟨⟨(R Z670 u69 69),Z4157,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u37 (R u1 Z1666 1) 37),Z2583,Z3653⟩,⟨Z927,(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101),Z3909⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),(R Z2167 u108 108),(R u121 Z2982 121)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4106,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u96 Z1530 96),Z2392,(R u96 Z3303 96)⟩,⟨(R Z749 u11 11),Z1753,(R Z2645 u123 123),Z3758⟩,⟨Z971,(R u101 Z1940 101),Z2801,Z3949⟩⟩,⟨⟨⟨Z151,Z4041,Z151,Z151⟩,(R u121 Z1265 121),Z2237,(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨⟨(R u76 Z501 76),Z4123,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1572,Z2432,Z3375⟩,⟨(R u96 Z813 96),Z1797,Z2663,Z3829⟩,⟨Z1014,Z2011,Z2850,Z3968⟩⟩,⟨⟨⟨Z261,Z4058,Z261,Z261⟩,Z1319,Z2342,Z3193⟩,⟨⟨(R u75 Z556 75),Z4139,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u96 Z1635 96),Z2477,Z3515⟩,⟨(R u85 (R u65 Z873 65) 85),Z1843,Z2685,Z3878⟩,⟨(R u85 Z1065 85),Z2049,Z2889,Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),Z2130,(R u121 Z2943 121)⟩,⟨⟨Z379,Z4094,Z379,Z379⟩,(R u85 Z1487 85),Z2375,Z3291⟩,⟨⟨Z697,Z4162,Z697,Z697⟩,(R u101 (R u65 Z1703 65) 101),Z2591,Z3660⟩,⟨Z932,(R u101 Z1896 101),Z2767,Z3914⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4028,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1201,(R (R Z2192 u11 11) u41 41),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z478,Z4110,Z478,Z478⟩,(R u96 Z1538 96),Z2411,Z3307⟩,⟨(R u75 Z767 75),Z1757,Z2649,Z3762⟩,⟨Z982,(R u37 Z1959 37),Z2806,Z3953⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4045,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u121 Z1277 121),(R u101 Z2307 101),(R u121 Z3138 121)⟩,⟨⟨Z505,Z4127,Z505,Z505⟩,(R u96 Z1584 96),Z2448,Z3407⟩,⟨(R u96 Z817 96),Z1801,Z2667,Z3854⟩,⟨Z1027,Z2023,Z2854,Z3972⟩⟩,⟨⟨⟨Z284,Z4062,Z284,Z284⟩,(R Z1337 u92 92),Z2348,Z3207⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z4144,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,(R u96 Z1642 96),(R Z2486 u108 108),Z3564⟩,⟨Z896,Z1854,Z2690,Z3896⟩,⟨(R u85 Z1073 85),Z2054,Z2897,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4015,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1156 85),(R (R Z2142 u41 41) u58 58),(R u121 Z2974 121)⟩,⟨⟨Z404,Z4098,Z404,Z404⟩,Z1496,Z2380,Z3295⟩,⟨⟨Z716,Z4166,Z716,Z716⟩,Z1726,Z2613,Z3707⟩,⟨Z941,(R u37 Z1915 37),Z2790,Z3940⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1219 96),Z2224,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u76 Z489 76),Z4114,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u96 Z1542 96),Z2416,Z3311⟩,⟨Z781,Z1763,Z2655,Z3778⟩,⟨Z989,(R u101 Z1985 101),Z2814,Z3958⟩⟩,⟨⟨⟨Z180,Z4049,Z180,Z180⟩,Z1300,(R u101 Z2317 101),Z3155⟩,⟨⟨(R u76 (R u75 Z542 75) 76),Z4131,(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,(R u96 Z1588 96),(R Z2458 u64 64),Z3464⟩,⟨(R u76 Z821 76),Z1814,Z2677,Z3862⟩,⟨(R Z1037 u92 92),Z2030,Z2859,Z3978⟩⟩,⟨⟨⟨Z288,Z4080,Z288,Z288⟩,Z1341,Z2361,Z3211⟩,⟨⟨Z619,Z4149,Z619,Z619⟩,(R u96 Z1652 96),(R (R Z2562 u49 49) u58 58),Z3570⟩,⟨Z903,(R Z1865 u108 108),Z2694,Z3900⟩,⟨(R u21 Z1085 21),Z2059,Z2907,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1107 85),(R u121 Z2093 121),(R u121 Z2932 121)⟩,⟨⟨Z305,Z4085,Z305,Z305⟩,Z1398,Z2368,Z3257⟩,⟨⟨(R Z665 u69 69),Z4154,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u96 (R Z1657 u92 92) 96),(R Z2567 u58 58),Z3620⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37),Z3906⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4021,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),(R Z2164 u108 108),(R u121 Z2979 121)⟩,⟨⟨(R u65 Z437 65),Z4103,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1520,Z2388,(R u96 Z3300 96)⟩,⟨Z724,Z1750,(R Z2641 u123 123),Z3715⟩,⟨Z968,(R u101 Z1937 101),Z2795,Z3945⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4038,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u96 Z1226 96),Z2231,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u76 Z498 76),Z4120,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1553,Z2427,Z3331⟩,⟨(R u76 Z808 76),Z1774,Z2660,Z3826⟩,⟨Z1011,(R u101 Z1996 101),Z2840,Z3964⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4055,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R Z1312 u25 25) u58 58),Z2332,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u76 (R u75 Z547 75) 76),Z4136,(R u76 (R u75 Z547 75) 76),(R u76 (R u75 Z547 75) 76)⟩,Z1598,Z2464,Z3510⟩,⟨(R u21 (R u1 Z842 1) 21),Z1839,Z2682,Z3875⟩,⟨(R u85 Z1060 85),Z2045,(R Z2885 u64 64),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1111 85),(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨⟨(R Z352 u69 69),Z4089,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1478 85),Z2372,Z3261⟩,⟨⟨Z671,Z4159,Z671,Z671⟩,(R u37 (R u1 Z1672 1) 37),Z2588,Z3654⟩,⟨Z929,(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101),Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4025,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2168,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u65 Z450 65),Z4107,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1532,Z2400,Z3304⟩,⟨(R u75 Z751 75),Z1754,(R Z2646 u123 123),Z3759⟩,⟨Z972,(R u101 Z1941 101),Z2802,Z3950⟩⟩,⟨⟨⟨Z160,Z4042,Z160,Z160⟩,(R u121 Z1268 121),Z2240,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z502,Z4124,Z502,Z502⟩,(R u96 Z1580 96),Z2433,Z3380⟩,⟨(R u76 Z814 76),Z1798,Z2664,Z3830⟩,⟨Z1015,Z2016,Z2851,Z3969⟩⟩,⟨⟨⟨Z262,Z4059,Z262,Z262⟩,Z1331,Z2343,Z3200⟩,⟨⟨(R u75 Z557 75),Z4140,(R u75 Z557 75),(R u75 Z557 75)⟩,(R u96 Z1636 96),(R Z2482 u108 108),Z3521⟩,⟨(R u85 (R u65 Z875 65) 85),Z1844,Z2687,Z3879⟩,⟨(R u85 Z1066 85),Z2050,Z2891,Z3991⟩⟩⟩,⟨⟨⟨⟨Z35,Z4012,Z35,Z35⟩,(R u21 Z1133 21),(R (R Z2138 u41 41) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z398,Z4095,Z398,Z398⟩,(R u85 Z1488 85),Z2377,Z3292⟩,⟨⟨Z701,Z4163,Z701,Z701⟩,(R u101 (R u65 Z1704 65) 101),Z2592,Z3665⟩,⟨Z933,(R u101 Z1898 101),Z2768,Z3915⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4029,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1213 96),(R u75 Z2209 75),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z479,Z4111,Z479,Z479⟩,(R u96 Z1539 96),Z2412,(R u96 Z3308 96)⟩,⟨Z774,Z1758,Z2650,Z3763⟩,⟨Z983,(R u37 Z1960 37),Z2811,Z3954⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4046,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1282,(R u101 Z2310 101),(R u121 Z3143 121)⟩,⟨⟨Z510,Z4128,Z510,Z510⟩,(R u96 Z1585 96),Z2453,Z3454⟩,⟨Z818,Z1808,Z2674,Z3859⟩,⟨Z1028,Z2025,Z2855,Z3973⟩⟩,⟨⟨⟨Z285,Z4063,Z285,Z285⟩,(R Z1338 u92 92),Z2356,Z3208⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z4145,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,(R u96 Z1646 96),(R Z2487 u108 108),Z3566⟩,⟨Z897,Z1856,Z2691,Z3897⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2055,Z2903,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1157 85),(R Z2143 u58 58),(R u121 Z2975 121)⟩,⟨⟨Z405,Z4099,Z405,Z405⟩,Z1500,Z2381,Z3296⟩,⟨⟨Z718,Z4167,Z718,Z718⟩,Z1727,Z2626,Z3708⟩,⟨Z944,(R u101 Z1932 101),Z2791,Z3941⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4033,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1220,Z2225,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z492,Z4115,Z492,Z492⟩,Z1543,Z2417,Z3321⟩,⟨Z786,Z1765,Z2656,Z3780⟩,⟨Z1000,(R u101 Z1986 101),Z2832,Z3959⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4051,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1302,(R u101 Z2320 101),Z3158⟩,⟨⟨(R u76 (R u75 Z543 75) 76),Z4132,(R u76 (R u75 Z543 75) 76),(R u76 (R u75 Z543 75) 76)⟩,(R u96 Z1589 96),(R Z2459 u64 64),Z3465⟩,⟨(R u96 (R u76 Z822 76) 96),Z1817,Z2678,Z3863⟩,⟨(R Z1039 u92 92),Z2031,Z2875,Z3979⟩⟩,⟨⟨⟨Z291,Z4081,Z291,Z291⟩,(R (R Z1362 u11 11) u25 25),Z2362,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z621,Z4150,Z621,Z621⟩,(R u96 (R Z1653 u92 92) 96),(R (R Z2563 u49 49) u58 58),Z3574⟩,⟨Z920,(R Z1866 u108 108),Z2695,Z3901⟩,⟨(R u85 Z1103 85),Z2060,Z2909,Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
