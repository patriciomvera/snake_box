import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2722853 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3162443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677910161) (lf 15772221512) (lf 106113677910161) (lf 106113677910161)) (lf 117111478853765) (lf 108203214755541699262988326)) (node (node (lf 7379382255801213173892) (lf 3416479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1532077) (lf 14027432133) (lf 7584211025)) (node (node (lf 117108525670547) (lf 10469859356) (lf 117108525670547) (lf 117108525670547)) (lf 103366241173668) (lf 120960574849172) (lf 8523833435)) (node (node (lf 84122707067016) (lf 123157382692916) (lf 84122707067016) (lf 84122707067016)) (lf 139100905971885) (lf 139103322218653) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3473751) (lf 10000343173) (lf 10000343173)) (node (lf 811043) (lf 126458199326806) (lf 811043) (lf 811043)) (lf 118211393167559) (lf 66527500755017)) (node (node (lf 43432789811215) (lf 98965710602256) (lf 43432789811215) (lf 43432789811215)) (lf 15906349229) (lf 14966989007) (lf 2056439)) (node (node (lf 7822230220957683957892) (lf 123155906297886) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855784546461073558) (lf 1108003719927611542) (lf 139105000063164)) (node (node (lf 1286173) (lf 125356540198966) (lf 1286173) (lf 1286173)) (lf 69823216672799) (lf 105785658228184424664121374) (lf 3440925))) (node (node (node (lf 4765048839) (lf 3162467) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 15301697636) (lf 1368103) (lf 1368103)) (lf 99135754491495030974873608) (lf 1117020816129425576)) (node (node (lf 7674638256168252833928) (lf 11275534360) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 123709085573321) (lf 8389566549)) (node (node (lf 87421443301523) (lf 15033172003) (lf 87421443301523) (lf 87421443301523)) (lf 1531963) (lf 66526963769417) (lf 8523817057)) (node (node (lf 8117414155484147122316) (lf 15772155968) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4362575905) (lf 123709958095056) (lf 3326251))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 92919941079177) (lf 16912449643) (lf 92919941079177) (lf 92919941079177)) (lf 647245) (lf 139104127590605)) (node (node (lf 46731190509587) (lf 138548666662936) (lf 46731190509587) (lf 46731190509587)) (lf 12550840499) (lf 14698602707) (lf 16712130791)) (node (node (lf 6715326495144419672198) (lf 15033761888) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723839311925) (lf 68725987057749) (lf 3162371)) (node (node (lf 53328528793629) (lf 15436636262) (lf 53328528793629) (lf 53328528793629)) (lf 1614019) (lf 107598382910851810972958756) (lf 3244351)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 123705863938201) (lf 13422805064) (lf 123705863938201) (lf 123705863938201)) (lf 7822338331541218279556) (lf 9076870068535266394310)) (node (node (lf 15944059559941) (lf 3383707) (lf 15944059559941) (lf 15944059559941)) (lf 1417261) (lf 15906480325) (lf 1007733)) (node (node (lf 117108525703317) (lf 138548935098396) (lf 117108525703317) (lf 117108525703317)) (lf 103366241058964) (lf 103367511432038939215151174) (lf 1135045110511911098)) (node (node (lf 32437673631771) (lf 15772057652) (lf 32437673631771) (lf 32437673631771)) (lf 9298010295745849426076) (lf 9298167940976811278492) (lf 3490067))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 136353804124246) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 118210990497927) (lf 66528037642313)) (node (node (lf 96217938927759) (lf 123154966773776) (lf 96217938927759) (lf 96217938927759)) (lf 4228243495) (lf 16040714439) (lf 2056419)) (node (node (lf 30238247673875) (lf 10604118046) (lf 30238247673875) (lf 30238247673875)) (lf 1107989974220062870) (lf 48934106603593) (lf 8523833439)) (node (node (lf 51131384569869) (lf 12214730806) (lf 51131384569869) (lf 51131384569869)) (lf 106115691405495) (lf 123710025162911) (lf 3473695))) (node (node (node (lf 13355786375) (lf 3391845) (lf 13355786375) (lf 13355786375)) (node (lf 10847144907794593103878) (lf 138553766936676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 114912455614661) (lf 909419)) (node (node (lf 10134659219) (lf 10201096216) (lf 10134659219) (lf 10134659219)) (lf 106114751783057) (lf 123709085524113) (lf 7852433461)) (node (node (lf 100615985504407) (lf 917539) (lf 100615985504407) (lf 100615985504407)) (lf 4228341787) (lf 6376104027) (lf 8523620417)) (node (node (lf 86441664234464075638292494) (lf 12885934144) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115557105825) (lf 123709823778976) (lf 3424565))) (node (node (node (lf 92918464454791) (lf 3391859) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104984289445) (lf 16643981424) (lf 128104984289445) (lf 128104984289445)) (lf 1679555) (lf 1135037413930401964)) (node (node (lf 29138736029701) (lf 11275567132) (lf 29138736029701) (lf 29138736029701)) (lf 837769598330101906) (lf 102762974726248130400632900) (lf 16577781943)) (node (node (lf 7896026205551422750854) (lf 1925288) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115557187765) (lf 68725718556701) (lf 3252619)) (node (node (lf 53328528793617) (lf 16643981379) (lf 53328528793617) (lf 53328528793617)) (lf 1613893) (lf 130307766132901) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 106113677861009) (lf 126458065109076) (lf 106113677861009) (lf 106113677861009)) (lf 47834058006599) (lf 9076870068535266164902)) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (lf 11879686309) (lf 15906480269) (lf 974899)) (node (node (lf 99516339626117) (lf 98966650126366) (lf 99516339626117) (lf 99516339626117)) (lf 34638307581975) (lf 103367511432038939215052822) (lf 8389501021)) (node (node (lf 102815008792731) (lf 12080627764) (lf 102815008792731) (lf 102815008792731)) (lf 35738356211743) (lf 69825498701911) (lf 3375385))) (node (node (node (lf 13221798021) (lf 3342685) (lf 13221798021) (lf 13221798021)) (node (lf 99517145063557) (lf 126458870415456) (lf 99517145063557) (lf 99517145063557)) (lf 127008023044231) (lf 136904835915977)) (node (node (lf 927837191354310790) (lf 15771762704) (lf 927837191354310790) (lf 927837191354310790)) (lf 91277957943850287122137102) (lf 1712209) (lf 1859763)) (node (node (lf 30238247673863) (lf 1376291) (lf 30238247673863) (lf 30238247673863)) (lf 66524279136309) (lf 66526963769431) (lf 8523604031)) (node (node (lf 88521223397525) (lf 12885450816) (lf 88521223397525) (lf 88521223397525)) (lf 106115691307167) (lf 1843297) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3539301) (lf 13356032135) (lf 13356032135)) (node (lf 100616656707719) (lf 15435956326) (lf 100616656707719) (lf 100616656707719)) (lf 128106595131529) (lf 1958123)) (node (node (lf 10403111059) (lf 117657945423896) (lf 10403111059) (lf 10403111059)) (lf 797232803100295312) (lf 5839167571) (lf 8121147479)) (node (node (lf 118209782161559) (lf 12080971828) (lf 118209782161559) (lf 118209782161559)) (lf 12819325083) (lf 14832853147) (lf 8389533793)) (node (node (lf 122606352326811) (lf 14228676692) (lf 122606352326811) (lf 122606352326811)) (lf 869299194305052832) (lf 1053968771944571074) (lf 3359031))) (node (node (node (lf 92918464454789) (lf 3375481) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044931881915957412) (lf 16644030584) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1794243) (lf 69826572574799)) (node (node (lf 46731190509573) (lf 10469531676) (lf 46731190509573) (lf 46731190509573)) (lf 33538661720085) (lf 102762974726246480931749908) (lf 16712122600)) (node (node (lf 84628054144109948558278664) (lf 1376382) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139100906021021) (lf 139103322218715) (lf 3375365)) (node (node (lf 53328528777233) (lf 1032259) (lf 53328528777233) (lf 53328528777233)) (lf 46734143692805) (lf 1062977070778040484) (lf 3342661)))) (node (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (node (lf 7084274890716363292816) (lf 138552693194836) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 56629748359175) (lf 66527500755045)) (node (node (lf 918828892453707908) (lf 83572547584016) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992677) (lf 6376005711) (lf 811091)) (node (node (lf 6641530511650192507012) (lf 13087522846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 93696104730989123407757334) (lf 135804653068439) (lf 139105067180253)) (node (node (lf 981871590655615122) (lf 109963377180726) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216705591) (lf 52232909938719) (lf 3522841))) (node (node (node (lf 2617319431) (lf 3342687) (lf 2617319431) (lf 2617319431)) (node (lf 125906229436549) (lf 136354475212896) (lf 125906229436549) (lf 125906229436549)) (lf 40136939708425) (lf 136904835899561)) (node (node (lf 6493974569610265067656) (lf 9664708624) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 62128917192777) (lf 8121131109)) (node (node (lf 30238650327047) (lf 1597475) (lf 30238650327047) (lf 30238650327047)) (lf 35737953542169) (lf 66526426882073) (lf 8523849841)) (node (node (lf 121508719730837) (lf 123158187999296) (lf 121508719730837) (lf 121508719730837)) (lf 864796144030826654) (lf 6510321697) (lf 3309863))) (node (node (node (lf 13745036271621) (lf 3457383) (lf 13745036271621) (lf 13745036271621)) (node (lf 819750800968704134) (lf 917611) (lf 819750800968704134) (lf 819750800968704134)) (lf 8560226109437932765320) (lf 68727060930661)) (node (node (lf 1220629) (lf 10201423896) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 5839151123) (lf 8523800631)) (node (node (lf 100615985488007) (lf 1597608) (lf 100615985488007) (lf 100615985488007)) (lf 1548349) (lf 68725718605909) (lf 8121098305)) (node (node (lf 8191210140627843072142) (lf 15033983072) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 565315) (lf 57731139018789) (lf 3506487))) (node (node (node (lf 92919001391241) (lf 3506553) (lf 92919001391241) (lf 92919001391241)) (lf 385069) (lf 6241787981) (lf 131407344877774)) (node (node (lf 86321931657363) (lf 117658213859356) (lf 86321931657363) (lf 86321931657363)) (lf 93091568007182266614972436) (lf 120960574963908) (lf 2040040)) (node (node (lf 84628054252200188107194376) (lf 13087703092) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115557073053) (lf 139103322218709) (lf 3383707)) (node (node (lf 106113677910173) (lf 123158724870216) (lf 106113677910173) (lf 106113677910173)) (lf 97926681079912863791333380) (lf 57731273482279) (lf 3408201))))) (node (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 123705863954577) (lf 13422690376) (lf 123705863954577) (lf 123705863954577)) (lf 125907571875973) (lf 108203214782563847118569510)) (node (node (lf 7379454313395251101828) (lf 3441021) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1532079) (lf 14832771277) (lf 7584194641)) (node (node (lf 117110136283283) (lf 15771861020) (lf 117110136283283) (lf 117110136283283)) (lf 103366241173652) (lf 1761367) (lf 8523833403)) (node (node (lf 87971199107208) (lf 125356405981236) (lf 87971199107208) (lf 87971199107208)) (lf 139100905971869) (lf 139103053717709) (lf 3326223))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 14362173526) (lf 1351717) (lf 1351717)) (lf 127007486189767) (lf 66528037642341)) (node (node (lf 9961593105863934074886) (lf 13087408144) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218125) (lf 16040730831) (lf 2023651)) (node (node (lf 7822230220957885309060) (lf 125354929586206) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1107989974220161190) (lf 1108007568553853078) (lf 139104999932092)) (node (node (lf 51129237069845) (lf 126456051843126) (lf 51129237069845) (lf 51129237069845)) (lf 69823216607263) (lf 123710025195735) (lf 3473693))) (node (node (node (lf 79187223900077411688054791) (lf 3309923) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 56628540203047) (lf 15772450916) (lf 56628540203047) (lf 56628540203047)) (lf 99135754527523827993837576) (lf 1049465172316979368)) (node (node (lf 1204243) (lf 98966247473176) (lf 1204243) (lf 1204243)) (lf 8781505959783715618958) (lf 123709085573265) (lf 8389566517)) (node (node (lf 100615582834835) (lf 15301640227) (lf 100615582834835) (lf 100615582834835)) (lf 4228358203) (lf 53332287234073) (lf 8523817025)) (node (node (lf 8117414157133615890572) (lf 12885819456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 96716463925156082222497824) (lf 123709958095008) (lf 3440943))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128104447402149) (lf 16913358972) (lf 128104447402149) (lf 128104447402149)) (lf 745551) (lf 139104127590573)) (node (node (lf 46732801122323) (lf 10201579544) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 14430134419) (lf 16712130775)) (node (node (lf 7895918115861830975622) (lf 15302197348) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33538661785629) (lf 53332555767837) (lf 3187075)) (node (node (lf 18144022437905) (lf 1925187) (lf 18144022437905) (lf 18144022437905)) (lf 1630403) (lf 107598678058756990325784612) (lf 3277119)))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 106113677893777) (lf 117661971955796) (lf 106113677893777) (lf 106113677893777)) (lf 8412634141899923931268) (lf 9076870068535266394278)) (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (lf 4094009381) (lf 13758931085) (lf 958547)) (node (node (lf 99516071190661) (lf 10470015004) (lf 99516071190661) (lf 99516071190661)) (lf 1499191) (lf 103366625961301253300994070) (lf 2072701)) (node (node (lf 50029859676187) (lf 12080513076) (lf 50029859676187) (lf 50029859676187)) (lf 1564735) (lf 1826911) (lf 3522835))) (node (node (node (lf 13221601413) (lf 3178845) (lf 13221601413) (lf 13221601413)) (node (lf 99517413531813) (lf 138552827412566) (lf 99517413531813) (lf 99517413531813)) (lf 127007083520135) (lf 136904835916005)) (node (node (lf 113811198828687) (lf 125353990062096) (lf 113811198828687) (lf 113811198828687)) (lf 3154436111) (lf 13893165199) (lf 2056403)) (node (node (lf 47830433718291) (lf 136350046027806) (lf 47830433718291) (lf 47830433718291)) (lf 9076653868811560468630) (lf 66526426882133) (lf 8523833407)) (node (node (lf 85835946946058649289785356) (lf 136351656640566) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115691405471) (lf 123710025097375) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3424613) (lf 10134610055) (lf 10134610055)) (node (lf 100617059377319) (lf 15301853284) (lf 100617059377319) (lf 100617059377319)) (lf 128107132035271) (lf 876643)) (node (node (lf 10403094675) (lf 13087473688) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 941365585509941392) (lf 2023543)) (node (node (lf 118208171548823) (lf 16643981347) (lf 118208171548823) (lf 118208171548823)) (lf 94905178124558541550665754) (lf 6376087635) (lf 8389599345)) (node (node (lf 86441664369572614550798358) (lf 13422362691) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 869299194305052832) (lf 6913040483) (lf 3473717))) (node (node (node (lf 92919001325703) (lf 3473779) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447385737) (lf 16912449648) (lf 128104447385737) (lf 128104447385737)) (lf 1794253) (lf 69826572574823)) (node (node (lf 46730922074117) (lf 98966515908636) (lf 46730922074117) (lf 46730922074117)) (lf 1482805) (lf 102762089264516544363790356) (lf 16577650871)) (node (node (lf 1253401) (lf 1376368) (lf 1253401) (lf 1253401)) (lf 106115557187741) (lf 105181121531399715726917660) (lf 3293443)) (node (node (lf 18143888220177) (lf 16644595832) (lf 18143888220177) (lf 18143888220177)) (lf 46734412161093) (lf 128108474179749) (lf 3178821)))) (node (node (node (node (lf 1409359877) (lf 3424597) (lf 1409359877) (lf 1409359877)) (node (lf 123705863905425) (lf 15772319828) (lf 123705863905425) (lf 123705863905425)) (lf 56630151028807) (lf 9076870067985174806694)) (node (node (lf 9887797121270329483268) (lf 3539327) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685025453) (lf 8707854109071898083468) (lf 1007715)) (node (node (lf 117108525670533) (lf 100066161770526) (lf 117108525670533) (lf 117108525670533)) (lf 93696104730989123407855654) (lf 103367511432038389123694614) (lf 8389369917)) (node (node (lf 120407194820755) (lf 105565330604086) (lf 120407194820755) (lf 120407194820755)) (lf 69823350956087) (lf 53332690001951) (lf 3408153))) (node (node (node (lf 7231862348606289805445) (lf 3211615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229469349) (lf 15033262176) (lf 125906229469349) (lf 125906229469349)) (lf 8486430125394151096454) (lf 136904835915945)) (node (node (lf 26939175837705) (lf 9664593936) (lf 26939175837705) (lf 26939175837705)) (lf 11879702695) (lf 53331750395977) (lf 1728691)) (node (node (lf 47830433718279) (lf 12080021539) (lf 47830433718279) (lf 47830433718279)) (lf 35737953558553) (lf 53332287348761) (lf 69827243532351)) (node (node (lf 103914654638235) (lf 109964048269376) (lf 103914654638235) (lf 103914654638235)) (lf 105015911309471) (lf 6510338141) (lf 3326245))) (node (node (node (lf 1122313) (lf 3359079) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 136354877866086) (lf 127005875314855) (lf 127005875314855)) (lf 128107132035209) (lf 1925347)) (node (node (lf 12013723795) (lf 123155503644696) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 6107603027) (lf 8121147447)) (node (node (lf 100615985488019) (lf 12215189558) (lf 100615985488019) (lf 100615985488019)) (lf 16845889723) (lf 9224371956933029675162) (lf 8389533761)) (node (node (lf 8191075032088930599054) (lf 14362001475) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115624206496) (lf 1876069) (lf 3408183))) (node (node (node (lf 92919001325701) (lf 3408249) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 16912466044) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1925339) (lf 69826438291535)) (node (node (lf 46732801187861) (lf 13087506460) (lf 46732801187861) (lf 46732801187861)) (lf 93089501971846011145191444) (lf 102762974726248130400518164) (lf 16712122600)) (node (node (lf 84628054252200188107210772) (lf 100067638165556) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115557138605) (lf 139103053766869) (lf 3391749)) (node (node (lf 53328528744465) (lf 1597566) (lf 53328528744465) (lf 53328528744465)) (lf 55530236715013) (lf 1044961022799544484) (lf 3227975)))) (node (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 14228111444) (lf 303139) (lf 303139)) (lf 56630687948871) (lf 57731273498697)) (node (node (lf 1171471) (lf 85771570872336) (lf 1171471) (lf 1171471)) (lf 11611185293) (lf 6375989319) (lf 811059)) (node (node (lf 7822122132367603810436) (lf 109961766567966) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 93696104730988573316399126) (lf 1108007568553951430) (lf 139105067180221)) (node (node (lf 981886983952629915) (lf 116560447045686) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823216705567) (lf 69825364418639) (lf 3244315))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (node (lf 810742502202318980) (lf 138553498501216) (lf 810742502202318980) (lf 810742502202318980)) (lf 57729259986953) (lf 128108474212521)) (node (node (lf 7674566190327676371080) (lf 85772107743256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 53331750363153) (lf 8121131093)) (node (node (lf 47832447049751) (lf 13422362659) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023605) (lf 66526426865737) (lf 8523849825)) (node (node (lf 6936696433977169445004) (lf 125357211287616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 860289795624386718) (lf 106389051217826615441096736) (lf 3244331))) (node (node (node (lf 40133315338245) (lf 3506535) (lf 40133315338245) (lf 40133315338245)) (node (lf 1035923583082487942) (lf 1925232) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1044945627757707400) (lf 62129722662989)) (node (node (lf 15944596496403) (lf 15771828248) (lf 15944596496403) (lf 15944596496403)) (lf 3959873587) (lf 14430150867) (lf 7986798679)) (node (node (lf 118208171532423) (lf 13423149128) (lf 118208171532423) (lf 118208171532423)) (lf 33539064504349) (lf 51133398294557) (lf 7584096321)) (node (node (lf 1318945) (lf 15301640259) (lf 1318945) (lf 1318945)) (lf 581699) (lf 59930162274341) (lf 3522871))) (node (node (node (lf 110511187435657) (lf 3539321) (lf 110511187435657) (lf 110511187435657)) (lf 483373) (lf 6241755205) (lf 131407344681134)) (node (node (lf 99516071190675) (lf 123155772080156) (lf 99516071190675) (lf 99516071190675)) (lf 93091568025196665124454420) (lf 120960574963860) (lf 2056315)) (node (node (lf 88520954929289) (lf 109963242962996) (lf 88520954929289) (lf 88520954929289)) (lf 139101174472877) (lf 123709890928797) (lf 3490055)) (node (node (lf 123705863954589) (lf 125357748158536) (lf 123705863954589) (lf 123705863954589)) (lf 117111747322053) (lf 61029808365607) (lf 3457353))))) (node (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 136352864600136) (lf 123708011454623) (lf 123708011454623)) (lf 125908377247941) (lf 128108608643271)) (node (node (lf 7379454317793767399558) (lf 3473789) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1925295) (lf 15906513101) (lf 111225344864161882050265136)) (node (node (lf 86321931657349) (lf 10469900316) (lf 86321931657349) (lf 86321931657349)) (lf 99517749035156) (lf 52232641470535) (lf 16980599003)) (node (node (lf 87971199090824) (lf 126455917625396) (lf 87971199090824) (lf 87971199090824)) (lf 139100905906333) (lf 139103053717661) (lf 3522833))) (node (node (node (lf 13221568645) (lf 3539287) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 15772336214) (lf 55528894341157) (lf 55528894341157)) (lf 113812943986823) (lf 62129454227529)) (node (node (lf 96216999387271) (lf 109960827043856) (lf 96216999387271) (lf 96216999387271)) (lf 8707709976289488437388) (lf 14027448463) (lf 2023635)) (node (node (lf 1237015) (lf 126454441230366) (lf 1237015) (lf 1237015)) (lf 1107989974220161174) (lf 9076798001593970114710) (lf 1139548160517701820)) (node (node (lf 51131384569883) (lf 12214689846) (lf 51131384569883) (lf 51131384569883)) (lf 96111964126363120197550110) (lf 123710025195679) (lf 3522845))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 56628540137479) (lf 15301738596) (lf 56628540137479) (lf 56628540137479)) (lf 99135754527527676485877768) (lf 1117020816129196200)) (node (node (lf 1543675923) (lf 100065759117336) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 123709085556937) (lf 7852564565)) (node (node (lf 118207768879251) (lf 15435874339) (lf 118207768879251) (lf 118207768879251)) (lf 4094124083) (lf 66526963769369) (lf 8523751521)) (node (node (lf 1302559) (lf 136352327729216) (lf 1302559) (lf 1302559)) (lf 106115691421857) (lf 1013431976714698912) (lf 3375413))) (node (node (node (lf 9740205143286557491204) (lf 3539313) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128104984289447) (lf 1032299) (lf 128104984289447) (lf 128104984289447)) (lf 12175328519692063703106) (lf 139104127393965)) (node (node (lf 29139004497941) (lf 86871887822876) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 1744981) (lf 16712130743)) (node (node (lf 7896026205551489900690) (lf 15436415078) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 68723570810909) (lf 68725987057693) (lf 3195139)) (node (node (lf 35736342749209) (lf 917571) (lf 35736342749209) (lf 35736342749209)) (lf 1728707) (lf 107598678076773038304034852) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 123705863938193) (lf 123159530176596) (lf 123705863938193) (lf 123705863938193)) (lf 8412670172895966150788) (lf 8781695141208057757862)) (node (node (lf 42333143965709) (lf 3441023) (lf 42333143965709) (lf 42333143965709)) (lf 3020201997) (lf 15906611405) (lf 958515)) (node (node (lf 117108257235077) (lf 10603487262) (lf 117108257235077) (lf 117108257235077)) (lf 31339772796967) (lf 103367511432038939215151126) (lf 68727732019293)) (node (node (lf 10404369013426501156891) (lf 136351522422836) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35738356244535) (lf 53332690034775) (lf 3178773))) (node (node (node (lf 11074183301) (lf 3244381) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552453) (lf 14362329174) (lf 95119098552453) (lf 95119098552453)) (lf 127008023109831) (lf 128108608659657)) (node (node (lf 927828394321764486) (lf 126453501706256) (lf 927828394321764486) (lf 927828394321764486)) (lf 7449468967) (lf 16040845519) (lf 2056371)) (node (node (lf 30238650343447) (lf 138549069316126) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558581) (lf 48934106603545) (lf 8523735135)) (node (node (lf 85837127663781805736280084) (lf 138550679928886) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691372719) (lf 1008928926708908190) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3457381) (lf 11208417415) (lf 11208417415)) (node (lf 96218610196615) (lf 15435915366) (lf 96218610196615) (lf 96218610196615)) (lf 114912455614601) (lf 1007723)) (node (node (lf 12013707411) (lf 109961363914776) (lf 12013707411) (lf 12013707411)) (lf 106114751766673) (lf 1008921229322190992) (lf 8523817079)) (node (node (lf 100615582834823) (lf 16912449571) (lf 100615582834823) (lf 100615582834823)) (lf 12819341499) (lf 104576584825608357357961242) (lf 8389599329)) (node (node (lf 86441664369572614550765582) (lf 13423370312) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115624304816) (lf 106993846205060452603936802) (lf 3506485))) (node (node (node (lf 110511187370119) (lf 3539315) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289417) (lf 1032304) (lf 128104984289417) (lf 128104984289417)) (lf 1695939) (lf 62129856897103)) (node (node (lf 46732801155093) (lf 100066027552796) (lf 46732801155093) (lf 46732801155093)) (lf 29140480991253) (lf 102762974726248130400632852) (lf 2039929)) (node (node (lf 31337759301641) (lf 16644374648) (lf 31337759301641) (lf 31337759301641)) (lf 139101174472891) (lf 105181121517887267174711324) (lf 3326211)) (node (node (lf 35736342732825) (lf 16912449603) (lf 35736342732825) (lf 35736342732825)) (lf 55530505183301) (lf 130307497435301) (lf 3227973)))) (node (node (node (node (lf 2483101701) (lf 3473749) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454617) (lf 14227996756) (lf 123708011454617) (lf 123708011454617)) (lf 56630687899719) (lf 1908841)) (node (node (lf 918828891648401540) (lf 3244417) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686285) (lf 1695823) (lf 1007699)) (node (node (lf 117110136348821) (lf 105563719991326) (lf 117110136348821) (lf 117110136348821)) (lf 93696104730989123407855638) (lf 122609976631495) (lf 68726792364093)) (node (node (lf 120409073901723) (lf 12214362166) (lf 120409073901723) (lf 120409073901723)) (lf 69823350956063) (lf 69825498701855) (lf 3473689))) (node (node (node (lf 1105927) (lf 3244383) (lf 1105927) (lf 1105927)) (node (lf 125905424130181) (lf 15772418144) (lf 125905424130181) (lf 125905424130181)) (lf 8486466157489704943750) (lf 128108608430249)) (node (node (lf 82209907356971112272592904) (lf 136349106503696) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12819243183) (lf 44535388905489) (lf 1126035161941164210)) (node (node (lf 47832447000599) (lf 12214255651) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023607) (lf 66526426882121) (lf 115457101795695841518534718)) (node (node (lf 103914654638229) (lf 116561118134336) (lf 103914654638229) (lf 103914654638229)) (lf 105015642808479) (lf 53332690051105) (lf 3211559))) (node (node (node (lf 13745036271623) (lf 3408231) (lf 13745036271623) (lf 13745036271623)) (node (lf 127004935774343) (lf 138553901154406) (lf 127004935774343) (lf 127004935774343)) (lf 1044949476249747652) (lf 2056427)) (node (node (lf 12013756563) (lf 125354526933016) (lf 12013756563) (lf 12013756563)) (lf 3691421747) (lf 5704933395) (lf 8523800679)) (node (node (lf 118208171532435) (lf 12886278208) (lf 118208171532435) (lf 118208171532435)) (lf 12550824091) (lf 1810525) (lf 8389402689)) (node (node (lf 8191210140627843104918) (lf 14362894422) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115489988768) (lf 57731139264549) (lf 3424567))) (node (node (node (lf 110511187370117) (lf 3449251) (lf 110511187370117) (lf 110511187370117)) (lf 1044931881915957384) (lf 1053962173398220994) (lf 69826438291503)) (node (node (lf 46732801122309) (lf 109961632350236) (lf 46732801122309) (lf 46732801122309)) (lf 93091568025198314593337380) (lf 121510330785941) (lf 2040054)) (node (node (lf 84628054252196339615170568) (lf 105565196386356) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115557138589) (lf 139103053766813) (lf 3416479)) (node (node (lf 53330676293657) (lf 116561655005256) (lf 53330676293657) (lf 53330676293657)) (lf 55531042086981) (lf 1062975421309026468) (lf 3342663)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3408215) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 319523) (lf 123159664394326) (lf 319523) (lf 319523)) (lf 56630687883271) (lf 66528037642343)) (node (node (lf 17043571204103) (lf 86871082516496) (lf 17043571204103) (lf 17043571204103)) (lf 15906218149) (lf 7449862223) (lf 679987)) (node (node (lf 7822230220957885309074) (lf 116558836432926) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 105015642841239) (lf 999917328870719638) (lf 139104127525053)) (node (node (lf 981886983818403986) (lf 117659958689846) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638307647519) (lf 52232641437727) (lf 3326235))) (node (node (node (lf 2617434119) (lf 3408225) (lf 2617434119) (lf 2617434119)) (node (lf 1026915284316102788) (lf 15033417824) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 57729259970569) (lf 136904835670185)) (node (node (lf 7674638256168252850316) (lf 86871619387416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452263) (lf 62127843385361) (lf 8121131061)) (node (node (lf 47832446984199) (lf 14227767331) (lf 47832446984199) (lf 47832446984199)) (lf 66524279119897) (lf 48933972287513) (lf 8523849793)) (node (node (lf 8117414157133615939732) (lf 126456722931776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1581121) (lf 123710025212065) (lf 3260715))) (node (node (node (lf 40133852209157) (lf 3539303) (lf 40133852209157) (lf 40133852209157)) (node (lf 1035927981531652230) (lf 16643981419) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1044949476249747592) (lf 62129722662957)) (node (node (lf 46730922074131) (lf 10201464856) (lf 46730922074131) (lf 46730922074131)) (lf 3691405331) (lf 14698586323) (lf 7986798647)) (node (node (lf 118209782210711) (lf 14228455508) (lf 118209782210711) (lf 118209782210711)) (lf 35738221977645) (lf 68725718605853) (lf 14167666970339222224960)) (node (node (lf 18144022470681) (lf 15302418532) (lf 18144022470681) (lf 18144022470681)) (lf 680003) (lf 107598678076773038304280644) (lf 3473723))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318609442) (lf 7315628109) (lf 7584211053)) (node (node (lf 117108257235091) (lf 125354795368476) (lf 117108257235091) (lf 117108257235091)) (lf 93091568025198314593222676) (lf 117112082825364) (lf 8523849851)) (node (node (lf 720660063086346376) (lf 116560312827956) (lf 720660063086346376) (lf 720660063086346376)) (lf 139101174472861) (lf 139103322218701) (lf 3178761)) (node (node (lf 106113677910169) (lf 126457259802696) (lf 106113677910169) (lf 106113677910169)) (lf 125907840344261) (lf 108203214782563847118798918) (lf 3490121))))) (node (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 106113677893785) (lf 138551887888456) (lf 106113677893785) (lf 106113677893785)) (lf 125908377182341) (lf 127008828350631)) (node (node (lf 7379454317793767399556) (lf 3359103) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 128655344124076) (lf 14832738501) (lf 974965)) (node (node (lf 99516339658901) (lf 136349911810076) (lf 99516339658901) (lf 99516339658901)) (lf 846776247694688404) (lf 52232641372183) (lf 16980598971)) (node (node (lf 17044376608787) (lf 12080472116) (lf 17044376608787) (lf 17044376608787)) (lf 7084401006900703232156) (lf 139103053652125) (lf 3424531))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275589) (lf 14362214486) (lf 55528894275589) (lf 55528894275589)) (lf 127008023060679) (lf 66527500738633)) (node (node (lf 113809185431687) (lf 117657408552976) (lf 113809185431687) (lf 113809185431687)) (lf 1433647) (lf 14966972615) (lf 2023603)) (node (node (lf 17044108140563) (lf 10604077086) (lf 17044108140563) (lf 17044108140563)) (lf 1107986125593821334) (lf 53332287348821) (lf 139104060407996)) (node (node (lf 51131384602653) (lf 15772074038) (lf 51131384602653) (lf 51131384602653)) (lf 96114251527134608856825886) (lf 123710025162959) (lf 3440927))) (node (node (node (lf 11208302727) (lf 3375461) (lf 11208302727) (lf 11208302727)) (node (lf 10846928735012479320070) (lf 136354743648356) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 99135754527527676485861384) (lf 893035)) (node (node (lf 82814444134824463330082835) (lf 105563317338136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783081) (lf 123709085556881) (lf 7852564533)) (node (node (lf 87421443301511) (lf 1925155) (lf 87421443301511) (lf 87421443301511)) (lf 8254890043) (lf 66526426767385) (lf 8523751489)) (node (node (lf 52231030448159) (lf 138551351017536) (lf 52231030448159) (lf 52231030448159)) (lf 106115691323553) (lf 123709957996704) (lf 3391797))) (node (node (node (lf 84122371432583) (lf 3359091) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318121808009) (lf 1925246) (lf 97318121808009) (lf 97318121808009)) (lf 1695949) (lf 1067481769849749676)) (node (node (lf 46731190542357) (lf 10469269532) (lf 46731190542357) (lf 46731190542357)) (lf 12282388627) (lf 51132995510293) (lf 16577781975)) (node (node (lf 7896026205551489900678) (lf 1376363) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 95509714830349899919622172) (lf 51132995575837) (lf 3227907)) (node (node (lf 53328528793625) (lf 1597552) (lf 53328528793625) (lf 53328528793625)) (lf 1859779) (lf 130307766132933) (lf 3522881)))) (node (node (node (node (lf 106662426886276) (lf 3375445) (lf 106662426886276) (lf 106662426886276)) (node (lf 123708011454621) (lf 125358553464916) (lf 123708011454621) (lf 123708011454621)) (lf 1630279) (lf 9076843046387410583718)) (node (node (lf 24740957888517) (lf 3473791) (lf 24740957888517) (lf 24740957888517)) (lf 7315365933) (lf 14832738445) (lf 974931)) (node (node (lf 117110136316053) (lf 11275583518) (lf 117110136316053) (lf 117110136316053)) (lf 31339772698647) (lf 103367511405016791359471638) (lf 68727731888189)) (node (node (lf 10404369013426501148690) (lf 138550545711156) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738356211759) (lf 53332690001999) (lf 3211543))) (node (node (node (lf 13221666949) (lf 3277149) (lf 13221666949) (lf 13221666949)) (node (lf 125905692598437) (lf 125359358771296) (lf 125905692598437) (lf 125905692598437)) (lf 118211393151111) (lf 128108608659625)) (node (node (lf 927837190414786694) (lf 9664552976) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228243471) (lf 14966972559) (lf 1859795)) (node (node (lf 47830836387863) (lf 10604232734) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813337) (lf 53332287348809) (lf 8523735103)) (node (node (lf 85837127663781805736230924) (lf 12214845494) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115691372703) (lf 1004422578034032798) (lf 3227941))) (node (node (node (lf 13355901063) (lf 3506533) (lf 13355901063) (lf 13355901063)) (node (lf 127005338443943) (lf 15772467302) (lf 127005338443943) (lf 127005338443943)) (lf 128106595147913) (lf 1941739)) (node (node (lf 14161191059) (lf 116558433779736) (lf 14161191059) (lf 14161191059)) (lf 106114751733905) (lf 1728595) (lf 8121147495)) (node (node (lf 118207768879239) (lf 1032227) (lf 118207768879239) (lf 118207768879239)) (lf 12685107355) (lf 14967087323) (lf 8389599297)) (node (node (lf 88521357615255) (lf 14227767363) (lf 88521357615255) (lf 88521357615255)) (lf 106115624304800) (lf 15504023779) (lf 3522869))) (node (node (node (lf 110512261111943) (lf 3252619) (lf 110512261111943) (lf 110512261111943)) (node (lf 792726454291169416) (lf 138555109113976) (lf 792726454291169416) (lf 792726454291169416)) (lf 1794255) (lf 62129856897071)) (node (node (lf 29139004465157) (lf 105563585773596) (lf 29139004465157) (lf 29139004465157)) (lf 31339638464533) (lf 102762974708232082422267924) (lf 113643491687329514818043960)) (node (node (lf 84626873552489231146975240) (lf 16912810108) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 139100906021045) (lf 123709890978005) (lf 3350935)) (node (node (lf 53328528777241) (lf 16913031292) (lf 53328528777241) (lf 53328528777241)) (lf 55531042054213) (lf 1062977070778040516) (lf 3260741)))) (node (node (node (node (lf 4630585349) (lf 3490133) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454609) (lf 136353669906516) (lf 123708011454609) (lf 123708011454609)) (lf 47833655336967) (lf 62129454243941)) (node (node (lf 918828892453732493) (lf 3342721) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906250925) (lf 5436465223) (lf 1007667)) (node (node (lf 117110136283269) (lf 10603749406) (lf 117110136283269) (lf 117110136283269)) (lf 93696104703966975552176150) (lf 122609976533143) (lf 114852565098911132447113276)) (node (node (lf 837756402579759250) (lf 13087719478) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576148511) (lf 69825364451415) (lf 3490073))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 15033303136) (lf 125906229502117) (lf 125906229502117)) (lf 1646665) (lf 136904835899593)) (node (node (lf 114910844690577) (lf 138548129792016) (lf 114910844690577) (lf 114910844690577)) (lf 16040468655) (lf 62127843418129) (lf 8389599349)) (node (node (lf 47832446984211) (lf 12885426211) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136281) (lf 48934106505241) (lf 8523849849)) (node (node (lf 121506572181645) (lf 117660629778496) (lf 121506572181645) (lf 121506572181645)) (lf 864796144299327646) (lf 6510338081) (lf 3227943))) (node (node (node (lf 40133852209159) (lf 3424615) (lf 40133852209159) (lf 40133852209159)) (node (lf 127005875364007) (lf 15436071014) (lf 127005875364007) (lf 127005875364007)) (lf 936859236700815496) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 126454038577176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 6107619411) (lf 8523800663)) (node (node (lf 118209782145171) (lf 1376323) (lf 118209782145171) (lf 118209782145171)) (lf 9224227824150620029082) (lf 53332555817045) (lf 8121098337)) (node (node (lf 8191210140627843104910) (lf 15033172035) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1597507) (lf 55531981545509) (lf 3473719))) (node (node (node (lf 110512261111941) (lf 3473785) (lf 110512261111941) (lf 110512261111941)) (lf 1044931881915941000) (lf 1679437) (lf 131407143362735)) (node (node (lf 83417800140907063963435012) (lf 116558702215196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 93091568025198314593337364) (lf 121510330671253) (lf 16712122600)) (node (node (lf 84628054252200188107210760) (lf 12080144436) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 139101174472885) (lf 123709890928845) (lf 3547567)) (node (node (lf 88521357631641) (lf 117661166649416) (lf 88521357631641) (lf 88521357631641)) (lf 55531042021381) (lf 1892455) (lf 3375433)))) (node (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 125358687682646) (lf 417827) (lf 417827)) (lf 98531217785703672605851654) (lf 62129454243913)) (node (node (lf 25840603766799) (lf 11275468816) (lf 25840603766799) (lf 25840603766799)) (lf 12684992653) (lf 14027448519) (lf 111830139851395718072385586)) (node (node (lf 7822230218758660702340) (lf 117658348077086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 105015642742935) (lf 1108007568553951382) (lf 139105000063196)) (node (node (lf 981886983952621714) (lf 123157516910646) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216672815) (lf 69825364418591) (lf 3375389))) (node (node (node (lf 4764917767) (lf 3514795) (lf 4764917767) (lf 4764917767)) (node (lf 1026919682631049348) (lf 126459138850916) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 99135754527527676485877828) (lf 1117020816129425608)) (node (node (lf 7674638256168252850312) (lf 10200834072) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226767) (lf 62128917192721) (lf 8389566565)) (node (node (lf 84022336846697872777953286) (lf 14362001443) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524816023577) (lf 66526426865689) (lf 8523817073)) (node (node (lf 8117414157133615939724) (lf 12885778496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356260897) (lf 123710025113761) (lf 3309867))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824421) (lf 16644923512) (lf 97318121824421) (lf 97318121824421)) (lf 1044949476249731208) (lf 68726792429645)) (node (node (lf 29139004465171) (lf 136349643374616) (lf 29139004465171) (lf 29139004465171)) (lf 12282405043) (lf 14295916691) (lf 7986667575)) (node (node (lf 118209782145159) (lf 14362673238) (lf 118209782145159) (lf 118209782145159)) (lf 35738221977629) (lf 53332555767885) (lf 14167657960940944228416)) (node (node (lf 18144022470673) (lf 15435874371) (lf 18144022470673) (lf 18144022470673)) (lf 811075) (lf 107598678076773038304280612) (lf 3277117))) (node (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433773) (lf 100344827939109294114897932) (lf 62129856946257)) (node (node (lf 99516339626131) (lf 126454307012636) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 990909030104334484) (lf 8389615707)) (node (node (lf 87971199107220) (lf 117659824472116) (lf 87971199107220) (lf 87971199107220)) (lf 103915996946589) (lf 123709890863261) (lf 3326217)) (node (node (lf 123705863954585) (lf 13422649416) (lf 123705863954585) (lf 123705863954585)) (lf 125908377215173) (lf 108203214782563847118798886) (lf 3539273))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x29d620a852f0a11 0x29de4d1861d1351 0xc8619086a70651 0xc22194c2df0649) (w 0x143253cc1110462 0xc0c4c64a7b89a2 0x18d422c4a7d8d92 0x2126440884888b3)) (q (w 0x142e288868f0a15 0x14463c887791036 0x29fe2c9853302ee 0x2a062c985330a15) (w 0xb5436480ed05ed 0x2a161ba83029507 0x1f42543c8891035 0x2a2e3c88a899112))) (q (q (w 0x2a3616a8173062a 0x1eb41144a8f81da 0x2a4600087610ec6 0x2a4e09a852d02e5) (w 0x6c60d880cb032d 0x143454aca870f21 0x1a4434e850c952f 0x1c7c35584fa9533)) (q (w 0x4ec16a83149537 0x134429484ec953b 0x221e4448886953f 0x1b7c294813b0a1d) (w 0x1a942914aa189a2 0x169c210851d8a3a 0x45c20084fc8a47 0x2a02552c6ab1547)))) (q (q (q (w 0x1a8438f4a81825e 0x24b2554c6f5154f 0x2aae51d89c7040a 0xa1a556c1ff0305) (w 0x60a1d5c3ab0762 0x172c2fe4aaf83fa 0x2ace08784fa9563 0x254455ac63d0df1)) (q (w 0x203a55bc98d12f6 0x271255cc81b1112 0x2aee51c892b040a 0x2af610a81fd1241) (w 0x222441d4abf8306 0x2b0e55c84ee9583 0x134435d852b0a12 0x1de4433869e958b))) (q (q (w 0x2b1e31886f090cf 0x26e23e4c8750f91 0x7fc48a4abf957e 0x24560c18abf042a) (w 0x27e44b08ab51471 0x21644318820957f 0x2b2e54487c49593 0x26ac566cab51331)) (q (w 0x2b4634c85e2959f 0x243a567cacf12a5 0x2b4e495891b156a 0x26ea56ac8811021) (w 0x2b5e4aa89c50c72 0x206a56cc63b0bdd 0xbe2560c5bb1582 0x109c2904adb8662))))) (q (q (q (q (w 0x204e43a881295bb 0x2b7e0d784f10f42 0x1472570c3fb09f1 0x1b445624ae38852) (w 0x2b963838356958b 0xc0a09fc78f027d 0xb2c143478f8d4e 0xabc155831295cf)) (q (w 0xabe16a8ada8557 0xbce17e868d05e5 0x1bda17ec6e31459 0x43c0c04adb8dca) (w 0x26440878a1a95d3 0x2bb6119830095d7 0x2bbe4c5810f1429 0x11943df88371011))) (q (q (w 0x1b8c37a4af184fa 0x2bd6128832695e7 0xc0a57bc6e50de9 0x18f437b4af985c6) (w 0x2bf61bb872295f7 0x13ae275868b09e5 0x1554279c3590e45 0x9f43b787c095ff)) (q (w 0x1f1c44088728f83 0x2c0e26d84fa9603 0xebc582c2510641 0x2c261c18722960f) (w 0xa1a585c6d714e1 0x161427d4b0d8e0e 0x116c240845c961f 0x2c4e14882869623)))) (q (q (q (w 0x3a58ac8810f8d 0x20fc3e649eb93d6 0xbe458cc817162f 0x1b2416a832d09de) (w 0x213443188149637 0x2c7e2f184ef163b 0x2c8646e862311a9 0xc82591c3830605)) (q (w 0x20fc40b4b258496 0x287410a89b6902f 0x8240fb8920964f 0x2ca632b872683ef) (w 0x214a595cad510e5 0x1acc19348539112 0x1c142a94b2d8d4a 0x2cc61698326965f))) (q (q (w 0x29c4599c74714d1 0x2cde34e84ee966b 0x9d23dfc7bf04f9 0x2c2259cc63504aa) (w 0x8ac13b4b3b8b02 0x1a843914b3d8596 0xc543ba87d2967f 0xabc19882d50f8e)) (q (w 0x9d23bac6d30d7a 0x5a4143804d058e 0x2cf659e80d305c2 0x2c8a48cc919001d) (w 0xdf41ea4b2385be 0x1ec0c14b41840e 0x2d1608281849687 0x207a5a3c3ff0be5)))))) (q (q (q (q (q (w 0x2d2e4468b4990ea 0x1d9a3eac8750fa9 0x43dd8b4d90de 0x17cc14e8668969f) (w 0xe041434b518bde 0x2d34402436f86de 0x1c225a6c4650002 0xb9c35a832506a6)) (q (w 0x2d4e16a82f48e13 0xc125aac86f1009 0x1b843794b5785be 0x2d6e2c8850896b3) (w 0x22043fc4b5d8dae 0x2d8621f8b5f9022 0x17c25b1c6610bdd 0xb541894b658cc2))) (q (q (w 0x2da636c832d16cf 0xdc61b88385050d 0x17721c2c76f0ed9 0x20fc411476d8d32) (w 0x2be25b5c7d90edf 0x3fc5914af981fe 0x2dbe172828696db 0x1ad25b4c39316d1)) (q (w 0x3cc2764b718e0a 0x26ca5b9c6c90ac6 0x14225bac9bb07de 0xd641e84b778dbe) (w 0x2dee3a889c296f3 0x2df64d086591351 0x142a5bbc4d116ed 0x1b7c54e4b7f96d6)))) (q (q (q (w 0xc5a5c0c32f153b 0x4bc53f4b8396d6 0x1ff641f87fc94ff 0x1e625c2c73b14d9) (w 0xde41d547998eee 0x2e1e0fc83d507a6 0x23aa5c4c3ef09d1 0x204c44148eb81ce)) (q (w 0x1da43b380009107 0x1da63a88a6c8ecf 0x1b5c2768ab916b5 0xacc1e64b5b89a2) (w 0x1a742764b8b8572 0xacc1e84b8d85f2 0xfbc4c14b8f8572 0x4940b94b9192f6))) (q (q (w 0x95c5b783249727 0x2e5e16f8300972b 0xa1a3edc7770fb5 0xb5417c4b99849e) (w 0x1f3a5cdc0ed065e 0x2d3c13e47778eee 0x2d3e11b8b968f9f 0x11923ddc7bb04f9)) (q (w 0xda41434805900a 0x21864318860973b 0x2e7e1f78625087d 0x1e4a5d0c75b14d9) (w 0x1fe23e3c7c71102 0xa641814ba39092 0x1b2407682f8974b 0x4b41d08a8e974f))))) (q (q (q (q (w 0xe0c4824ba98db2 0x1fee43187fa9757 0x3b44754bad8f2a 0x35606a82e891d7) (w 0x227a174cb5f09dd 0x198c2f84b5f80be 0x1b640968318975f 0x2ec656a87928633)) (q (w 0x1d863b187610001 0xc623b1c74514d5 0x2a1c3e243198742 0x2a4c54a850e9767) (w 0x2ed626886df026a 0x5ca5dbcb830a1d 0x13b25dcc4ed1762 0x79c53f4bbb9762))) (q (q (w 0x2ef6097891294ff 0x5e25dfc4070be5 0x1f4418b40e981d2 0x2c5c17b47798ef2) (w 0x2c5e34387d18f2e 0x14025e0cbad02ed 0x36427f4bc3880e 0x1b242b18b5a978b)) (q (w 0x1b7c5db4bc781e6 0x2f26039895e976f 0x2f2e2ef8b1d09d9 0x6125e6c4db0a3d) (w 0x2dac2874bcf80fa 0x2e725e8c6df0636 0x2b2c17b4b9d86e6 0x2f56444884697a7)))) (q (q (q (w 0x2f5e1d0813b17a1 0xeea5dac52d1769 0xa041ea83cd040a 0xb411e829104fe) (w 0x1a4c39a4bd98606 0x167c2854bdb8bfa 0x17f25eec537082a 0x2e725efc50f0d32)) (q (w 0x2f861e983cf0592 0x2a7a5f1c0e711d9 0x1a9427c4be58ad2 0x2fa62bc8be78dea) (w 0x1a9c39085e90601 0x2fae37c86f50d42 0x1c8435682910601 0x2a540b84bed852e))) (q (q (w 0x2f6411b83aa97df 0x11125ecc301079e 0x15a42764bf1897a 0x6240c58af097e7) (w 0x2fde5d8817097eb 0x1cd25fcc8751119 0x58a5a5ca7b1696 0x13ba5fdc0050006)) (q (w 0x2fde0ee80e717ee 0x146a5fec5a70a35 0x14825ffc4e10b46 0x1bac0ab8c0189c6) (w 0x30160ab89ea9807 0x13b2603c59f14e1 0x2e72604ca7b1572 0xa1a605c37714c6))))))) (q (q (q (q (q (q (w 0x5c21bcc36b06f2 0x1b142774bbb9776 0x303e4dd8b75181b 0x143a608c6370ded) (w 0xc02609c6031592 0x305614082e1047a 0x11145d6cbad02e1 0x30664408854982f)) (q (w 0x306e0278051064d 0x110a60ec4a90cf5 0x19d45784c1f9746 0x173c3054c218ce6) (w 0x11e02381829847 0x14a454f8ab90a1d 0x309626886db082a 0x42c0c280230609))) (q (q (w 0xc6c34e8512984f 0xc6a614c7d71042 0x22343eb87350d2e 0x215c42c887510c6) (w 0x20fc42d86008d2f 0xde2411c8230d36 0x30ae1e983d5075a 0x1b6c287882317a1)) (q (w 0xeac1b98bd89047 0x167c6144bd1840a 0x17225ecc3a10276 0x17fa614c57d098a) (w 0x62c2a646978d2e 0x220e4418716985b 0x213a425c8751095 0x2c742ee4c2f907e)))) (q (q (q (w 0x30ce32b87209863 0x6b441388890f3d 0x209e26b818b185a 0x1cd45fccbf910ad) (w 0x21664318858985b 0x171a408cc191021 0x2ecc17d4c198b52 0x136416c80df0a26)) (q (w 0x27404f87ce986b 0x72c0e68189030e 0x167c496409d83be 0x21320c4ca2b14e6) (w 0x840bf47cf90c6 0xacc1e9484d8306 0xdcc5ce83ab186f 0xf5416683aa9873))) (q (q (w 0x2a41614c3b879e 0x2e7461c83ab0592 0xc0a61ccc3b06e6 0x3643918c3d8d5a) (w 0x30fe27484ef0aaa 0x88c3568c330bc9 0x21c22f2c3090606 0x160408d4c33950e)) (q (w 0xc00487230af2 0x310e1d482869883 0x13b2303c6070e11 0x13412c47099656) (w 0x28543358a1084b3 0x289c20a8a02988b 0x178c5ea881a988f 0x172c20a83ef0a1e))))) (q (q (q (q (w 0x2c4e15a8b1297ab 0xf54181830905c2 0x312e08784fc9893 0x29a2626c6b10601) (w 0x31465388c4f8e72 0xf4a629c4bd088d 0x12142e44c55856e 0xe161c2800098af)) (q (w 0x6b40d7808b17e9 0x168c28e408b83be 0x31661c583ce835b 0x316e4d4813b1251) (w 0x72a62ec2390609 0x1e9c27784e90346 0x207c4448875101e 0x14a41f7850d1036))) (q (q (w 0xc8a0d1c6c509a2 0xae419342bd857a 0xa1c3d3c2df0652 0x17fa40dc6a10e0e) (w 0x2e94182481f8b96 0x1400181689113 0xa742be8666974b 0x1a84390872317d6)) (q (w 0x317e37a86a70602 0x1f9a174c2e90885 0xaec0ec47e78fd2 0xc8215dc3b50642) (w 0x172c3004c618566 0x304a631c6db082a 0x304e36b866b082a 0xc1427e83ff0479)))) (q (q (q (w 0x207e616881e98cb 0x178a616c5371409 0x5c434c8797185e 0x30be0ee86c517ee) (w 0x5960b3800902c9 0x59e10283ab07a5 0x58c633c04d0645 0x31ae2948a7a98d3)) (q (w 0x13ea42bc87510ad 0x162c2e14c6d8af2 0xdec1b6828698df 0x31ce3098a5298e3) (w 0x31d636480f317e5 0xe2613f82830711 0x1822639c40f18e5 0x31841e94c778b9e))) (q (q (w 0x13446044c61875a 0x31e63358a529813 0x61463dc02509f9 0xc8263ec6a5021a) (w 0x1fa43d54c7f875e 0x32062aa8c6e8f57 0x1fb2585c6d11615 0x1fb61fc846516aa)) (q (w 0x1d0c5aac75914d9 0x1d3c3ac8a6a9907 0x22242f68666990b 0x2a6c3598489060a) (w 0x43c2bc8ab30a02 0x2acc3278a9a9567 0x26b2559c10f0af2 0x17d2643c92d0276)))))) (q (q (q (q (q (w 0x1c82644c71f0d52 0xc0c62486ad0c9e 0x29ca624c377079e 0x268a645c74b0e7e) (w 0x1c8a646c9250276 0x2922647cbed161a 0x8f2648ca0707de 0x19e2649c0290536)) (q (w 0xf8c21a46798ca2 0x10ce1f18432886b 0x10322e8c3e70ba1 0xf84204440d87c2) (w 0x102e1f0840a8813 0x199a33dc6510cf5 0x193c33446678c9e 0x325637283288cd3))) (q (q (w 0x35264bc6e30de1 0x194460e40d586aa 0x19460838a8486ab 0x922123c21d048d) (w 0xf641fc4249843a 0x107e1ed841e87f3 0x8a22e6c64b0b99 0xcbc54142298436)) (q (w 0xabe35e82ae9507 0x2ce20acc159160d 0x1b245cd4a8580de 0x2b1e3708ac6960f) (w 0x29d259cc61b18c5 0x1aec53e4a758db6 0x2e6e0978bdc94fb 0x2fb25eec6c117e5)))) (q (q (q (w 0x1b645ec43818702 0x2d6e2938b5a97b3 0x2e525d4c32f1751 0x80461d4b958dd2) (w 0x2a3e1978a8e97db 0x209a5edc6d517b5 0x187c60948278b32 0x304e3248c2097e7)) (q (w 0x1a5a60ec2011871 0x39c61746978dba 0x2f5636d8bd49843 0x2548c21b1521) (w 0x1d94000476b8ed6 0x1d963b9801c8003 0x10a00ec7710039 0x1e1c06340438ef6))) (q (q (w 0x1dce3c480c68ee3 0x9f2063c78b018d 0x1f0c158427d8f7a 0xd2e3ee834a8563) (w 0x11923bdc80108c9 0x201c23247879006 0x1e2e40484648f13 0x11fa232c80b08c9)) (q (w 0x20a42a6447f901a 0x1ef642285cc8a9b 0x17323e1c8430b99 0x21a434f45cd9082) (w 0x2006436869e8fbb 0x1d9234fc86b0d3d 0x22042a647659102 0x1f7644087dc8a9b))))) (q (q (q (q (w 0x1dc223fc86308fd 0x20fc3cb477190ea 0x10e41f80428f2f 0x1e923b9c83f0ee5) (w 0x1fa43c247a58fd2 0x31e3f480c68f0b 0x17323bdc87d0ef5 0x21fc00045cd90fa)) (q (w 0x1e1e43f87868003 0x1eda3d7c86f0f5d 0x21bc3f947b790de 0x1fbe42f87ee8fd3) (w 0x1e2213ec85f04f9 0x20dc3b5478990be 0x1e2e41b878a8ed7 0x1eca3c1c7e50f05))) (q (q (w 0x1f943ce47b38fca 0x1dfe3f2877e8f3b 0x3a236c46d001d 0xf8400743e587ca) (w 0x1f9649c800e87c3 0x3a1ebc3d7001d 0xf9c00743e387c6 0x11a6234800e87cf)) (q (w 0x3a238c471001d 0x277400747f392b2 0x201e4e6800e9007 0x3a404c9d1001d) (w 0x27cc007480b93de 0x20a64f3800e901b 0x3a41bc9d5001d 0x2784007483f932e)))) (q (q (q (w 0x210e465800e9083 0x3a422c9d9001d 0x228c007485f92f2 0x3e479800e90c7) (w 0x11d2006c00d08e9 0x2c23a4007800e 0x11d611087bc8017 0x17323dec2210f85)) (q (w 0x2e5419045cd8442 0x21a62938bc68f87 0x2f52435c2df1679 0xd84484486d8c36) (w 0x8c11e486f86be 0x27aa43ac3051112 0x297c003800b001a 0x5340a183e090fb))) (q (q (w 0x5340a189ea90ff 0xe4409d83149103 0x94c374860e9147 0x23ce3ed83149197) (w 0x24e633382a10e45 0x13ec28084890d56 0x8fa4acc5791536 0x18d454282730522)) (q (w 0xcc454e497984aa 0x2c0417b49978742 0x27461718304939b 0x10544c249d58466) (w 0x105c3b349d992f6 0x2776286850b09b2 0x27862ce85990f15 0x279e4c5866b1309)))))))) (q (q (q (q (q (q (q (w 0x27be52583ef1411 0xe561ca8391135d 0x53443f83e308b5 0x8c418249f38286) (w 0x260a5cac2df167b 0x29b25e3c98b0c46 0x26a25eaca4b0c46 0x27ea617c9a10c46)) (q (w 0x29ea61cc6230c52 0x294261dc6d10a56 0xf92631c6190c46 0x1c7a596cb2d04a2) (w 0x137c1f049399272 0x1ae435e89829933 0xfdc0448ade9937 0x2f4c54e4adf8d8a))) (q (q (w 0x32761c8832d05aa 0xf3c16482cd1885 0xeb41e94c4387aa 0x310c63882c9193f) (w 0xad415f80b89943 0x329601683009947 0xa1c60acc1505c2 0xf541e78381056a)) (q (w 0x134c5a64ca79892 0x39c2754ca989aa 0x5e45d884ea9957 0x123414e8666995b) (w 0x1a9c39087230602 0x2cdc17b448d8d42 0x2c3259bcb1515aa 0x2c363938723052e)))) (q (q (q (w 0x8f2653c377194d 0xc04181802d053a 0x32be39387230d5a 0xb3616682c9050d) (w 0x1482658c1290ecd 0xb7418a4cb38d56 0x2e4a65bc129196b 0xebc4974b9383b6)) (q (w 0x1a3c18a4cb9935e 0x2b5454484ed0d3a 0x4b40b987930f22 0x122e24580989977) (w 0x2b8265ec42508ad 0x1b542fe4cbf8b06 0x109c52985cb0cd6 0x2c4064cc1881e))) (q (q (w 0x17f2661ca67000e 0xf2a662c5cb0cd6 0x4c46584cc7875e 0x332609683149963) (w 0x1772571c15b15c5 0x276c4f68ccb8cb2 0x1f8a666c3d907be 0xe9e1a183a704fa)) (q (w 0x30123f1c38b07a1 0xf642744c0582be 0x109c28d4ccf87ba 0xb7c1814cd18dce) (w 0xfe01f860099a7 0x32a243bc7cf10ed 0x333c27684eb07ea 0xddc1ba890899ab))))) (q (q (q (q (w 0x33661bb8cd299af 0x21ea01fc03d007d 0x1bbc0bb8cdb8f32 0x337e2e585dc99bb) (w 0x15b2670c377172d 0x1d9c41780dd01b6 0x1c8a06dc8050f12 0xc1e183856d8d5a)) (q (w 0xfa671c47d0bb9 0x1c7a672c6cf0b96 0xc41f04ce78cae 0x33ae26d8adc99d3) (w 0x1772194c6eb0651 0xc5a676c6470c96 0x121c2c44cef825a 0x341f14cf189fa))) (q (q (w 0x1c005883699e7 0xf3267aca25001a 0x301428f4cf7875a 0x22246324cf98dd6) (w 0x319655182e30206 0x1bac214815f0a41 0x33f61f9844299f7 0x334267fc70510f9)) (q (w 0xe2c1e64cd189b6 0x13f4243840a9a03 0x140818d0389f6 0x341e0058ce89a0b) (w 0x330a684c7db10b9 0x203a661ca67001a 0x21246764d0b90ce 0x1f643cb816e9a1b)))) (q (q (q (w 0x2f841608b9c9a1f 0x2f861008bed183a 0x177260ec4310a41 0x2f844594d119092) (w 0x10a46794be194b6 0x2c4144cf38842 0xf8a689ca5b001a 0x2c442664d158206)) (q (w 0x194c2e84d1788ba 0x117401284548ba3 0x329665283028ca7 0x34663ad875514d5) (w 0x14725bdcb7b138d 0xf9268dc42902be 0x4b448f4d1d89c6 0x3486251867a9a3f))) (q (q (w 0x1afc1f6865f0bb9 0x348e244840a8cbf 0x3496427881709d1 0x272a693c245062d) (w 0x34a61ed83d9087e 0x3022695c24b0645 0x3440cf4d2d8d76 0x2fc00f80989a5f)) (q (w 0x13042e34d31817a 0x25c269ac5ab1a67 0x15c469bc96f0e72 0x131400385a50b86) (w 0x18c469a843508ae 0x1d40c2802f0df2 0x5040a3814b0fe6 0x2ba69cc96b12d2)))))) (q (q (q (q (q (w 0x16940ea81d3057e 0x34d400640af88de 0x30a439c896e83a7 0x2bc0e9897112d6) (w 0x1b403d87f30196 0x34e4426817f0306 0x2440d740af92d2 0x1eac3d2809d0116)) (q (w 0x61c3b8409183be 0x119404583850f42 0x2004278870107ea 0x2b7c12280911032) (w 0xe8407984d10d2e 0x2574335849505aa 0x25c42d789530276 0x257c2aa85790ae2))) (q (q (w 0x2bcc55486cb0dca 0x77c61486670dea 0x255c49888e90712 0xbac487896b12ce) (w 0x25942e5861506b2 0x18dc4b186c70c62 0x246153858b0df2 0xb44048837d1a6d)) (q (w 0xf4c149896b113e 0x31c469b41d3879e 0x25ac4b481d30592 0x4820e9c3d3079e) (w 0xe242bc8571000e 0x6140c181b90192 0x1304262845305a2 0x74c2e385c30992)))) (q (q (q (w 0xf3c37c83d30526 0x254a0e9c2eb12d2 0x2554196838995ee 0x25520e9c0af03a6) (w 0x1ce44b78ca70e8e 0x25a437c863712e2 0x74e0e9895112d6 0xc2c1db82830771)) (q (w 0x18dc4b143b7877a 0x1dc63a9896a8773 0x2bc0e983b70711 0xafc02580b0876f) (w 0x6dc04c404b895e 0x2fc14a8027091e 0x60c02580b18176 0x1ec2e385c9030a))) (q (q (w 0xb441ea404b8992 0xeea03dc281069a 0x1ee025807b15ee 0x60c0dbcba50241) (w 0x114c260800d030a 0x2442bc85710b8e 0x199c57989511552 0x25bc6148ca71682)) (q (w 0xeb44b883d50e72 0x227c03d827f056a 0x255437c86370096 0x25ac05781d3076e) (w 0x1cfc4b5404b92d2 0x25b4048c97100f7 0xb42025c04b015f 0xddc1ea82b50702))))) (q (q (q (q (w 0xede39b897083a7 0x114e03a810b0309 0x25c2400cc5f12dd 0x34e64b58adf8e8e) (w 0x255269dc5bd0e45 0x34fe10a8d3d9a72 0x15e4280404b8096 0x48400480829a83)) (q (w 0x21340bf81831a87 0x351e57b80ae9a8b 0x19c05384c30161 0xf3c3f981d30016) (w 0x31241bb80fb0216 0x2c62be857112d2 0x214c301866b12d5 0x1054612880f061e))) (q (q (w 0x18544af8965153e 0x2bcc37086cb12e2 0x3cc4b686f50df2 0x2c44a883310d92) (w 0x256c2aa858111d2 0x2c66a389530096 0xf4c0e9c38b17b5 0x1dbc16688591122)) (q (w 0x132c1b6866b1042 0x14a420a896b16ee 0x25942c584a10e46 0x25c430a895f090a) (w 0x1b842e485c30d42 0x1bd437c8af31552 0x323a6a4c95b12d2 0xddc1e783d5056a)))) (q (q (q (w 0x35244b6833112a2 0x254c02589690162 0x179c49c404b9a8e 0x2fa435084850163) (w 0x25b437a86f91552 0x172455989510662 0x254c025895d0af2 0x12e69f8d3d1a8e)) (q (w 0x1c5a3b8c77112a9 0x205c44284f10d2a 0x1c5e2ee884f0f9e 0x34da442c6e10de9) (w 0x25ba025c96b0096 0x1ce44b54aa98e6e 0x10ca69fc96f1567 0x147c29085a70092))) (q (q (w 0x3526314896a9a8f 0x25c26a5c0f311d1 0xc3c3004ab39566 0x214c284850b0d32) (w 0x1d144b5430f950e 0x1bd26a7c9711a9b 0x188c4b54d518d4a 0xf926aac9631aa7)) (q (w 0x104c2fe4d5780da 0x353c4b044138cda 0x612025c04b1ab3 0xfe26adc17f008a) (w 0x25aa6aec7610fd6 0x23a26afc9650c3a 0x2a1c6354d6186fa 0x13bc17785e298d7))))))) (q (q (q (q (q (q (w 0x358e3628ad51092 0x2ae45c4c6c51711 0xb0415e4d6594ea 0x359e26d8520857b) (w 0x1fca6b4c6db14f5 0x32aa6b5c1170206 0xb345c34cab87de 0x1343f9436b86d6)) (q (w 0x35b619283230192 0x14326b7c05f02e1 0x1b944af8953026a 0x2b242fe4d718dc6) (w 0x332a6bac50b1ae7 0x142a665c5cb0d7e 0x1ff43b7844502da 0x35e656486009aef))) (q (q (w 0x30226bdc4db09f1 0xdac5f64d7d8dae 0x35fe1f78b1e86d7 0x360636285cb0c36) (w 0xb7c6528d6d19a5 0x360e1ff84f89adb 0x2f7a6c2c05f18a5 0x34da5efca8710a6)) (q (w 0x25ba69bc96b06ee 0x39c0b84ab39566 0x83c44f88e900be 0x12c46081db042e) (w 0x31aa6c3cd4f12c2 0x361c48787910b3e 0x1b5c6a78961040a 0x361e2cf8c0898d7)))) (q (q (q (w 0x2c4a6c4c95f025e 0x168c3034d8b8752 0x300c193851f04b6 0x15a46c480090dd6) (w 0x12c46089690e16 0x181e4b88d4f12c2 0x15542de851f1b11 0x181c4b78727091a)) (q (w 0x23a408d80c9019e 0xf5411b829d041e 0xea45898287121e 0x2e5c4b483ad075e) (w 0x334c06c82df194a 0x12c460853f1a6e 0x25b4366895d0d76 0x25c46a7896115ee))) (q (q (w 0xc84159825a819f 0x83c08d80090192 0x35b41e783cd0dd2 0xb7c6698ca5019e) (w 0x34dc6a789610096 0x256c31b823c819f 0xf3c1e68c6b0522 0x257429686f912e2)) (q (w 0x3294579895f026a 0x25b437a86a70602 0x23040678953066e 0x2002303cd370096) (w 0x36410788e917ba 0x207456a8d370606 0x2f44487859f1ae2 0x1b644b486a70c0e))))) (q (q (q (q (w 0x257c29684d112e2 0x25746a7896115e6 0x254c19b896d0dea 0x181e02588c1019e) (w 0xa4411e8beb1565 0x3294180860707aa 0xcdc4b686f50d4e 0x12c46080cf12a6)) (q (w 0x310469f40cf9a6e 0x1a8435383031ad6 0x353c4b0804b0dea 0x181e69b80cf12e2) (w 0x25b2400cd8b172d 0x20044a983370c0e 0x23044b483cf07aa 0x1112400cd370096))) (q (q (w 0x19ac5ef8ab38fee 0x14dc20a805f097a 0x185431b895b12d6 0x8f413f83ba97a3) (w 0xc044b28bd1182a 0x1a9c3708ca50606 0x2bcc37a895f0df2 0xcdc36c812d12da)) (q (w 0x25c402588c112a6 0x15e43934bd1921e 0x2bdc4b68aa917bb 0xeb41d48287053a) (w 0x34dc4b48bd1172e 0x85c44f80cf12e2 0x353c4b08801040a 0x35b42bc8b3e9003)))) (q (q (q (w 0xcdc1db895312de 0x2304400860712da 0x34dc6a789610096 0x6940e540cf819e) (w 0x25b41978388876f 0x23040678951067a 0x30c4277404b8096 0x110c0b6850e819f)) (q (w 0x203c40a8a870ff6 0x2fc2303c4d109de 0x85c650480180be 0xdfe1bf8b4e9553) (w 0x32aa025c04b1a79 0x57c6b34bd18a7a 0x30563b684ee97e3 0x31ae2e586170bbd))) (q (q (w 0x169c650c4c10b81 0x15242a584ec9957 0x87410f83128a97 0x34de09a850e8627) (w 0x13ea69eca8910e1 0x170a69fc4f9005e 0x1cc5a24d67842a 0xc0c1718ce8968b)) (q (w 0x3940b94ce98612 0xccc0fa81729ad7 0x1b042b48cce9adb 0x2c6658c82f6999f) (w 0x13ce3bb84f31505 0x35c608984010a01 0xf5a6c4c2330611 0x34ca1ebc00d000e)))))) (q (q (q (q (q (w 0x8540bf4d338b4e 0x363607982f69b17 0x21de37788770bc5 0x1c9a6c7c29d0475) (w 0x7f40bf4d9186fa 0x365603e81809b27 0x1c8a56ec6e715b9 0xffc27e4d9786fa)) (q (w 0x366e10283ce9b33 0x36764f8873f13c9 0x171a479c8f31049 0x1ddc4284d9f8986) (w 0xf6c36f850e9b43 0xcbc18a4da387ba 0x369e16a812d1b4b 0x36a627d848709f9))) (q (q (w 0x255a678ccf109f5 0x1cf44d84dab8c7a 0x277c31989569b5b 0x19ac6b98da29b5f) (w 0x274c4ef81350a6e 0xf6c37a8af30dc2 0x369a6b9c6d907be 0x13c28f4da38742)) (q (w 0x12243334da78a36 0x36ce02685209b63 0x1c7a6dac1fb0b85 0x1a842058db78912) (w 0x36e62bc86f517d2 0x1be26ddc6fb0fb9 0x1ac13a4dbd8c2a 0x370626d8cbe9b7f)))) (q (q (q (w 0x1ad26e1c61508a9 0x36744f44dc585a6 0x1a843558da69b8f 0x372e62b87269b93) (w 0x2b8a6e6c2d50fb9 0xb5417b4ae38b52 0x37461ff85009b9f 0xf4a1ebc00b07ad)) (q (w 0xf5a6e9c2710572 0x14ac37743d793c6 0x137c6cc49e38d76 0x375e2e785f29bab) (w 0x1bba597c5a3165d 0x8546244dd99656 0x377658c84ee9bb7 0x17226efcda707c5))) (q (q (w 0x1aac38f4de18902 0x120424284f91bc7 0x1b8c03684349bcb 0x36ac37b845f08aa) (w 0x8546d64ac7958e 0x36ae4f689f10b8e 0x36aa6d6c2150b8d 0x333a6d5c5c10afa)) (q (w 0x1b2c29485091572 0x2bcc37a89cb13a6 0x273c4f688f1158e 0x15dc2be857f090e) (w 0x162c23383dd07b6 0x7fc2d7457f9b56 0x119c2e48af311e3 0x15fe2bf8dab08d6))))) (q (q (q (q (w 0x2ad44e58d7313c9 0x1be44ab861513e2 0x27a44ca857f1192 0x1bd44f4457f9b3a) (w 0xe4c18a4ac79b3a 0x36ae37e8866999f 0x379e6ce86f913d1 0x37a610a87471361)) (q (w 0xf5c09d85ab122d 0x17242c5854f0a26 0x35cc4648de90b8e 0x274c4ab8ab51396) (w 0x17f442d876f15e6 0xf6c36e89f10cd6 0x27a44ca83df07ba 0x379c30a857f1b3a))) (q (q (w 0x36744f48de71b5e 0xa8433443d793ca 0x25dc3638ccc8aff 0x18e40878db913b6) (w 0x37a437c818518fa 0x14dc02989cf1192 0x1ff469484410a52 0x17f442a885b1092)) (q (w 0xf641ed84370c3e 0x1b8c4e986cb07be 0x1b844ef89f10cd6 0x232455a89ca9193) (w 0x2b1c4ab83d70962 0xf5e4f28d9d13d2 0x275a464c291175d 0x27944f883d70e8a)))) (q (q (q (w 0x2656688881c87af 0x147403684a108ad 0x10cc28d49cf829e 0x36a42c4846f0a9e) (w 0x276e0878b0293af 0x147a563c3ff1af5 0x363c2f74b0389c2 0x9ca666c6af0be6)) (q (w 0x3f46ea4d2984a6 0x35ee03681829ae7 0x2bdc1eb4d8f829a 0x17742aa8ce69b3b) (w 0x36be17687dc99cf 0x13e26cecd9d1b8d 0x94c1934db98af2 0x375608783049b8f))) (q (q (w 0xc126f3c6eb1799 0x60a6f4c23301f6 0xa6c11d4deb80fa 0x37b61198b568537) (w 0x281c51585291431 0x26d43a98a189bdf 0x27143a98a6e9be3 0x12242064df394d2)) (q (w 0x2a4a6fac4550ca6 0x2a6418b4df781da 0x1c00688089bf3 0x34726fdca130016) (w 0x1b9c28e851f0862 0x19ee15b867a9a3b 0x8cc6fec2e10601 0x2b9e1638ae69bff))))))))) (q (q (q (q (q (q (q (q (w 0x33aa700c6e90645 0xc411d4ceb8dce 0x38161c188ee9c07 0x17f430082ad048d) (w 0x38262e788ca9c0f 0xc52209c61f0825 0xe12343c68d0d0e 0x210a346c0e301ea)) (q (w 0x236c003800b001a 0x15c42708b2e91b7 0x1304262800a965f 0x18843148a509c17) (w 0xcf435e86ee9c1b 0x384654c83149c1f 0x2a1c54481350dbe 0xa841a682869c27))) (q (q (w 0x344a70ac7230e3e 0x35aa689ca5b000e 0x7c1374e1783ba 0x84137401f8052) (w 0x3f427e4e19805a 0x18bc7044e1b8d4a 0x2b862bb8ae09c13 0x2a1c18b80410a1d)) (q (w 0x4f443d88710fb6 0x125e24b841e9c3b 0x250c70fc6391261 0x388e11989429c43) (w 0x38960b98cdb0ddd 0x142a436c4d110d9 0x389e20a8b391592 0x24c2714c5551811)))) (q (q (q (w 0x389c4a24e2b8c7a 0x87431e86331276 0x38be11989309c5b 0x34aa718c6331261) (w 0x5442904e33875a 0x38de33585fe9c6b 0x2bd271cc1171679 0xfbc2f14af582be)) (q (w 0x252271dc2210436 0x38fe49b8e3d8eb2 0x1f92720c10b1729 0x5e2721c0fb0216) (w 0x1cfc4a44cdb99b6 0x391e4a5894f1c8b 0x39144a54e4995ee 0x392e1d68b249c8b))) (q (q (w 0xb42611c2571845 0x53c0c1806b00ce 0xf3c7218381056a 0xddc10a8c4907aa) (w 0x393e579894a9c9b 0x38fe7278e4d1c7d 0x8742ff866b1291 0x24da726c6150442)) (q (w 0x252462f83770e8e 0x243262fc947129e 0x393e092813b155a 0x8743778d3d062d) (w 0x37f45734e51843e 0xddc10a83d504d2 0x1d6449b4dfd928e 0x252c4a489311bfa))))) (q (q (q (q (w 0x390c0bf4dfd98be 0x393c486806b03fe 0x392449a81250276 0x37542f08e229c9f) (w 0x2a6c35983e90cae 0x43c2bc8c6d1a82 0x212443889e3127a 0x87418b87d31512)) (q (w 0x1b7c110821b043e 0x317c4a58e49126a 0x38fc49f89311c9e 0x15f433387209537) (w 0x323c1a98dff1a83 0xf3c1c082c715ce 0x24dc1bb821507aa 0x251c4988a9b066a))) (q (q (w 0x317c4a58e49126a 0xdbc7218ce8866b 0x323e31189489537 0x33a619a8c5f1296) (w 0x17cc12782551535 0x251403e85cf04e6 0x2524314861d1276 0x251c67489430466)) (q (w 0xcd46fe8c5f1296 0x323c4a143359262 0x1f6c677890c9537 0x2c42885c10b56) (w 0x250c3f285e11c16 0x360c65f810307d2 0x1c145528c6d1b72 0x2f7457e86570d56)))) (q (q (q (w 0x251c10f821d0af2 0xcdc36982210436 0x392449a8335117e 0x178671e893706ee) (w 0x103c21386011289 0x24fc48685a90a3a 0x49409a812d10a6 0x1aec3778e5110e2)) (q (w 0x8742f0893d0a7e 0x22fc19b86d30442 0x17867248935066a 0x2434189820518b1) (w 0x394443d812d0fb6 0x24d419b86d30dde 0x24c2189c5471c92 0x15e457e86ad15da))) (q (q (w 0x1aec35c893d1286 0x22fc2f0893b0626 0x38f449b8377066a 0x2b9c12782708627) (w 0x25141198dff050e 0x198c4a4861d1262 0x178630a8377128e 0x1c843548e2f0be1)) (q (w 0x38f449b83770bc2 0xc4c54d83130c2a 0xc4c37c894a8627 0xc4c6de894a8bc3) (w 0x24f41f48be88fcb 0x34dc34584d10bc6 0x215442d88490ede 0x1b7459c84150a6e)))))) (q (q (q (q (q (w 0x24ec4a18945127e 0x18f431c863315e6 0x252c3f285e11262 0x87419a88bf0626) (w 0x392449a82210436 0x25142c88e268627 0xcd610e86e1129e 0x1bcc7168591129d)) (q (w 0x18e437c4335866a 0x4d419a89430bc3 0x25042a18e49126a 0x2bcc49f45438626) (w 0x24ea2a1c5430fcb 0x25122a1c543156a 0x1b2c36e86f30c66 0x24f40298ae8921b))) (q (q (w 0x216c3fe8b9f088a 0x2ce420a84b9024a 0x25144a4852f066a 0x18e4319893b1286) (w 0x250410e86150c7a 0x22fc579893f0626 0x2eba19ac6f90a86 0x7f41e74543846e)) (q (w 0xcd619a8930917f 0x366249fc7571291 0xddc1e6494789b6 0xcd449f894a9537) (w 0x9c2189c3131282 0x243449843358456 0x1022486ce49126a 0x39344a249358912)))) (q (q (q (w 0x1bd437086f9129e 0x2d644a2493f90a6 0x211c2ef8c6b0c2a 0x86c35f8659127e) (w 0x387c37c493f8442 0x250449f89429283 0x24364868313129a 0x24fe3ee881d1a6d)) (q (w 0x38da486c90d1291 0x253210ec221043a 0x24344a583130e96 0x43c5e743139292) (w 0x137c632490d842a 0x2a961b48dfe9283 0x2522574c1eb02f1 0x2512576c94f0e72))) (q (q (w 0x2fa6370894f043a 0x1bba62cce2b1275 0x31962958c5f8662 0x199a647c35905f5) (w 0x250a151c4910546 0x18c4315893b1c76 0x2154423821d128a 0x1bec3ee8867129e)) (q (w 0x24cc3648221043e 0x239a10ec6150626 0x1554079872306fa 0x213c40b8b8909de) (w 0x24cc3648e3b07de 0x87430a8e210626 0x25342688e471292 0x1be47238c5915da))))) (q (q (q (q (w 0x2ad4498421d9c8e 0x18c62c087228c57 0x391c294862b1275 0x253c3a389488c57) (w 0x876315821d126e 0x13f439080d9191d 0x178c2ef83e90cae 0x217442a87771092)) (q (w 0x1a843528be90d8e 0x18e437a89431292 0x88410d821f1262 0x1be430a83131266) (w 0x2bb44a6821d127a 0x87625085c88437 0x1f7210fc2151ace 0x86c72242218e02))) (q (q (w 0xc4e3748c228437 0x199a10dc21b129d 0x38c44a5462b852e 0x86c36d89450da2) (w 0x1b2c368894b0de6 0x61210dc7e50436 0x86c72247e580e6 0x15f46e5421b929e)) (q (w 0x1ef61ef87bc91cf 0x173223ac3df08e9 0x186467243df87be 0x24c636889e28b9b) (w 0x2fc2499c4831bc9 0x1bac57a49378dd6 0x24f630b8cc49277 0x34da451c6df1145)))) (q (q (q (w 0xcbc6fb49438dbe 0x21b6294886c928b 0x2cda4a4c00312f1 0x1b44696494b8d92) (w 0x253e1638dd2929b 0x38724bcc6db17bd 0x1b7418749e38dbe 0x2bb629b8d76861f)) (q (w 0x181a57ac6df1bf1 0xc04346078a6e 0x140914085810a 0x1a8c3084087823a) (w 0xb8c6f4411d8c1a 0x183636a893c8247 0x21b2308c4df1a09 0x1bc4a4486d8d8a))) (q (q (w 0x2526295894c927b 0x25364b6806f13d5 0x338259bc0c91801 0x157c2324bdf8456) (w 0x3468345578aae 0x2fc66d784ee97d3 0x1c9c600c2a30385 0xcf44a588729847)) (q (w 0xcf44e64c599c1e 0x238a4e6c6bd1c1e 0x272448589910ca2 0x86c6ae46518d4e) (w 0x140fd819e991f 0x324c11e81c10386 0x324e2c088ee833f 0x15d638285751611))))))) (q (q (q (q (q (q (w 0x2bd2584c4890e4d 0x250a57aca89150e 0x13242e44cc5952a 0x1364095850e99cb) (w 0x33a636d84150a6e 0x1b1c17c8da10bc5 0x5cc54a8a7a9a0b 0x341e09a8c24952b)) (q (w 0x36a401885eb0815 0x34b60878c4b0bd7 0x8c43a806b07c9 0x10542fe4d378d66) (w 0x5d26bbc5cb1abb 0x29b26d7c337026a 0x322e6458a6b0e6e 0x199a6e5c039048d))) (q (q (w 0x5144064dd3890a 0x1d345394dd5829e 0x37963ab8a6c8e9b 0x28f435386f514e2) (w 0xc526f4c303042a 0xc0904d3d9a7a 0x106c5a64df78012 0x86c6b485090256)) (q (w 0x1e1c41985a0969b 0x1b6c20a850e8f0f 0xfb432d85dc9067 0x34526fcc6990d16) (w 0x1e3407b4d15822e 0x5fa07bc21b0ec2 0x24c23c6c14501f6 0x37f661d8c339866)))) (q (q (q (w 0x275a70ec2150309 0x2e941378b9d049e 0x33c40fe83c908e6 0xc0c28d3f0302) (w 0xddc16f86a700e6 0x43c118830906ea 0x275e71c86b31546 0x11c41f0858909fd)) (q (w 0x1cdc6f24aa388d2 0x16542c98a2c9c3f 0x247c2c8892e8b2b 0x1d5c53545958b2a) (w 0x1ce453847579c3e 0x38865348e1f94de 0x388e36686d3135d 0x38ae534875114dd))) (q (q (w 0x30e452286271405 0x38b639d8a709873 0x34de0878d371545 0x38be36886d31339) (w 0x38bc4d586df1451 0x38c639b8a3c9c5f 0x9341374e379472 0x211409186109c77)) (q (w 0x38f60878d5b179e 0xddc55a8e371475 0xb8c09183030c22 0x1cfc51b4123821e) (w 0x34b271fca3d1c6f 0x9bc37a8ab50d4a 0x34b2721c3c904ea 0x1a9c359886b15f6))))) (q (q (q (q (w 0x28e472183030612 0x6040a7804d1c7e 0x7f4091884500d6 0x275c0878a351c7a) (w 0x29bc39c8de88247 0x2f3c3338a690e42 0x36a427e840b15f6 0x1a9c35686b30456)) (q (w 0x43c6c483030612 0x6147218e2a90d7 0xddc087826304d6 0x98e4eb812310d6) (w 0x275c13a8dbf1a6d 0x34b6119837506ee 0x34de1e482670309 0x9d4696807d0c21))) (q (q (w 0x34b60878d370466 0x33c423784351a2d 0x137c3088145049e 0x1be452f89eb050e) (w 0x6140c08211009a 0x8cc1318d2d04c2 0xda41bb8373021e 0x98e4eb886b06ea)) (q (w 0x1ac5738e3b050d 0xb8c6788aa308e6 0x98c18284738d66 0xdcc1bb836906ea) (w 0x98e4eb810f10d6 0xddc1b4837508e5 0x43c184830506e6 0x322c131447393ae)))) (q (q (q (w 0x1acc6d486670e42 0x8cc08783030d5a 0x48a239c4730456 0x11cc13183770eae) (w 0x1c00688628247 0x170a131c8b10016 0x4f407b421d843a 0x1842239c135026e)) (q (w 0x1472308c10313aa 0x3472431c0450092 0x21ae00285a902aa 0x22c6373842717fd) (w 0x1a4eacdeb0095 0x1c7a4ebc4c70986 0x5da551c9390cc6 0x2725ffc12f03ca))) (q (q (w 0x86c5fa409d8436 0x22e10d808a97eb 0x1d82609c21b1825 0x86c00047618436) (w 0x32a610d8ca88003 0x1d9a1c2c21b0709 0x86c3b547678436 0x1efe10d87be8ed7)) (q (w 0x1eea3e0c21b0f81 0x86c13e47bb8436 0x277610d89dc84fb 0x2bc266ac21b19a9) (w 0x86c06d4af18436 0xe9e10d83a681b7 0x1a32658c21b1961 0x18e451f421b8436)))))) (q (q (q (q (q (w 0x1ee4124468d8c66 0x1dac3df4cf18ed6 0x1dac3dc82469a2f 0x2942696c0c5007e) (w 0x34de319863d188e 0x173c129862f0c15 0xc9c12582869bd3 0x38ee35086ad0e0e)) (q (w 0x215271ecadb135d 0x172c6bb83ef1ac6 0x172c6bf4d638db6 0x390e3708a569aff) (w 0x391636f81351529 0x28da5d0cba11479 0x2e84723c7470e92 0x39261c284649743))) (q (q (w 0x138c37581570a3d 0x393e39f88dc9c9b 0x7060e081d10385 0x317a0e1c4871611) (w 0x8c13841d18da6 0x14d4284448784ea 0x317e356871e9613 0x27d4728c1dd1751)) (q (w 0x25ec48d88f51412 0x7ac4724e539332 0x14f450b4e5583c6 0x1b3c52b4e578a8e) (w 0x396e4e68e598d9a 0x397607680e511ed 0x182a72fc2150b91 0x398635886a70c6a)))) (q (q (q (w 0x379a60fcc1f0bb9 0x14b453d4de782a2 0x3474219851c9cc7 0xa8414b83d09ccb) (w 0x166c2088b089ccf 0x409f4b098d9a 0x39a60978a94827f 0x1b9c12a84310c1d)) (q (w 0x163c2c688049cd7 0xc941258b6e9cdb 0x36325b7c6e50642 0x271a737c6c906be) (w 0x3922738c7590e96 0xbc0c24e7387d6 0x371a204c409004a 0x4342804dc78dd2))) (q (q (w 0x8422b4e758802 0x25a273bc4010a02 0x39e637086f30c66 0x1b7c19781350629) (w 0x2b545c64e7b85aa 0x2e3643d88730eee 0x1c8273ec7090ddd 0x107a73fc64f0caa)) (q (w 0x922740c8050fd2 0x1cfc53342ad855a 0x60c06481849d07 0x3a1e2aa8c249d0b) (w 0xd942b486590e2d 0x1ce453347178d92 0x3a2e3cc81749d13 0x1be2746c6e31821))))) (q (q (q (q (w 0x1a6c6ae4e8f8c6e 0x298c6058e7e9abb 0x43470e4285850a 0x1e5c70b4e9180ea) (w 0x48a74ac7cd1d27 0x4d4285490d921a 0x3a6612083189d2f 0x3a6e18b869d1285)) (q (w 0x380e2f88e030bdd 0xf8a023c04d008d 0x201274ec02f0196 0x3dc74fc55b0ace) (w 0x18cc5ac40f78ece 0x3a8e26d8db89d43 0x3a962bc84db1a7d 0x13aa753c1490641))) (q (q (w 0xb7c19142f185e2 0xa2c14785de9d53 0x2e7c33f8d76851f 0x3ab635383009d57) (w 0x10ca6d9c0511b65 0x1d1c5334eaf80a2 0x1dac3dc49c19382 0x88c1794eb19c0e)) (q (w 0x3ad631c89689d67 0x280275bc74514b5 0x205c54f8969156a 0x284c07982f70f9a) (w 0x1b1c75b8a350af2 0xdf41ac89030aaa 0x299c32a864f0e3e 0x269c16a86e3144a)))) (q (q (q (w 0xddc4c486f50dca 0x3ad437c49039cfe 0x269c4818a42934f 0x299c39c8a5a9207) (w 0x299a481c90314c6 0x14a46b149a79d6e 0x2894509866b09a2 0x2624579857914ce)) (q (w 0x195453182850e3e 0x293c48186150c9e 0x18e45218a5b1cf2 0x28d437c863d1402) (w 0x25a452d8e89134e 0x10fa142ca5b1382 0x2bc2327c5dd1746 0xbda32ac65d0cb6))) (q (q (w 0x164474b490386b2 0x904029827492d3 0x3b41f7894a9313 0x141c09a8e06934f) (w 0x17362e586cf0b9a 0x3162367c59b08c9 0x4cc1c249c181da 0xfb43274a018256)) (q (w 0xa147418a5e9427 0xfb421f428594b6 0xec01c8e9a944b 0xd240c64039826a) (w 0xd261d783d2831b 0x2f0a51ac5811b21 0x88c13741138226 0x293e1f78ad09487)))))))) (q (q (q (q (q (q (q (w 0x1b440f2812f1c49 0xe1420e850e94b7 0x20bc2b54a5f9402 0x20c42b547898f12) (w 0x143c2848a010a96 0x11ec1ec8871150e 0x2b5426884ed09de 0x118c2b54a6390e6)) (q (w 0x299e1bb8e0488c7 0x3364670802d0235 0x20ac24d877a953f 0x11ec2a5856b14c6) (w 0x2b5426884ed09de 0x28042ab4a6390e6 0x1b442da858f1c4a 0x134429586bb09da))) (q (q (w 0x2b46498887315aa 0x1dca5d1c377195d 0xb740f581e3031a 0x1dfc1c28063196e) (w 0xfdc01c84650f3a 0x36bc2a5847b07de 0x1aec27684ef1526 0x14ac26889430936)) (q (w 0x316636881351cc6 0x32de10785811845 0xf526b1c75712c1 0x1a843074d9186ee) (w 0x26b463f892c9c0b 0x7e410789209cf3 0x3a0e39f8a589cff 0x126c00b84390fd9)))) (q (q (q (w 0x5e221cc50f02ea 0x1e6456885b5002e 0x134427784ed10f6 0x14ac498887315aa) (w 0x152c21c4ad18d76 0x13b4277847b1cc6 0x9f43ef443989a2 0x69c179427d86ce)) (q (w 0x1f7e1be8cb686cf 0x32de10785810b85 0x1a845868b8f0655 0x3a26142872307a2) (w 0xb642e58dab14c5 0x18c1c2841f03d6 0x143c0ba8e250076 0x20143bf8a010fd2))) (q (q (w 0x1e64368859b08ca 0x11ec4388a8710f6 0xfbc1fb854b09da 0x2b5426880ed09de) (w 0x1aec295893110e6 0x107e39f89c280c7 0x152e1f884111c91 0x206a1a3c34710cd)) (q (w 0xeb4143477f850a 0x1fa614283250752 0x3c42ad85671c91 0x1934325886681e3) (w 0x23146ed899e9037 0x8546c84dab99b2 0x15b62b68e889d2f 0x3a263a18737138d))))) (q (q (q (q (w 0x3a6e4618cd91189 0x1dec3f7841107f1 0x11ec2b5882b105e 0x10543c587bc8ef7) (w 0x106c1ef478b8822 0x1e2c1fc87ed0fd6 0x11ec3bd870f10ce 0x280c6728a3687bf)) (q (w 0xdf44c9478b9166 0x160447a47bd91da 0x324c4dc47eb93f2 0x118623084628fdb) (w 0x13b4277847b191d 0x264466c89ae88c7 0x3acc64447ef94e6 0x28cc2c089009057))) (q (q (w 0xfac20b854a905f 0x324e3828cc28a97 0xa6a759c1ff11c9 0x1dca14dc5f50052) (w 0x33844c04773826e 0x3ad651d899f1372 0x3c275bc6a90bdd 0x1ccc43340e181c2)) (q (w 0x1cce09b8cb481e3 0x2722078c2dd01e2 0xb764718a3d1bb6 0x264265ac6630475) (w 0xa1414342dd85ba 0xeae14283aa850f 0x2e1a3e1c2850f85 0xa141b84b87850a)))) (q (q (q (w 0x2d461428b5086e3 0xde25cec2851739 0xa146154379850a 0x2c4e1428b129857) (w 0x59a5f6c28517d9 0xa146384167850a 0xdbe142836e98e3 0x329a003c285000d)) (q (w 0xa146214ca7850a 0x2c361428b0c9887 0x2a166c2850599 0xa14006400b850a) (w 0x33ce1428cf2801b 0x2aa21b5c28506d5 0xa1470a4aa9850a 0x2b9e1428ae69bb7))) (q (q (w 0x275a705c2851c15 0xa145f449d7850a 0x2dbe1428b6e97d3 0x38ea5ccc2851731) (w 0xb6c1a34285850a 0x3674062813e85b7 0x5fc0a0880a818b 0x234c10288bc827f)) (q (w 0x1c42f4347957a 0x28ec6d58980957b 0x38607084ee9b57 0x385626284c11985) (w 0x115271dc4851271 0x1d2c5364eb98c6a 0x31a75eca731d77 0xcf456840c7830e)))))) (q (q (q (q (q (w 0x3b43848e0e9d7f 0x1aec4ba88c70e13 0x264438488e29d83 0xb1c1bc4ec38d76) (w 0xb5419889e29d8b 0x126c24c843e93c7 0x3b1e4f1821a8933 0x2392764cab91065)) (q (w 0x3b2e73f88fb040a 0x39c6c483751215 0x3b3606c88e31496 0x2af6006800b1579) (w 0xf2a12ec06b04b9 0x3b461d58ecf95ce 0x36407387df1215 0x32e46cd4ed391c6))) (q (q (w 0x38542e24d9b925e 0x3b562c0820f0aea 0x196c25b808d08fd 0x2254402875d07ea) (w 0x2a7c48580c30ece 0x16402f8a091daa 0x78c5dd850f0076 0x366c2ce8599025e)) (q (w 0xcdc4d78aa91172 0x2b5454388731262 0x3b4c276880f102a 0x3b0c1bb8de5147a) (w 0x13942e988e313e2 0x14ac36886bb09a2 0x11fe645870b0b16 0x2b5419b88731261)))) (q (q (q (w 0x3b3467084ed135e 0x238c5258ec30466 0x1aec268809108fe 0x11fe645852b0da2) (w 0x1fca25bc36d15cd 0xf4a32dc007001a 0xd44573475d95ce 0x16045a083cf037a)) (q (w 0xb74079890b06fa 0x28f410a816b01b2 0x2a943838d4085bb 0xb1c1c08ae7161a) (w 0x2b9a1a8c3771b22 0x1fce1ea83cf0752 0xdb46388ae7193d 0x26bc64fc7f3112b))) (q (q (w 0x21cc1a8899118ca 0x85416e84ed15aa 0x11fc4b88de5147a 0x14ac36886bb09a2) (w 0x231223fc9c91916 0x3b1a632c97301da 0x381a6a0c52b09a2 0xec2874ec3807e)) (q (w 0x28040bb8ec7870a 0x134419f81f501ba 0x2ffa766c52b0da2 0xcfc06e812f1d8e) (w 0x37629586d109a2 0x26025ffc62f1bad 0xdba6ebc8d301da 0x30f459d4ec7854e))))) (q (q (q (q (w 0x11fa76ac3831da7 0x105c287447f9906 0x3b662e585e29daf 0x262a76dc24d04e5) (w 0x230a76ec8dd01da 0x3b7e47588bb01e6 0x3b864c180ed11a9 0x23ea76bc13d1dad)) (q (w 0x35da0fbc1f71d66 0xe406d48fb9022 0x3b3201cc0eb02ee 0x16cc23f40db81d6) (w 0x3b3619f8ad09d67 0x13444a183371865 0x32144e34c338a56 0x296e19f8a5a9dc7))) (q (q (w 0x16d42af803915a1 0x4d42a4852b0da2 0x1e643ed8c330936 0x24c44388a8710f6) (w 0x36c7664039866e 0x296c07580dc81b7 0x14ac35d84650f0e 0x2c1206ec47f0a92)) (q (w 0x6343b940eb829a 0x13bc00d87670e66 0x278c16a8d4105f2 0x1b4435d84d10662) (w 0x1ddc3ed88790a56 0x1e744398ad510f6 0x316409a8438831b 0x157e29586d10d76)))) (q (q (q (w 0xf060bc83c105e5 0x202a2dac12f1c2d 0x25bc49689c702b2 0x20e410d84ee8ee7) (w 0x15243c385a108f6 0x20c40c6882c8f0f 0x152435d878708c2 0x2b54268852b13c6)) (q (w 0x814489418d90e6 0x4bc0ee8e2488c3 0x2e5a3c3c6d1067a 0x1c2c645479d8466) (w 0xed41d98286905b 0x292c190837f0767 0x295c3018ab10482 0x143c49781251b8e))) (q (q (w 0xb7c24d849d0b3a 0x242c5b6880c86ff 0x32942ca856302b2 0x2a7a1dac2df06ee) (w 0xd44142820f0192 0x2f7c1da8a3d15fa 0x155427289910fde 0xed64d789c914e6)) (q (w 0x1676107837d0fe5 0x8141a4c4b70691 0x242c3c3892f1b36 0x3b475f8a3d0b3a) (w 0x1aec28189c9076a 0x27c44b8847f0a56 0x238c4d7882d14e6 0x163c06d8556876b))))))) (q (q (q (q (q (q (w 0x21c4543887b0f32 0x13ba06dc33f1262 0xdfc06c878908f6 0x1aec26881a11646) (w 0x11fc2a4852b0da2 0x20b453989f112e2 0x91c763879c86ff 0x1ed42e686031496)) (q (w 0x5c6e3800114ae 0x127409281330256 0x13bc71281790936 0x159c07381ed01ba) (w 0x134416f837f1216 0x25c429586d10d76 0x1e644d7882d14e6 0x2a1c4398ad510f6))) (q (q (w 0xcfc498887110a6 0x27c447183b501b6 0x6c1e0424788fe 0x20b43688a63002e) (w 0x36c43d87770f32 0x3b4277847f13e2 0x24c44398ad509a2 0xdfe35d852b067e)) (q (w 0xf0c14680b30125 0xcac0c7838b0356 0x1ba412987810f36 0x17f400b8a570ece) (w 0x1a6c16b817905e6 0x39bc0f6835f05a6 0x494099812b06fe 0x37424d849d0a1e)))) (q (q (q (w 0x3b452d84ef08f6 0x214c06d82471322 0x1ddc3d28ad5150e 0x21cc43887e70f32) (w 0xed419f893110f6 0x1b4435d84d111c6 0x25c423f85490a56 0x3b3a049c9af13e2)) (q (w 0x242c0ea837d0322 0x158c65c81fd0292 0x162c28185930b2a 0x85464f40b3935e) (w 0x26bc4e480b3147a 0x36e40884ee8167 0x29cc4b88c830165 0x24e23f8093105a))) (q (q (w 0x242a059cb6109dd 0x37647180e7196e 0x29b406e87591391 0x1e6456a8a870abe) (w 0x21cc43888790fb6 0xcdc51e893110f6 0x11fc2c588e30072 0x24c4168a7313e2)) (q (w 0x8545aa89c88073 0x3767598a3d0072 0x63e51e83511391 0x20b4539897116aa) (w 0xf3a0d5c0dd1d66 0xe2c4e482dd1206 0x75616a8a9d1146 0x6347378d671391))))) (q (q (q (q (w 0x21ec3ed877703aa 0x26440e8833105aa 0x3acc51e80dd0356 0x20b453980930072) (w 0x11fc2aa897113e2 0xe629586bb0b16 0x312049c6bb0e11 0xcdc6fe40c581ea)) (q (w 0x2c00740dd826a 0x28ba0c6c007001a 0x23120d5c9811bda 0x39c46e41d597c6) (w 0x19f46354247920a 0xb5e37f854c851b 0x374a195c2e710bd 0x1f422d84570c76))) (q (q (w 0x10442a580e086ff 0x156c29586bb09a2 0x31e16c80c681c3 0xbd216cc37b0799) (w 0x175c43342f5844a 0xed64e682f90e1e 0xbe41da801b07bd 0xed61ed86d1139a)) (q (w 0x196a16cc2cb05b1 0xf0e61483c18016 0x28f21efc3a9050d 0xa1457e447f9bca) (w 0x2a7c27680c90aaa 0x1fbc5ef859d01b2 0x207456a882d14e6 0x1aec26884e514f6)))) (q (q (q (w 0x3744d7852b0da2 0x126e4c8897111c6 0x2e74180825f198d 0x24bc63f82050496) (w 0xb7c24d8125025e 0x238c06e89af1322 0x97c2f9449b92e2 0xf2c52586a304ca)) (q (w 0xb4c1bc83f7064a 0x15641da890b169a 0x1ddc2d889f118ea 0x2a1c284813310f6) (w 0x11ec1f48cb910e2 0x383c4398ad509de 0x14ac04986bb01da 0x92c10284d10da2))) (q (q (w 0x24bc63f825314ae 0xcf46fe8125025e 0x3744d7847f0936 0x97e4b8803911c6) (w 0x97c5398c711b35 0x4bc4978c7f0496 0x126c19e8dfd024a 0x238c06e89af08fe)) (q (w 0x97e4e489710072 0x322a132cdeb1411 0x11fc2d88215031e 0x27244b8825f1322) (w 0x3aec44a8a72831f 0x37f419889af0fe6 0x31c21dac9c912e2 0x2a4224dc7f318c2)))))) (q (q (q (q (q (w 0x13bc00d828b07de 0x1ddc56a82af05ee 0x278c09b887b10e6 0x26bc19882d503a2) (w 0x3aec53982dd0936 0x8541da812504ca 0x97c0c7847f0b62 0x14ac35d84d11392)) (q (w 0x320c4f889710072 0x63e16f8dc68073 0x18d46e386b11195 0x99603d803884bf) (w 0xb764638e9b11c1 0xe21dac6570bbd 0x644768449d8e82 0x12de19b855e8323))) (q (q (w 0xe22a4c1910379 0xb3c04a454b8e6e 0x15240dd83cb091e 0x6220c8c1910756) (w 0x6460c889210fbe 0x8c40c88c491211 0x3b2c6c483090456 0xd1c624419199ae)) (q (w 0x3640c880e711c2 0x299c76988ee8323 0x26e446389c701ce 0x267a0c8c0d90322) (w 0xcdc71241bb88c2 0x33640ddc1bb026a 0x1b440ed83471556 0x234c1a888e08797)))) (q (q (q (w 0x267c66c8a3a88c3 0x1fa40a98772891f 0x312449689ad05be 0xc243c7822b0462) (w 0x54c59e87728a93 0x26b412582df1cf2 0x15241bb8c0b125a 0x2b5454384b682a7)) (q (w 0x21c443c87db0f32 0x1526498887b10e6 0x1536185833707ae 0x1aec1e5846102a6) (w 0x12343f441538a56 0x2f7c54f879d0192 0xddc73f84e505be 0x76c1a38aab0376))) (q (q (w 0x6ee29586d10d76 0x211457380cb15c9 0xb7c6c883770462 0x28ec75a8159075e) (w 0x26b2065c921133e 0xd44645415986a2 0x54c0dd80cb0797 0x152c28181910197)) (q (w 0x99424e80390b3e 0x54c0dd84610a9a 0x12742cf854b0322 0x54e281803904ca) (w 0xe20c8c3370a91 0x54c20f41bb883e 0x32dc76f41538072 0x1fca2a4c98108c3))))) (q (q (q (q (w 0x6444b983498692 0x263c48882050a92 0x25dc4c089751186 0x162c24e826502a6) (w 0x54e2a580390b3e 0x23b20c8c38b03b1 0x5622a6c90919b2 0x335c2a6820f0fe6)) (q (w 0x36416e848f01ce 0x123e06e8e4e82b3 0x127401c854b02b2 0x32a0acc26502a6) (w 0x5642a58265093a 0xddc61e8afc8197 0x35f42aa8c8b0a9b 0x14ac35d82dd025e))) (q (q (w 0x155432b8bca85bb 0x2bf439085cb0ab3 0x23540c7828511ae 0x2a7c3ce82230192) (w 0xddc2ce8ce117be 0x139446988e1118a 0xa1c5738cf6850b 0x2f7c57e855f8e0e)) (q (w 0x15544d48c8b06ee 0xa140978d7d0e7e 0x1aec26880cb05ba 0x127413280390a56) (w 0x123c0a981590a96 0xe420f81530072 0x54e10283488197 0x32c0acc73f1315)))) (q (q (q (w 0x2b9c13b40cb8072 0xa161198aa50c76 0xb76035814702f9 0xf541a4c2cb0755) (w 0x2b9c0b3448f917e 0x196e1bd836d0b9b 0x1d0471b4709891e 0xeb41ef470f842a)) (q (w 0x3ae5ef80eb07bf 0x32e065870f0071 0x127624e8e370071 0x6ec13280cb0796) (w 0x207456a8c3e8197 0xe406581588377 0x13bc00984428197 0xfc4739426587e2))) (q (q (w 0x1c3e5e789988797 0x1ff44398ad504c9 0x6ac4cf426590f2 0x88623a82208357) (w 0x1ba470483551bd1 0xe43a180ca8ee7 0x26f40a98a548197 0x1ab46ed8e888f03)) (q (w 0x94c6e38c7f1d4e 0x1d0c0ff82bb0f02 0x31215dc1490e6e 0x25e42778603007a) (w 0x1fe43fb8ad510a6 0x171420a84b1087e 0x24a451b81ff0576 0x13440b5873f0e5a)))))))))) (q (q (q (q (w 0x32c29586d10d76 0xe42cf85910b16 0x3b446e403d8aaa 0x21cc70788dc818b) (w 0x1cfc06284ef15aa 0x14ac36886bb09a2 0x264a15dc0390196 0x1c244d6479b8e12)) (q (w 0x7fc3a187371326 0xaec01e8913133e 0xf601c859f0b22 0x94c15dcc7f1385) (w 0x1f9e20a87810fbf 0x1f7e0a4873f0fbd 0x1e0430182410575 0x28dc0a487e70fbe))) (q (q (w 0x167c2c886d11252 0xaee396873f0e6e 0x234c45e815311c1 0x164417582bb1d82) (w 0x203c42980930b3e 0x1cdc06589310676 0xf42748ad510e6 0x1b4429586bb09a2)) (q (w 0x7fc38442bb8072 0x23144c989ad0fbf 0x1cdc15d8913133e 0x2b5443989310676) (w 0x134401e809309d2 0x32c29586d10d76 0xf601c859f0b22 0x36407981f702f9)))) (q (q (w 0x7fc6f58a0282fb 0x1cfc4948a370292 0xf401c859f0b22 0x23840a988c6807b) (w 0x383c3f3c8bd0577 0x3142778ad510e6 0x13442a587430e7e 0x32c29586d10d76)) (q (w 0x31601e80390b3e 0x234c2778b2b1c1d 0x31417586bb1bae 0x14ac36884d1007a) (w 0xf601c85910196 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(14,124521868339641412000743429),(15,792726454290980997),(28,4649124500410815144021),(30,30409518430416497603608704918745546806),(31,108203214755541699262603271),(33,129659876868988179732037639),(35,91819959591047),(37,1376313),(49,11602018585695558603126006857019412727220784242713),(61,11275329657),(66,900812294652559497),(67,954862087519273109),(69,3166850113202627131669033295454382120826470417),(72,1376377),(73,2454463747326589378295916654927897),(78,389300641935207681905832873525591345864708),(87,2031784),(88,76473782530143369633038533),(89,19275915527383199544349388335835807764),(99,1072080858955935917306779172883),(101,4464589504578656575540),(103,19275996696640531701773557191911440404),(106,100067639189659),(109,108505372351401571002122260),(110,36573843389496063554936857),(112,3791291398029953091947922503852494398293164038),(116,693273020434118520414937350149),(117,76471679358095996140855431),(120,4605525854735443687072302089335079348677828627),(123,144295177574126863061208438789530416365572),(137,1031445275242373253),(142,1071984270166769830),(145,8265100717857529208985),(159,623970142699369991271626080380),(169,9335065917328345866399),(172,98964570316852),(178,963870386419859607),(179,1013416030843011231),(190,378854991757508693059210297365),(196,1135024764445753439),(198,981897982155915292),(199,1040432131384615062),(200,8191075032088662097983),(207,310374907631947240924395466014091417723028),(209,160630060596891669320068071977207424327702),(213,67706081564503874487107636),(214,1013430327111630998),(216,837758051981418645),(219,4340960596770880803947945057755282),(221,6957492948538593123541201208361028),(224,67405731857672160349945996),(225,139101979844796),(232,113643491678315717419524149),(233,7748766891393960289271083610914886),(234,6715317487940734992405),(251,725163659088871452),(269,15089819494550180372486),(270,123709823770784),(271,1013430876330533017),(272,69294284817879467326913182124965773362),(276,1315106069726666756),(291,702645112270397461),(292,1324114368627269638),(300,819750800968704151),(302,69519950026403262925840521),(303,8523301094442847772822),(305,981897982155816976),(306,7646755654101112277840274957844485),(318,307041168638452088749129302044),(322,8449514115399096279176),(323,12483674284),(326,107598678099294884866072612),(327,107598678058756990325727277),(333,71335072983970160288530573),(337,15906668685),(341,93696104703966975552249871),(342,1324119320187691014),(343,11363739315200122454036),(344,126941269622481847775969294),(349,557128332270384145815134797848),(350,1108016912255041711),(358,106115355779217),(363,126035128804232467466305562),(364,1139516821348917417),(365,1022574140041488761575499587639),(366,6235720160275651002503),(372,19275915527383199544317861489042161672),(376,841827035254919523731119710245),(377,11363464596172608667668),(378,762606126775075623240781414445),(382,136905774579798),(387,9335043396581295685780),(391,8376892688969619483514553105850423),(393,8781695141208258961583),(396,93696436745360301518741529),(400,104465886920854),(404,968378385771700374),(405,6752319077325906935860),(410,8560104498502420471974),(419,869283245211238424),(420,869299743322611871),(421,128150638163960843855085594),(424,9335065917328211648672),(426,16040648878),(435,762599173791374336295316987924),(437,106113543676049),(439,139100905971886),(440,139100905914525),(444,106115557081245),(447,71636271295104899744080025),(448,139100369068205),(450,1842008532686258180),(452,16711483446),(458,100059920719903),(467,311992928795602618697247981598),(469,106115691282591),(473,105015642783903),(474,107603142224867673034735652),(475,5801001907481576369783034735730710),(476,1121524413810147428),(480,119860593524904),(481,76472860107356446553079968),(485,2150158272886700121074969509773318),(491,1491011),(495,106115691372716),(496,108311694327940),(497,109411205955716),(498,116008275722372),(499,124804368744580),(508,11953940561512800755716),(516,7822338331541218001049),(517,1026932878649892996),(518,1026937276964839556),(521,108203214796074095909396553),(527,105561640083520),(537,1035941177416278150),(538,1035945575865442438),(540,2096708343687157076980366556645598685327418915267044098068),(553,905323041642455173),(556,69823140833611887920095368),(560,626465670146979404411405246485),(561,3791284591385592259339281184908107224923029508),(562,15053020595190753755202),(564,112709740839044),(566,113809252466820),(568,120406322233476),(569,215421516141055859897210675204),(570,224307217989731),(575,15033417849),(579,1044931881915957381),(581,887303695062114436),(582,1139546510713127093),(583,7121289982101303845017),(587,12027736547755672788998),(588,99135754559057272326660164),(589,9334921796641772273814),(590,8264686338857887260757),(603,39190326541199315507580780537013566795643286134804),(629,12544200349672429617172),(633,1072132547803592818863674662937),(645,12617996333166656798742),(648,10367493556174091501590),(654,122060220711062),(657,1013428127551529110),(673,9335097462319832539309),(676,5131999333438627634973028527800341),(677,4612231012263396040789),(678,1139531664957284500),(683,123314344747336099095494722),(684,322624406117450257745026127261752365449236),(687,76473819225448391952924841),(694,626464157919780223451028258966),(698,139102919237789),(703,138554371571901),(714,117658348167263),(718,9335065917328345866397),(730,693273021577830175329086578713),(742,8301904130163506225311),(744,15436906723),(752,16711983273),(754,7221164273386064983183097988948036),(757,70427788251393435828002964),(771,160632553102207862073846506903507935895572),(774,13208440776058035019846),(776,959376683940782227),(789,130307430383793),(792,1139548159779242141),(807,19275996696640531701773554442528407620),(808,9113259061153429159960),(809,1044949476249747589),(810,2292182188181463838263381710028846),(813,9335065917328748519583),(815,107599010100150317097787465),(819,130307430383788),(820,138554371571884),(828,16040902862),(829,16040706225),(835,11437508280944943357974),(838,1121524411662123108),(843,21103725755664602793293956060455157782),(847,128150638416193211930918962),(871,1010197459362780703868869771330),(900,76472859994746112152166553),(903,55012360512622604229083190),(907,20771479603946580317128939724305834004),(921,93696104843582412694151187),(934,138546921807969),(939,16912425057),(942,869299194170777760),(944,1751936540138848260),(945,138546988941409),(946,126033025614159698469126149),(947,1787965337157812228),(948,8456740961),(949,1823994134176776196),(950,107598678076773038304157764),(951,3514711),(952,12886278269),(953,1040457420286312617),(954,36572293687334791498874900),(955,3547445),(956,124825944559043676800860182),(957,1382790498649770401601173323471359296974061572),(959,9335183005420965167254),(960,569520426900897776078892613696),(961,3350799),(962,3547409),(963,20106926453279003920802055338839973908),(964,2515281263158786803703400460992540),(965,8117288029951676186640),(966,968373436425642131),(967,135802303979668),(971,3514649),(972,3547417),(973,5132006757753911551008262280708150),(974,1031427681043259561),(978,3547421),(979,1107986125795221654),(981,3547423),(983,3252517),(985,3350821),(987,3252519),(989,1783483730447679532),(990,9334903781686459678748),(991,1819512527466643500),(992,1842030525603495980),(993,1040435979809554582),(995,2531609),(996,3449141),(999,3481957),(1000,84931318742799567664070676),(1002,3449143),(1005,3547447),(1006,126035018231867610875183154),(1007,9335065917327406260377),(1009,869298093987987519),(1010,761196308224704645),(1011,557128332270352605220553605144),(1012,9076667379610442629270),(1013,9335047906772287815708),(1014,9335047902374241239068),(1015,7121109814474292248628),(1017,869298094457823392),(1021,3481929),(1022,3514697),(1024,812122821762932697843678519313),(1025,1026900988382969956),(1026,14610298737421724516418),(1027,900800198816596040),(1028,954843394345042004),(1029,1134987379439861884),(1030,80273342496894),(1032,2941269),(1033,3449173),(1035,3514709),(1037,15237542093418975084594),(1039,21103969179244283554915499449956941862),(1041,17282053251296826546188019068156821526),(1043,2474681780119004701627357191184404),(1044,80273342496880),(1045,51180409871725902642736388696281882644),(1046,1024121),(1047,1139532208941039644),(1049,103366958002694580072947734),(1051,963850593599782998),(1055,819735405523927094),(1056,1035908187637710950),(1057,684627416702812184),(1058,1008886589873487968),(1060,3416421),(1061,3449189),(1062,87971199107205),(1065,3383655),(1067,3449191),(1068,3481959),(1071,810728206269186100),(1072,3481969),(1073,122060220211335),(1075,124826092412252981700476978),(1076,38386973832974677473402909),(1077,1040455223410417811),(1078,31133566489239492302766102),(1079,1134992872366907445),(1082,8412530547011919970441),(1083,20106967047813608386982015733418360868),(1086,1117012568181407864),(1087,887309742174822532),(1088,9150409303414520447096),(1089,103065538357668497993728060),(1090,2040039),(1091,3383679),(1092,99517749108884),(1098,9334921799941246754976),(1105,93694961046367352297766943),(1112,1040455223679312073),(1124,9335097462319832506541),(1125,8560329705973257527465),(1133,981897982155882520),(1139,1139534414541717664),(1141,810733700538114069),(1144,68010305583082145873928345),(1145,103669742742809814099181590),(1149,844310774163060106250831978569),(1158,7859218305040390627481),(1162,5645379301272462032926),(1164,711649014467035166),(1177,139102516814029),(1178,1067469673342738564),(1179,968391031162069127),(1180,1139548159980830924),(1181,968374537145360519),(1182,8523422693281852891271),(1183,166077403523357974550123977616926748065817),(1184,959377233696587923),(1185,103366404595866019574505497),(1186,84628017489329076144701465),(1187,1031442526463664276),(1188,36573474445607390108893204),(1189,1032468592268291441402105470996),(1190,9150490364358582894712),(1191,8560158541147924627616),(1196,1139536065151541396),(1204,846789373845037587407613386777),(1212,1022571721747150195846537592854),(1220,1044931881914916873),(1226,103669669163025493486485572),(1227,93696437038111870624899103),(1235,8458014895210186520411667782082585),(1248,2454463747326441790823180771172377),(1254,2454463747326441678224943078383636),(1255,64987400661665223802036359),(1256,99516809379987),(1258,905311496300576825),(1259,1013429776952729733),(1260,8486403092793753395252),(1261,990910129817165977),(1262,65969876167093161339265914265216925700),(1264,122407650373614628820762655),(1265,933443362874238885030605004807),(1267,1035926878865449012),(1269,1116972980930379896),(1271,1026930674659663941),(1273,70125113953008977955586180),(1280,15089828501747556081668),(1289,19275996696640531701773554442796867654),(1298,812120101569158104334538973254),(1306,1139540463197888669),(1313,792726454290939941),(1319,881448370657337257603008897060),(1327,556758779173054506858215528194726961496068),(1338,103366958043230825345597513),(1339,1035927977974374454),(1340,846776247090651269),(1341,103367511432038939215175702),(1342,9150431835156351197269),(1343,29319661174406345270697992),(1344,12618009843414641926169),(1345,11363577188362450542617),(1346,1040442026653720711),(1347,3383639),(1348,3383607),(1349,2547993),(1350,19607897943394122334570776875350802452),(1351,2393542236369772647757286555721750),(1352,30225580658762184805892100),(1353,693272719272588296476533399572),(1354,19608019702233996569353263451172159508),(1355,84931392682915844300881942),(1356,12617996333166656643094),(1357,1139516821348982960),(1358,93694961032856553415680031),(1359,626461740068109465145184551058),(1360,103366367693365725098336287),(1361,1139548159443828909),(1362,1031430430090764457),(1363,139104798736604),(1364,1139534413736370321),(1365,9297884160865784561694),(1366,1013397337601654920),(1367,869282149525799048),(1368,108203214782563847118823494),(1369,124523196739434889154707464),(1370,16711753897),(1371,98964100153396),(1372,2810197),(1373,9150310206077084893214),(1374,981897982156111924),(1375,123153356161096),(1376,103668968123693699798007840),(1377,103669669072943054303297556),(1378,36573474423088291454156820),(1379,1031445275377049801),(1380,2941271),(1381,2548021),(1382,1121496374115369014),(1383,100063611781174),(1385,86869472247838),(1386,3416405),(1387,1049444274347475008),(1388,8707894651363880632489),(1389,16712007863),(1390,1040449725517078678),(1391,11275214913),(1392,1013427028241260745),(1393,1013428127148531847),(1395,106115355779241),(1396,693273020434010430175254290440),(1397,689132665060360244),(1398,8701411239907704825711267949256729),(1399,689132664120836148),(1400,262470492037476332793191841836),(1401,2040023),(1402,1022566885453503851782761398294),(1403,2039991),(1404,103366241001619),(1405,136905708085417),(1406,1139548159443738805),(1407,139104998891581),(1408,3088693),(1409,1108007568822427798),(1411,11363577185613537116185),(1412,103367843595028905834700873),(1413,16643973207),(1414,1139531664621707438),(1415,1139527817807241364),(1416,1044947826982305928),(1417,105015844151461),(1418,3416373),(1419,84931429423264009921380372),(1420,103065206037019005284663316),(1421,1785062519713513864012229450694676),(1422,2924885),(1423,19275915559573569796066474858350149652),(1424,1026904286045216792),(1426,855784546259771542),(1427,7895931627206777421888),(1428,139102986403949),(1430,7785350250756039655556),(1431,1139534415481462938),(1432,1107986124788383795),(1433,136347965653057),(1434,16643981377),(1435,1108003719121903763),(1436,13208332683068834390054),(1437,1139548159779184797),(1439,139104798605500),(1440,1139516820409262233),(1441,905311496300576913),(1442,761196308493181061),(1443,8560320698775009566884),(1444,3449175),(1445,21103969179244283185913056284169977878),(1447,1031427681043259565),(1448,9298203974172413624516),(1449,93091568025198314727579684),(1451,100617461989524),(1452,16712007911),(1453,314471832406338143370275766292),(1454,103367843486943064869191750),(1455,756683907134595081),(1457,9335097462319832735940),(1458,9335097462319832735908),(1459,93696104730989123407880230),(1460,11437553318590417379366),(1461,2810167),(1463,9187334333253415149718),(1464,9335160511064878760114),(1465,102762273731957281459183645),(1466,8412616123095850721344),(1467,103366625961301253502320695),(1468,869299193499615293),(1469,138551350796352),(1470,1026920778988101686),(1471,11474298200596664598550),(1472,93694961032856003525468185),(1473,103669742715787666243502102),(1474,8389525601),(1475,106114684543133),(1476,102762421323925919114084425),(1477,106115489980583),(1478,7646755650474334818982092440109076),(1479,869298093920936096),(1480,8412616116498780954676),(1481,84630747904707702707920916),(1482,824258248953725061),(1483,103366375415972),(1484,1040433780048076967),(1485,103367843513964111937658905),(1486,106115557138606),(1487,812122821652252239999162458182),(1488,1835073),(1489,9335079442971306139816),(1490,963870386419851397),(1491,93090424309049696622772249),(1492,314463369482712331315556114457),(1493,1139514621721182236),(1494,99437395434389155948429320),(1495,9335097462319832473764),(1496,2793753),(1497,2810165),(1498,215427259092119380839597547540),(1499,1785067471473744751977227037753366),(1500,19275672138467955724196192034754838548),(1501,19275672138467955724088101795205906440),(1502,6715326459403781218327),(1503,8560320698775009263749),(1504,99437395542479395497361416),(1505,1031445275242299525),(1506,990909030104334357),(1507,1026919679208005684),(1508,963854442091814998),(1510,1108007568553975958),(1511,905316444572688532),(1512,102762421323924269040902169),(1513,93998262389909286474366996),(1514,125352782274665),(1515,2576083923407838528698169916964895),(1516,128150822743997068924469279),(1517,7748766872050519959116362566647870),(1518,1139540463198052540),(1519,9334921796642577686697),(1520,869294244556046352),(1522,841837009925958029095454613524),(1523,136903963353284),(1524,981897982156251301),(1525,1139547610291863733),(1526,106115489849489),(1527,103668635803040358059900936),(1528,4650168178185767948605416452004964240816775205),(1529,2576145825245727513675354702397462),(1530,2150128559605231334346751075393563),(1531,19275591001400993670816077920654770184),(1532,3137895),(1533,963857191877664901),(1534,9076811512392852299974),(1535,1040457421158686884),(1536,71637267518359673010102420),(1537,118210789040275),(1538,9150553435095270719608),(1539,1116958684661604383),(1540,2393611563733162676467502080507924),(1542,102762421305909871135719444),(1543,6896583826352857004366684597256212),(1544,136905708314825),(1545,314470321470415540720478142508),(1546,59157542118928731860879054290394054676),(1547,17281748995341499459303909360840900616),(1548,1013428127618302111),(1549,1107994922022486151),(1550,9076838533990616055943),(1551,19275996696640531701773550594036367368),(1552,141574247927619700844751997859378682314760),(1553,76472970796818189708927124),(1554,287233222348656069942127542292),(1555,815249399827603589),(1556,1139534414541824160),(1557,869295345208918173),(1558,9150485846462082768921),(1559,1026920778719633462),(1560,103065206253218178899132484),(1562,160632552899383761503378287184471839129619),(1563,869299193432563872),(1564,125357748330601),(1565,12618117933655130808342),(1567,6896645719727638112269359454502980),(1568,76473782476075430529114247),(1569,869298094457749649),(1570,1035944471051493460),(1571,963880278937100359),(1572,1139516820744831124),(1573,959382182505652377),(1574,124807187701924),(1575,136347965694072),(1576,16644022392),(1577,812122821762932697843544236040),(1578,1076466426565746848),(1579,1067476821510561952),(1581,819742001116930071),(1582,1031423832416747653),(1583,139104060407987),(1584,869295345141809302),(1585,126451958227045),(1586,6715425574331791884309),(1587,9076653868811560345735),(1588,4990002658265853808802149428289682),(1589,107598678099293235598630948),(1590,1139534415078768788),(1591,123709823385695),(1592,139101174472878),(1593,614092617205122999913261350983),(1594,102763306749625409194074141),(1595,9076870068535266418886),(1596,9150620958301275168879),(1597,959382179284066437),(1598,1112506216687542405),(1599,869295344537821334),(1600,123705796321373),(1601,991297),(1602,16912425025),(1603,9297978755151536250903),(1604,9335115476717939490980),(1605,2064505),(1606,8486322015906839584791),(1607,247610980104290664207699984388),(1608,9298185943824139460677),(1609,1139548708260118654),(1610,1121500773102297238),(1611,16712007895),(1612,959382732328190084),(1613,125356406153333),(1614,287228385649131817761157406740),(1615,1139516820879122592),(1616,1013431976714690761),(1617,7047444454062500708488),(1618,103366241173637),(1619,9335079428127093751968),(1620,262468981064678267941168398340),(1621,1013430876867518665),(1622,1866199586675050582155596822380552),(1623,9335079442970970595496),(1624,14647012062339038109700),(1625,1130538760830238870),(1626,76473302878739515617616004),(1628,869299739899117598),(1629,157906306158329487247986210662206088093716),(1630,7674777890300112208007),(1631,1139527817807634633),(1632,59487983381331663684235822655876169829),(1633,119860593524862),(1634,84930285846742924660236313),(1636,767558489956262898957153460249),(1637,107599010140684363347304516),(1638,70126147096801536703266948),(1639,767561212105432901075004178454),(1640,1040453574143418569),(1641,103366375415956),(1642,462803294968600701273900144005811613515780),(1644,1139516820879220884),(1645,113944505377854945593819144),(1646,20106967047813607907177487843408920584),(1647,107598678076773038438522948),(1648,1139516820879220900),(1649,881448370657337264750505599044),(1650,1013430875927609489),(1651,7221164292122016912313637610954820),(1652,12618036865012607426579),(1653,1040449725718405270),(1654,13134604256868827963460),(1655,767558489734897463723427094553),(1656,30830043577577798159613956),(1657,8043748802220925706372),(1658,981902380337037398),(1660,74961592138865116760277112),(1661,968389382095954055),(1662,812120101569158100485777981445),(1663,9335183041156771053688),(1664,106115489988671),(1665,8412674679794329354372),(1666,2109620692288900960889202582781972),(1667,2353014557480190524965911041089556),(1668,2941239),(1669,103065427659189656555765810),(1670,15385107033861393260612),(1671,93996048654502607250948104),(1672,126034796825896133218549828),(1673,119860593524848),(1674,959376134184804486),(1675,262463237744553761983627837444),(1676,16912228417),(1677,999917328266616967),(1678,1040453574142902404),(1679,7895918079571503816727),(1680,16040730798),(1681,1067478469435760772),(1682,107900909459610304393134148),(1683,767558491468895913001336619015),(1684,8560329682331811217544),(1685,9076653868811560542377),(1686,3991994021096221501338927721835645101815275524),(1687,981886983952621719),(1688,515044718053547161499015979150),(1689,1013428127551529120),(1690,1013423729102028959),(1691,9187528005079620517959),(1692,1376321),(1693,9335178524913900683425),(1694,113945612209534162084184086),(1695,120960574963845),(1696,8296438971256370539775313614118933),(1697,4300366066397728973297321344311428),(1698,4300366066397728991315568748576912),(1699,609136020865038158979241525385),(1700,92367097765961),(1701,756690505009897493),(1702,11275329633),(1703,1376353),(1704,2040019),(1705,92367097765989),(1706,125355600846953),(1707,7785431306752970793092),(1708,1835176),(1709,87971199090823),(1710,886400735498763035596462563379),(1711,126455112474729),(1712,1139516821281767452),(1713,138553498861689),(1714,17115859209289541455071325853751853129),(1715,1013431976714576025),(1716,103366958029716727928627222),(1717,693273020434118520415205924886),(1718,693275741697858329887904022548),(1719,693273021061213239480395399185),(1720,990909029500035205),(1721,1031441426146336915),(1722,19608344260406572436277187413438677014),(1723,886400735498763035597402202185),(1724,103669742931986839857840166),(1725,905311496300576903),(1726,2576153250166027710283027342082068),(1727,19275915564526236647572706930163220500),(1728,255046176716743414041964478484),(1729,1031445275242807497),(1730,812122821762932697843544301585),(1731,21103888044648668034536139977004335124),(1732,1031427680908943508),(1733,1013416029299327124),(1734,762606126184779812882075762717),(1735,905324141154082951),(1736,1139516820744962208),(1737,869282149525799060),(1738,905316444102901908),(1739,1139548159443738781),(1740,1031441426750709908),(1742,67),(1743,1013431975841890449),(1744,2924853),(1745,93696437024583479422345241),(1746,767558489956258394258014412822),(1747,1108007568553951367),(1748,117112082899092),(1749,554655473731441513964490883096),(1750,1013431975909269657),(1751,693282995252875096854754394120),(1752,130307430326444),(1753,1108003719927357575),(1754,1013431976714297501),(1755,1139548159443837125),(1756,1139534415078768836),(1757,126039777491838627939500082),(1758,2039913),(1759,8560081976655523029127),(1760,1139528917520589001),(1761,936859236700815465),(1762,1126035161941164083),(1763,1040432131183288470),(1764,138003609215111),(1765,1324087980348203017),(1766,1032478869355459468289500438581),(1767,93091568025198314727579668),(1768,1031445275242733716),(1770,968358042658701438),(1772,103065390765701509539364920),(1774,19275591001400993670946697155134767124),(1775,74357129229057803246780548),(1776,1013430876196348064),(1777,139104060408019),(1778,8456708193),(1779,999917329071923353),(1781,905316444572688534),(1782,1031424932129874068),(1783,9298122900031526633561),(1784,1135023667215736916),(1785,138555109671032),(1786,71637415128354257066598598),(1787,954862087519248519),(1788,107598567378292547061915721),(1789,981901280825409620),(1790,36573843389496063554945046),(1791,1031427681311695017),(1792,1040435979809603750),(1793,71335183677961894102401192),(1794,9261310487124506099878),(1795,7261830582517546880698291272990726),(1796,1040457421293019305),(1797,1013429776953188487),(1798,126451958227017),(1799,113643491687322916674248729),(1800,56830784658964547859598668365763633174),(1801,1022566885453503855081363529753),(1802,1013429776953188478),(1803,693273020434118519865450110998),(1804,792726454291046533),(1805,1112506219103461523),(1806,1013416029299310728),(1807,138555109081201),(1808,16913465464),(1809,12214804599),(1810,20106967047813607907177487843408920596),(1811,255046176938117856474140295190),(1812,4482704711318607666511923858554900),(1813,138555109081185),(1814,136347831435361),(1815,136353804632183),(1816,123153691910240),(1817,9076667379610442653865),(1818,9076766473646994022553),(1819,123153826127968),(1820,959366238378991749),(1821,9335178531511306256593),(1822,136904767946806),(1823,15033376864),(1824,824258248953766021),(1825,136905774579814),(1826,1906764406487444022121956890583060),(1827,15033425985),(1828,262470492037476332790507159556),(1829,869295345141883030),(1830,122060220588179),(1831,83571407527960),(1832,314463369482712331315488989209),(1833,4300366067002634613973448747712537),(1834,711654505246302225),(1835,1117009261793714201),(1836,15436030071),(1837,4665253821764709466716842863304724),(1838,954848886466486293),(1839,1013430876397641881),(1840,8781690621112601616550),(1841,103367511432038389324652566),(1842,67103316016415098771914884),(1843,1067459227310989472),(1844,19608019702233996569353263451574837268),(1845,8560329705974398263431),(1846,119687567288493311217205314),(1847,93090424349583742737989661),(1848,138551350993009),(1850,990909029500002437),(1851,8117526773515532419205),(1853,11437373172956055117849),(1854,20106967047813608054895584762044809236),(1856,2150187984958800258232302042628102),(1857,8523817067),(1858,87971199082632),(1859,547204560013328044837371559956),(1861,130869466852455905547681800),(1862,136904567349449),(1863,16711983305),(1864,8301994210403799998597),(1865,1062179152141161841785389129750),(1866,765073542712670575809599315990),(1867,9335065917328211706009),(1868,93697912804642322722840601),(1870,896324638145159302),(1871,119687567270473414545522717),(1872,16711999657),(1873,1139534415213011140),(1874,1139534415213011077),(1876,1107989974220185766),(1877,32704756618123566560166246141011056930231182499910),(1878,135802303979684),(1879,1035941177416278183),(1880,487303957653347351237809703419572113162244),(1882,67705896988974545163960372),(1883,1130533264413204676),(1884,8523332621290513662121),(1886,16912466041),(1889,7261830582517546880698291272990743),(1890,869298643810984093),(1892,103064726547790922779271190),(1898,1139534412930850964),(1899,846786653429897554816993255431),(1900,107598678058758090038738980),(1901,8560077473055761301639),(1902,810731503327289365),(1903,810733705034899477),(1904,8412526029114077519893),(1905,138551351017593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722853,get4 s2722853 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722853 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4062c73f1351 0xe201ec0910072 0x54c4e148398e86 0x152c41c873f14d6) (w 0x1cfc49448bf8072 0x22fe45f80390b3e 0x38da481c73f1405 0x22fe01c8591117e)) (q (w 0x26b43a181ff0f35 0x22fc489899f0a96 0x1e6e01c859f0b22 0x5c00d836701d1) (w 0xcf403184391402 0x32c29586d10d76 0x11ec23284e70b22 0xf6401c859b0b2e))) (q (q (w 0x2b5443d87770f32 0x383c4388a8710e6 0x18e065852b0da2 0x20e403187e711a5) (w 0x167c2c8847b0f12 0xf6401c859b0b2e 0x3a62a5879b007a 0x164446987430575)) (q (w 0x24c01c859f117a 0x1b4429580cb01d2 0x3a62a5879b09a2 0x18c23d87370f11) (w 0x1e6c07488c50126 0x32c29586d109a2 0xe42cd85970b22 0xf6048803d07b2)))) (q (q (q (w 0x18e39f87431385 0xe2049c741146d 0x225464540e9818a 0xe403182150fe6) (w 0xd9e0a989288577 0x270c46e812f14d6 0x121c11f82708f37 0x37f419e88dc8fcf)) (q (w 0xaec3a1873f0f36 0x152c01e80cb0072 0x201201ec0e9093a 0xa2c11440e98f6e) (w 0xe401e807a8577 0xf2c1c28220807b 0x5fa110c3f107de 0x124446d449d83ee))) (q (q (w 0xdf42d585a50382 0x23842308581146a 0x234c45e88c71dbe 0x11920e0c0d9093a) (w 0x99421f838508f2 0x99643c87fd0796 0x11ec00d85d7191d 0x702230c4ef05f2)) (q (w 0x99423081c181e6 0xc2c1eb89e305d6 0x1d0c4cb8ad50eee 0x166c2cb87410e6e) (w 0x21cc26887290fba 0x141c0928e7b0e66 0xcc401c8731062a 0x21ec3ed86d105aa))))) (q (q (q (q (w 0x1aec295803d03a2 0x70427642658196 0xc5473d812504ca 0xcc417586d10e62) (w 0x21cc56a84d105aa 0x74443d87db132e 0xf406586bb0a56 0xe43a087370e86)) (q (w 0x2d9c156873484cb 0x1eec1ac82f4855b 0xe2c1cf8399079e 0x1c043ee82ad08ea) (w 0x14c22384790f12 0x43da806302fa 0x3d46a084e70ece 0x221c3bb82d50da2))) (q (q (w 0x49439b88790ffa 0x3840fb84151612 0x2a1c5bb887315aa 0x4dc26889e310e2) (w 0xf5c19882651bfa 0x1f6c4cb87410616 0x1aec29581d110f6 0x237401e80cb0072)) (q (w 0x2c2420a822109de 0x13444f182d50da2 0x21cc56a830b07ae 0x2ddc06e80390e7e) (w 0x1aec0e88871150e 0x9946fe81370a56 0x18e01e80cb0662 0x1e2a070c2eb0381)))) (q (q (q (w 0x69c0d48347016a 0x125c2b580651386 0x1df45b382430556 0x1cac3dd87f51062) (w 0xe143b387610e02 0x6c14587dd05b6 0xbe417b846108f6 0xb5426880e109de)) (q (w 0x155456a830b07ae 0x13444f186d100c6 0x265c3c2877710e6 0x1cdc3a1887b0fb6) (w 0x37401c87410e7e 0x7444388a8716ee 0x4dc092852b0d76 0x32c19882651bfa))) (q (q (w 0x3842764063807a 0x3746fe812500c6 0x1d0c39b874104ca 0x21cc3ed8ad5132e) (w 0xf419881d110f6 0x1aec26880390196 0x299474180398a56 0x3b1461540398072)) (q (w 0x18e103803d8fe6 0x31d42b483651105 0x2d6135818480cb 0x32e48380e711bd) (w 0x1b6c5588ac91065 0x37621b898513b2 0x19642e589951065 0x6a6104817e81c3)))))) (q (q (q (q (q (w 0x70648580e711c5 0x398419082c106a9 0x7de129825f1b8e 0x88647280e71179) (w 0x2e7201ec20f0079 0x11ec3c4425f9c66 0x9ae1e584ee84cb 0x307a12fc2df04bd)) (q (w 0x2b5413542ab8b96 0xab631c8ada84d7 0x8bc5d742db9496 0x88c06c8b1e85eb) (w 0x2a4a1ccc3010606 0x118626884ef1762 0x21f223acd791285 0xfd43c444798b56))) (q (q (w 0x125e24285c48923 0x139e2688ec91711 0x2b543cb876f0871 0xa1a2a5c7d30fb2) (w 0x2ebc143456b8cc6 0x1cce3a38a708e57 0x1caa3a1c21506a1 0xacc1b78dff189a)) (q (w 0x1f431d827304ee 0x253476d42b38466 0xb8c01783e1050e 0x313418085f3175e) (w 0x18ec1198dff0612 0x1ac0a38aac8e57 0x7fc16e813e8f0b 0xb76035880c827f)))) (q (q (q (w 0x1e26039806b1015 0x178c419801908e5 0x2b544248a8709de 0x105421f87f90fee) (w 0x170200cc4d10b96 0x11ac24285c911e2 0x11ce49c871f08ce 0x49449480531559)) (q (w 0x1054419860d0886 0x10fa3c5c4d107de 0x2c7461f479b8cfe 0x3da2f2c6c50bca) (w 0x110c5c484990026 0x2a1c3fe881716ee 0x4dc09e8847109e 0x10546bf886d0bc6))) (q (q (w 0xfbc36284d10b96 0x1b1469285e28027 0xddc3a389b281ef 0x1be45018639091a) (w 0x24fa24cca090dea 0x1b5c53588dd0dfa 0x1bf44a188e08feb 0x215442d87dd0ede)) (q (w 0x172c36b87f50c1a 0x250c30688dc8feb 0x13bc4078a8710a6 0x1b1426883ef082a) (w 0x20e612082729063 0x29b452b813501c1 0x238c5048a7313de 0x33a070c6c509a2))))) (q (q (q (q (w 0x196432740cf8d8a 0x4c46b464f8972 0x22563e983149107 0x21b245fce8b1049) (w 0xe0c2f248db826a 0x3aaa0eac0d903aa 0x203c40a88530ff6 0x26a40ea80cf09de)) (q (w 0x268c36d85cb082a 0xfbc36284d11d42 0xccc0f6846083ab 0x3b5447a48e581ce) (w 0x23f2478c0d901ce 0x24c606c80e71daa 0x17cc2f8802f1269 0x1a8c3538305005f))) (q (q (w 0x10741228822926b 0x119c20684589047 0x47415b867b1a42 0x1bc12a8a850856) (w 0x88c06c855884ab 0x1e3c2e5872115fa 0xddc51886a11d5a 0x26e43628ea10de6)) (q (w 0xff42bf42b7945e 0x90c2ff44598be2 0xa641ea45598cde 0x20e22bfc20502ce) (w 0x30c4274467b8446 0x1b1440884e89073 0x260c5c8860d0aaa 0x264431c898b08e6)))) (q (q (q (w 0x140c37a86f90d42 0x3a844ec898509a2 0x339c274493f956a 0x2ae476b49778d8a) (w 0x36d24cac4d11712 0x22445ed49978b02 0x1424410876f10b2 0x276620d859b0ce6)) (q (w 0x1d0c4f1cb351389 0xe46284a5b94de 0x237c51c8a5b14c7 0x1d4c5364a5b8072) (w 0x2bdc4d44a678e7a 0x1ce432886f4950b 0x28da549ca67150a 0x15a45494aad8ea6))) (q (q (w 0x2ae657b89ae9527 0x11cc4d64ac98e8e 0x1be435086e50c72 0x11a43334ad18dea) (w 0x390407d82330e4e 0x3ad41bb8bdf01d6 0x267c4dc8a3b1b56 0x3ae5428ac915a2)) (q (w 0xfbc46383770731 0x23543a386c50b96 0x2ad431c88dd119a 0x238c4708adb05be) (w 0x140c07588c511ae 0x2a4c2aa8ea109a2 0x2a1439c8ab881d7 0x264c3a189ac9527))))))) (q (q (q (q (q (q (w 0x2a145648af7133e 0x4943d3836e9593 0x172c27383ef0732 0x18e446688d50d8a) (w 0x2b6c16f86e5156a 0x2b2446288d711c2 0x134475080eb1526 0x167c6be40eb94b6)) (q (w 0x46c064877e8733 0xb7c6698ca50e46 0x2b2601c8b3294b7 0xddc5ef859d14b5) (w 0x2b265648a7094b7 0x5ac2728a5b138a 0xed2568c03914de 0x294c39087cf0b96))) (q (q (w 0x13b40c7877f102a 0x8ac08d86c50192 0x2e5c6528a470446 0xb7c272879d19a6) (w 0x1d1c4e2418f8196 0xddc572ca69076b 0x15542c0818f14e2 0x28e45318a6f15a2)) (q (w 0x5ac01c84d11356 0x26ba568caf7031f 0x2b444d48b058e72 0x214c33e8d7695a3) (w 0x183407380da9613 0x2dd44de88ef082a 0x36e36284d11366 0x18e411989350de5)))) (q (q (q (w 0x26640ea89a1163f 0x2b4457b89ad156a 0x1394075816b031e 0x114c4408dea81d7) (w 0x28e450289e3042a 0x2b3a0c7c9ab11be 0x14a40c786f50dca 0x3ae01c80eb0a5a)) (q (w 0x29c40c7c74514d1 0x29b2567c03903ab 0x2b3a568c75b0e92 0x1d144d44b2395ee) (w 0x3ac59189af1657 0x2c8e3888d1081d7 0x29ea599c0391669 0x5c43c88a87180e))) (q (q (w 0xe6259ec52d00be 0x28472443998aaa 0x73402c8055030e 0x1e643d581710396) (w 0x35f4412855b0ace 0x1b7c1d0859f14f6 0x4d4296830b07ae 0x291c3628a71169b)) (q (w 0x22d459e8a050e56 0x85c09a89070196 0x237c0ed8abb041e 0x27143a1835106ee) (w 0x1b7c5318a6f1666 0x298e01c8a3901d6 0x30fa59ec0391c59 0xba5aac6c507de))))) (q (q (q (q (w 0x298a5b0cd89189a 0x29aa531c03903aa 0x2db639e8b678e8e 0x2e5e536875314e5) (w 0x2c8c40e4b6d96da 0x214c3fd878a9647 0x4ec4078815150e 0x29142aa84e71712)) (q (w 0x1a84294863908e6 0x2ad437a8a030df2 0x13442818ba114a2 0x3ac5318b6d1d42) (w 0x23945d54bb18e8e 0x14b426883ef16aa 0x2eac58f8a449757 0x20743ed8ad50d0e))) (q (q (w 0xccc5018833104a 0x237455a852d026a 0xe4c3a38bb114a2 0x2db475084d109ca) (w 0x203a343c0eb14c6 0x15545c488391612 0x1b142e5852908e6 0x292c4f78a090d42)) (q (w 0x134428186f514ae 0x18e431e8ba11613 0x2ec67508a6d0df2 0x21245d586830bb9) (w 0x250c00c881d15aa 0x10542e588e311ca 0x134436283ef14ae 0x3a84525830b07ae)))) (q (q (q (w 0x2c7c36f8b6d1762 0x1a1c50484e5156a 0x665318ab501d6 0x64341c52d11c5) (w 0x1b7c5b686871762 0x294200cca6301d6 0x239652a86878e72 0x214c3fd8aa10f15)) (q (w 0x13bc4078815150e 0x4c111830501b2 0xf5c268841507de 0x4e362816b0616) (w 0x1e2e50387391405 0x29245b6c7391489 0x1a9c3c580131757 0x139455a8b1f0dea))) (q (q (w 0x298c75088e501d6 0x28ec39c8a369763 0x2ec4294878a9797 0x2ec65318bcb156a) (w 0x172c32885691071 0x27bc37a86c10cb2 0x5ac5398a571496 0x2f2e1f788388ca3)) (q (w 0x18f431c8ea10ca1 0x14a450446518df2 0x1be4536863d0ca2 0x298c00c84d11762) (w 0x88c46d88828ca3 0x1fd406c82d3060a 0xf5c26886c51062 0x2eac20a85290616)))))) (q (q (q (q (q (w 0x239455a8b1f0f16 0x3ac5318ea109ca 0x38407548838ca2 0x1a0c5258a631d42) (w 0x220c37c86390c7a 0x2b5a070ca630ca2 0x12341bb89bd0026 0x2c7c37c84990d4e)) (q (w 0xe42728ab50dea 0x640708ea101d6 0x23ec5aa401394c6 0x139458f89f9145e) (w 0x19467508a3109a2 0x28dc4dc866b06ee 0x3ac36f80131462 0x2ad400c80e11d42))) (q (q (w 0x14a424c401394c6 0x3845318ab50026 0x167c1d081a28027 0x83c10288ff124a) (w 0x26f409a835103b6 0x1b7c4fe88d7147e 0x231c06d89c28347 0x3642f283770706)) (q (w 0x36e26883ef1062 0x25e445587911add 0x19ac09a81db042e 0x291446a893106a2) (w 0x68c20a80db1376 0x3a8455a84e5163e 0x246c5a688a481b7 0x83c102821711ea)))) (q (q (q (w 0x23c4362835103b6 0x36c46689b313f6 0x36e2728ab5163e 0xadc0d1c2331d59) (w 0xddc328863d0de6 0x28c451b89b90cd6 0x134475086df01b6 0x14a455a88cc81b7)) (q (w 0x4c06d82b78a5a 0x38400c8a6301d6 0x2c7c5848a3c8027 0x3a842728ab514da) (w 0x179602f8bf681b7 0x242c49788b90d8a 0x81410b8a4b13de 0x13444e48351041e))) (q (q (w 0x28f450484e5163e 0x238c09a8ab50d06 0x64070801301b6 0x4e53180eb0dbe) (w 0x4c3a2873b14d5 0x36e3b48a728033 0x36a070c7511405 0x6ea00cc0130032)) (q (w 0x29d436283ef06ee 0x29445018a451386 0x13442728ab5163e 0x1d142c885271d42) (w 0x123437a40db8e92 0x2b444e480eb86ee 0x2ad458f801301b6 0x4e00c84e514c6))))) (q (q (q (q (w 0x264400cc7391315 0x20ca06dc013131e 0x6ee2e584e71646 0x1f6c42c8d5d0629) (w 0x1b7c41988251042 0x262c3a389908ca3 0x25cc0a989108d07 0x230c09a812f0ed3)) (q (w 0x14a44f3893f01ba 0x134455a897b1322 0xe44c68ea11306 0x220e3a2899081bb) (w 0x1a0c4ba80dd1302 0x198c1d540dd9316 0x196c341c721079e 0x178406e48db840a))) (q (q (w 0xe4009898d01b6 0x207456a8bf081b7 0x1b24268883310da 0x3762e583ef0a52) (w 0x1f7427782ed0bc5 0xbb63648ad51092 0x3a02436c2271635 0x398c287859b0076)) (q (w 0x13443c9881d02ea 0x23c602b81748077 0xec7318a5f0d9d 0x2b2c73d403b89a2) (w 0x23744d483931506 0x1f9409f46cf94da 0x3e43c4413f83fe 0x3e610481830352)))) (q (q (q (w 0x116c22f849f0869 0x244620a860c91f7 0x1b5c2cd841b1ae9 0x356c0a188029263) (w 0x23f41048b450352 0xbac06c80f31dc2 0x1304262887c8353 0x105e20b8e489007)) (q (w 0x2a1c3cb88170871 0x2a0c21cc7c50f9a 0xece1d98b6e92eb 0x202a4bac13512e9) (w 0x7ec0a38141168a 0x100c69488fa93cf 0x18ec440814d046a 0x1a8c2f948fb80fa))) (q (q (w 0x51c0a0880c94bf 0x18cc31e89fc8283 0x2c263e3817294c7 0x13446b24b2385e6) (w 0xfbc5618a74968b 0x10540594ac389a2 0x2ce26883ef0972 0x19ac20a89791565)) (q (w 0xc5c33d8b069567 0x291c2a584390c5e 0xcbc07689e90d92 0x1f6c73d467b85aa) (w 0x2dbe31c86f096ab 0x27aa2ebc5d709dd 0x1c342ee4bab85ce 0x172c1f780dd09ce)))))))) (q (q (q (q (q (q (q (w 0x20cc40e88490d92 0x1b246ee470d89a2 0x2f8e01c8e209763 0x2e025f8c73116a9) (w 0x2ee440c81c70fb6 0x1b2426884ed1812 0x10e25c0c12f01da 0x13445418bb107de)) (q (w 0xb5436f80ed0d92 0x1ce44e14bf7826a 0x299c618c9c91817 0x30f67508a569867) (w 0x268a61fc6d70db6 0x5f262cc6db0dbe 0x5f60678c1f00a6 0x228e5508b6b1145))) (q (q (w 0x2ec443789e701f1 0x228c496813f01b2 0x2bdc4d6832d05aa 0x18e452a8c91082a) (w 0x2ad437c8a070c66 0x134461989c711c2 0x26f207ccbe301b6 0x196406785cb1d42)) (q (w 0x299c4e189bb16ea 0x2f8c26882ad156a 0x4fe06d80f901da 0x1b3e3a9816b0d9d) (w 0x21be07686c912e9 0x1b3e06d83610d9d 0x30c2451c7391391 0x3e609f80f90d9e)))) (q (q (q (w 0x4fe36b866b1aed 0x10546bb879b019d 0x3a8452a86db0b96 0x203c40a88530ff6) (w 0x29246488a0709de 0x1b3e26882ad156a 0x7960f28391151d 0x271c535874714e5)) (q (w 0x1d5455640f981f2 0x3b0c32f80e88723 0xe42074c58f0b1a 0x89c3b3439181f2) (w 0x197c07b81371cda 0xfbc2e5870d168a 0x20543e786df132a 0x3de26885611712))) (q (q (w 0xe4407c8b7b1371 0x3e468c8a3a8723 0x295a07cc391138e 0x1636750839191ca) (w 0x60c06c805305d1 0x238a174c2151b16 0xb5420a84d10fea 0x1b2426882e9118a)) (q (w 0x49420a83ef15ee 0x1d562c686db0e1a 0x5f61f786c902f9 0x4ec0be8659146d) (w 0x4943aa88d3133e 0x2bdc26884150e1a 0x5f62c685cb0db6 0x2a1c2c581251ad1))))) (q (q (q (q (w 0x3644238d671b16 0x20e406785dd0aaa 0x28222c6c5cb09a2 0x1e2c50447558e72) (w 0x1e6e5f18ab50f17 0x2f8c07c80db02fa 0x1fd67508a5082fb 0x2f8a41cc63314a1)) (q (w 0x23960be87510fea 0x2d124bac7b71cd9 0x3dc20a870d01d2 0x214c06d86db0b96) (w 0x2e2440a87cf101e 0x3674472856109a2 0x2ad407040e982fa 0x3865f1817d01d2))) (q (q (w 0x3a6750803d11fd 0x3de5f186330721 0x19645be8c7f1251 0x250c092812f0482) (w 0x10543868b39019e 0x2a1c2e986db0b96 0xfbc277880f10a6 0x5f607686c909a2)) (q (w 0xe46528873914ad 0x3e40be80f70df1 0x38606d80e117c6 0x1e2a07bc7551405) (w 0x3865f18ab501c2 0x27ea0bec06311f9 0x18e45b6470d956a 0x1e2e5f180e10df2)))) (q (q (q (w 0x292a386c5e10e19 0x2f8c3c586f90c72 0x5f44d040e181c2 0xd646808e7a82fb) (w 0x4d4197886f0a96 0xf3a3c5c0ed0d92 0xd64472c38b03b6 0x279e55a8a08932b)) (q (w 0x216c092876f1065 0x324420a813f05d2 0x18cc31c8a551492 0x281c26886f914d6) (w 0x4fc3b18a3a827f 0x36c36488e1156a 0x4fe0708be301f2 0x2a0a367c6cf14d5))) (q (q (w 0x26b473d8945132a 0x1f6c3cc87770d9e 0x1b3e07686c91032 0xcbc1118439174d) (w 0x26b452f82d5026a 0xfbc31c82ad0de6 0x1b3c27783e91922 0x1b242688ab5140e)) (q (w 0x3844f68be301f2 0x36c09f80ed0dae 0xaa414583a681f3 0x18f456d413f862e) (w 0x38407c8a728d9f 0x107420d8e4881c3 0x1dac061880681f3 0x9bc3df807300d6)))))) (q (q (q (q (q (w 0x1bce1208243048a 0x38607085290f35 0x1fec54880150885 0x13bc5d8881506ba) (w 0xcb416a86c91636 0xbe41ae82288f37 0x1244276499585ee 0x2c5456a8e6f09de)) (q (w 0x6c3bd44918d92 0xbe427784ed0a1e 0x2c5456a876f1cde 0x134418a87d30fb2) (w 0x21b23bdc2d50d92 0x23cc53d486d87ee 0x103c7048a5291e7 0xe4c248889493f7))) (q (q (w 0xb54268859b0b2e 0x15f443e4895865a 0x301c4954aad8ae2 0x237c4e282150e12) (w 0x2b2651c8ac91637 0x170c69a857110f9 0x3825a2ca051852 0x29c2564c0391592)) (q (w 0x2b2601c8ac90b22 0x2dae16a832d199d 0x2db651c8c291409 0x241c2c0837d1845) (w 0x2dd610a80d901e6 0x87443e870508e5 0x13bc2aa83ef16da 0x207456a8b751812)))) (q (q (q (w 0x271410a8b0b14f6 0x1b2426885031666 0x174c46f80e101b6 0x2b2601c8a391592) (w 0x2dd669a85a510f9 0x126c495813b1355 0x2ccc4e282150e12 0x38451c8ac9024a)) (q (w 0x126e567803911be 0x20f42dd84bf14d1 0xdb41d5875c897f 0x123e0fe848f06f6) (w 0x1b7c2cb83930ef5 0x7fc5a2475d865a 0x241a3bdca3911be 0x2db45ba483d81e6))) (q (q (w 0x237c0ff8a050ef6 0xb1c586477b9472 0x2b3e5a0837d1593 0x2f6a1dbc1a7076d) (w 0x2ffc529866b01f2 0xedc17d82230036 0x11ec2ad83e914d2 0x3cc0638d7d09de)) (q (w 0x1b242688acf120e 0xb5424d8a4713d2 0x1eac53883a101b6 0x207456a88250eee) (w 0x1dbc448882110b2 0x327c4d5813b14f6 0x85458587091256 0x2ccc58d89c511be))))) (q (q (q (q (w 0x6e01c80e11472 0x15542c0883d1af9 0x327c4d5813b0036 0x854384892b14e2) (w 0x28e459989c51636 0x237c07080db0d92 0x164c25f401b8072 0x158c49588b515aa)) (q (w 0x76c0fe821116e6 0x13440318c9f120e 0xe40ea801a80c7 0xff475b871e8037) (w 0x1ddc541449b8cc2 0x398c47983bf104a 0x1b7c19c80ed1c8a 0x25121dfc13505aa))) (q (q (w 0xce40f68e6f0f8e 0xd7454144bf85aa 0xe341c78b150f82 0x2a3c5dc87930aae) (w 0xd760fa8d6d0b1e 0x1a6c2ef865d14d1 0x6943df822505f6 0x7340e4839b0746)) (q (w 0xe143b584650142 0x21240b8805500b2 0x1e643d58777018e 0x159c2ad8825103a) (w 0x134436b8d7d1cc6 0x36c07689e90d92 0x2aa445a859d120e 0x6c0978c9f03b6)))) (q (q (q (w 0x27140a9892b180e 0x29c401c80e11666 0x17c64740a18072 0x5c4277805500b2) (w 0x20743cc80c715aa 0x35f47318567104a 0x3b436484d10dae 0x28453881a5825e)) (q (w 0x241c00d89e901b6 0x76c55488b50b3a 0x54c4958c07193e 0xe40708b33138a) (w 0x7261b18a828143 0xe3651c820518dd 0x2a0c167838b16f1 0x1f6c3bb88b51cf6))) (q (q (w 0x13b4483881903d6 0xe342aa85811772 0x3b436484d1040a 0xe3619781351472) (w 0x162c51c820f0b85 0x7243df438f8aaa 0x27841cb839d162a 0x385c2b38a8f0f26)) (q (w 0x2e041c7890703ba 0x4d44f4838d1256 0xa2c13e41c9865e 0xaa40d3834304fb) (w 0x1ddc18b8a83160e 0x302447988250fb6 0xcbc0e48e451cc6 0x26ac71782d5026a))))))) (q (q (q (q (q (q (w 0x1b242818a390142 0x6c07680e10e16 0xe459989c501b6 0x158c0f78bb88037) (w 0xe40ea801a8143 0x69e44a875c8037 0x1c041e5438d826a 0xe6e25d8444871f)) (q (w 0x1dbc2878d370df1 0x13442818b6b0fb2 0xe8e57b89a90dae 0x237407980d90939) (w 0x167c1d18125093b 0x6c06d80ed0b22 0x12ee57b89a28747 0x12721d1c7470745))) (q (q (w 0xe4c47981250276 0x2bdc4d482d5065a 0x36c07686d70036 0x3a8425d43a38746) (w 0x174c3508472893b 0x1c3437a89f90fd6 0x1d1c1d144bb956a 0x20e456d89a28747)) (q (w 0xe8e3a483a28a1f 0x110c21f84b500c1 0xe143fc877d08ca 0x1e6c43684910ec2) (w 0xcb416a8d9d0796 0x4f409b850700c3 0x13442cd8597034e 0x1b5c070870b01b6)))) (q (q (q (w 0x2da20d3cd9d0746 0x22443ee87350bf6 0x20743b787010fb6 0x27645bb8061104a) (w 0x4f409b87f5082a 0xe4c50181a711e6 0x2ad454282d5065a 0x36c36484d102d6)) (q (w 0x1b5c070801b0e16 0x69c4d440618746 0x26a20d3c01b15ee 0x12d641c849195b6) (w 0x7b413245078036 0x2b540b98d9d09de 0x3094412881d0f32 0xce436484d11066))) (q (q (w 0x1a6c2e5899484cb 0x1dac3d887b91c0e 0x214c3fd844300ba 0x206440788150eee) (w 0xce436483cb09de 0x1054132812b0266 0x1c2c06d84d10a0e 0x3844f283a30dae)) (q (w 0xe340d385970b36 0x1b5c38580db034e 0x69e07089e50746 0x12d2030c06111b9) (w 0xab45224265877e 0x13bc1f789a90887 0x1054284881d15aa 0x69c03083bf04ca))))) (q (q (q (q (w 0x6c06d86c909a2 0x280a0d3c3a30dae 0x99656686e515f6 0x184132838d077d) (w 0x1b5c38580db034e 0x38400d89e50746 0x110c561850e80c3 0x1d2403041a79d42)) (q (w 0x99655a89fc80c3 0x268a1c6caf71599 0xe8e5318adb16b2 0x9965318b5904c9) (w 0x25da030c74700c1 0x207437d8ad51092 0x1b6c268883301ba 0x25da06ec5cb07de))) (q (q (w 0x2b5442482ed0df6 0x2ac43378d2c85db 0x37417688551672 0x1b6c26883ef0b96) (w 0x28ba07ac0f5082a 0x26bc0d4c2ad0352 0x2a1424e8d9d01ea 0x2e7c33f8ab0896b)) (q (w 0x33c17687f910aa 0x26ba283c3ef0b96 0x12d428382db85b6 0x127436d8415150a) (w 0x1ee476144b589a2 0x4ac099876b10aa 0x172c06e822705da 0x1b242688d7f07de)))) (q (q (q (w 0x158e20a86db01da 0x38400d80610969 0x1d6c41c456781b6 0x3a844d1458f95b6) (w 0x3d4536458f8b1e 0x166e3ad84428b27 0x166c2c980b314d9 0x36744d7858f0d92)) (q (w 0x38400d80db0ace 0x18f450440b380c2 0x18405989af15b6 0x390c37a40b38036) (w 0x1604079890a8acf 0x105452584730a0e 0x1a8437c8a090c72 0x238c37a8ab514da))) (q (q (w 0x163e2688503147a 0x2cc56886df0ace 0x18406d80e10036 0x164e57f82f68acf) (w 0x265a230c3e908c1 0x12fc48583bf0b16 0x4d436f81e5125e 0x1b24268835c83cb)) (q (w 0xc2c1eb832d0dbe 0xcb609a83bf01da 0x159c19681e51479 0x38406d80610166) (w 0x2ce2f089a080c3 0x2ca070c0f50352 0x38428386f50dca 0x1b5c5428d9d09a2)))))) (q (q (q (q (q (w 0xe3424e8415096a 0x38657b88c48167 0xbb207ac17d1375 0x2caa0bec5cb07de) (w 0x20740be80f5055a 0x134420a8a7510d2 0x143a07ac6d70b22 0x3d675080f50e8a)) (q (w 0x29d476184b312e9 0x1fe440e8855087e 0x172c06e83ef02fa 0x105436d80db09a2) (w 0x38f431c8a571496 0x3a846ce80e101ea 0x2ce1c680db0166 0x155c3ee838f09d1))) (q (q (w 0x2f6c4ec821b0bf6 0x1b245eb83a1048a 0x2b542c882d50dbe 0x22444108859103a) (w 0x10542688b5d0ede 0x123c4e140e181c6 0x155456789c281c7 0x24a409d80e11812)) (q (w 0x16446ce86c901c6 0x2cc06d86df0e8a 0x36c4348745120a 0x7a42dd40e1882a) (w 0xb3c2aa84b91172 0x242c5a08acf14da 0x2a1c56a883b16e6 0x24bc2ca8aa1103a)))) (q (q (q (w 0x134428189c9091e 0x2cc06d841501c2 0x295c3a28a5081c3 0x2372070cea101c2) (w 0x38607088e30e8a 0x38e50187451411 0xeac1e740f5956a 0x38607080f48353)) (q (w 0x155448d813b1b0d 0x12ec239848f01e6 0x23344fc89b31412 0x1bd455a85d30d42) (w 0x1b7c36485030e1a 0x156c063826a81eb 0x208c4ec8825103a 0x4ec1d08aa1184a))) (q (q (w 0x2dbc35088db117a 0x22ec76f883111aa 0x36c36482eb09a2 0x235c20a86df1b3a) (w 0x1c1c57341e59d42 0xdf4107863107aa 0x7a40f288e283d3 0x38407a88c711a6)) (q (w 0x24820f2c0db0166 0xfbc092813b05d2 0x105436484d101ba 0x4ec74384728437) (w 0x23f449186a101e6 0x140c10d8a2f0dea 0x36c2f0848f0d92 0x1be42838ad68437))))) (q (q (q (q (w 0x86c47780f31386 0x79436f86ed09a2 0x2cc07080f5082a 0x2184342421b81b6) (w 0x19ac39088210cae 0x28dc3838aa1097a 0x7a457389211152 0xb141be8415091e)) (q (w 0x11ca135cb41059e 0x1bd435086f90c72 0x68413589b90fda 0x38407a85030436) (w 0x3d60f280db0166 0x11cc2cf80f31c51 0x1a84646892511fe 0x1bd438481e90c72))) (q (q (w 0x26f451886f9042a 0x36c364850301ea 0x2cc36f830b1d42 0x163a07ac1e501c2) (w 0x38407a8a570dbe 0x2ce06d8ea10166 0xf3c31c863d181d 0x14c1ac822304e6)) (q (w 0x5d45418b070482 0x1e643bb8ad5062e 0x209440e838b0fb6 0x2a5428688f303b6) (w 0x4d416a80ed09a2 0xd241e740e1865e 0x6860fc8b8701eb 0x27240f2c37d0b2a)))) (q (q (q (w 0x28407085911216 0x13442818135065e 0x7a636d80ed0d92 0x21a43a28d370921) (w 0x1b3c47a421b8a06 0x1b3c48d426b91da 0x9ce09781a11226 0x155439186a10de9)) (q (w 0x9ac1be82731812 0x164407686c90436 0x264c36789b28437 0x86e0f486db0436) (w 0x86c3a281a71351 0x7a407686c90b22 0x23fa0d3c1e91572 0xcbc07080a103ca))) (q (q (w 0x134428186df026a 0x3a844de80ed0d92 0x2bdc75081a71346 0x155427988248143) (w 0x1b242688c090a1a 0xea0d3c6df01da 0xfdc5448a8701e2 0x3c607a83d48077)) (q (w 0x246c07ac2050cb6 0x167c37c863d13f2 0xd644728e7a83cb 0x10545fb854b176a) (w 0x5ac36481e51062 0xcbc09a86df01da 0x79618583d701b6 0x15541ac8b3f16dd))))))))) (q (q (q (q (q (q (q (q (w 0x20c46838bf71376 0x1b240f28ab51366 0xcbc05080ed02d6 0x36c05986df01c2) (w 0x2b220f2c30b07ae 0x2fdc2aa878b06b2 0x1b244f38d0701ba 0xcbc09a86df01da)) (q (w 0x272418583d701b6 0x3c20f2c0b303ca 0x167c52b40f1840a 0x2fdc1ac80f1124a) (w 0x26f45188ab513fa 0xcbc07083d703ca 0x2cc050830b0dbe 0x267a070cea101b6))) (q (q (w 0x1a043af41e595ee 0x9e422283a517b6 0xbdc114816d04f6 0x1ed4703869b05f6) (w 0x444b87e10f5a 0x4bc50087670ec2 0x105436b81330256 0x244c15689228257)) (q (w 0x5c44c48bf282db 0x1ef431c81dd1352 0x69445541e99342 0x327c55488fd03b6) (w 0x2b9c0b681e9055a 0x367441287990cb6 0x134436b84150a12 0x4ac1be836d01da)))) (q (q (q (w 0x794376870b06b2 0x1fec41287770142 0x1dbc448882110b2 0x2b5427783f11b3a) (w 0x20740be86c901da 0x134436b84150a12 0xf3433581d28257 0x1c1c5b78ae7148a)) (q (w 0x155409587230d42 0x5f442c889109da 0x2074410876f15aa 0x3b436484d10a12) (w 0x5b2095c4150dae 0x167c07a89170ac6 0x3840f2838d0256 0x4ae05980db0142))) (q (q (w 0x26cc56d856315ad 0x1bb409589931362 0x2cc06d80e1156a 0x4bc1f785e48257) (w 0x2aa4492868d115a 0xe8c3c080e915b6 0x1c2c26889bd1346 0x2792074c1e51d42)) (q (w 0x105416d85630a0e 0x1b6c07684d113ce 0x4ac36480a101d2 0x28436480e101d2) (w 0xea050c0db0166 0x2ec43e28b1507ea 0x3b436484d11506 0xee2cb82d50dbe))))) (q (q (q (q (w 0x1632059cb830a19 0x106c578865507ea 0x15643808703051e 0x219c3e782f70c1a) (w 0x203c40a877710a6 0x23a407984ed1032 0x258c2aa85810b96 0x2584747896b08e6)) (q (w 0x140c4ad804b1182 0x1b5c3648d9d09a2 0x353437a86a105aa 0x49417440e18142) (w 0x1b2426880dd07de 0xb346a140e9882a 0xdec1b6837d02ce 0x362c426890f0d06))) (q (q (w 0x854092813b122a 0x4ae4b086f50d42 0x5b636485931849 0x5b41e780f31ac1) (w 0x25e432887c50716 0x258c4b5866b0256 0x85437a86a101d2 0x139402588c112c2)) (q (w 0x10dc16a82eb09a2 0xad458640e9882a 0x3846a680e88257 0x22144b240e18142) (w 0x143464084ec81d3 0x1f143e68a87102e 0xdf4318416d89a2 0x38405080e882fb)))) (q (q (q (w 0xe22070c0a112aa 0x25c2070c0e10142 0x38607080e98142 0x25420e9c37712a1) (w 0xe041d541e5891a 0x25420f4cd91079e 0x74c37a81e517d6 0x2844aa80e10142)) (q (w 0x39142dc8d7c81c3 0x3b43648591026a 0x4bc0f38a9483cb 0x79619781e483cf) (w 0x3840f280a112a5 0x86e45f8a7a83cb 0xb32135c5710781 0x80462183d306da))) (q (q (w 0xf641e54273875e 0x1bd437281e484f3 0x76c341890e83cb 0x123406c8a9503ce) (w 0x254c1bb8303026a 0x16440f289510096 0x1a8436b80e10142 0x79637a86e50d4e)) (q (w 0x4bc2cf81dd1529 0x9ac39141e78dae 0x256c1ac8c291a6a 0x12c2e580dd0076) (w 0x4d40d3859f121e 0x21bc1ac86828077 0x243c102803b12c6 0x259409a81a70b3e)))))) (q (q (q (q (q (w 0x284025896112a6 0x1b8435086d701c2 0x79437a86e507ae 0x3761bb848c8077) (w 0x3862cf83a111e5 0xddc0d3cbeb01b9 0x28437a803b12a2 0x1ddc179403b81d2)) (q (w 0x28401d895481d3 0x29041f780ce8077 0x17fc18887348143 0x207442a888b0a1a) (w 0x7963648dcc819f 0x1b14520823312cd 0x1e3c75680d909da 0x261c1bb8afd0aaa))) (q (q (w 0x16440678ad503ca 0x192c324864d09a2 0x293453286cb0d42 0x9ae37289a50dc2) (w 0x249c2aa82050b85 0x203c2c5859f09da 0x794079881b019e 0x193426886c905aa)) (q (w 0x329a067c64b0c92 0xddc10a874317d6 0xa3e10281a884f7 0x249c2cf83a11695) (w 0x9ec46c8135051e 0xddc7568721053a 0x5f448080cf130e 0x29344d2826b1466)))) (q (q (q (w 0x1b2c37086e514ca 0x19244df86f50d42 0x13ba01dc03b0c9a 0x1ddc56a8b070bb2) (w 0x4d453d8825103a 0x33e07686c909a2 0x226201dcdbd0075 0x76c0f883d3059e)) (q (w 0x7c6102890e82fb 0xf7a070c13b01c1 0xb54070426b9192 0xf3c13583d481c3) (w 0xf7c62a831284d7 0x173c135837b18e2 0xb6e00d896c84d7 0x17ca174c03b0072))) (q (q (w 0x63a176c5ef196a 0x160456743138076 0x3a145d28121065b 0x2f3c6f58c9f0693) (w 0x8543bd896d00fa 0x140c27283131472 0xec50282eb11be 0xd7610a8a388627)) (q (w 0xc4e01d831314e1 0xbec1c7c22317fd 0x302427783b707d2 0x2b54196890701e6) (w 0x209440e87ab0eee 0x4ec1d082d514f6 0x327c58d892b1356 0x18944b68a47091e))))) (q (q (q (q (w 0x63c51c821514d2 0x1b2401d88df09a2 0x189453443a38dae 0x29c21dbca47074b) (w 0x294c17483130746 0x1d0c4b643138076 0x237c53487451472 0x8e42f943a394e2)) (q (w 0x9544f543bf8806 0xc4c1d1898c84ab 0xcc407043138076 0xb1c1e643a38da2) (w 0x10fe3b983df0797 0x12461ef82e71c01 0x12764718e4f0625 0x12d638285710e45))) (q (q (w 0x24a46148d351a26 0x9ac4d48a3701c2 0x1d0439f8a37042a 0x12c24e86d10c2a) (w 0xba4189895b1aaa 0xbb40088462897f 0xfa440b813d026e 0xbdc5d887cd02da)) (q (w 0x134451b89a905aa 0x85413585d305d6 0x1d0439f85cf146e 0xd641be88e901e6) (w 0x36740258d55097e 0x1aec36882e90c2a 0x2f3a09bc49d0626 0x123c49089150692)))) (q (q (q (w 0xd246f5413d80fa 0x4f41d1899f0e1e 0xbac28184e50fe6 0x27ca09ec07d091e) (w 0x28bc0fb8d29046a 0x28dc1d18623133e 0x1f409e8215068e 0xe8c4cc413d8c2a)) (q (w 0x123c10a891b0fe6 0x4dc3a0813d13f2 0x5b61748313093a 0x2662176cae704e9) (w 0x246c10a83a304d6 0x30e4247874113f2 0xdb45cc82ed00fa 0x185409b816d06f6))) (q (q (w 0x4de24e831305d2 0x8540b6c7411461 0x24941d189a3193e 0xc4c09b8965091e) (w 0x188c5174137893a 0x1fcc0db4347946e 0x2f3c6f5832d1d0a 0x1f42478a3d042a)) (q (w 0x140c2728de51412 0x1f4504434985d6 0xdb45738b9904ea 0x18544b8834906f6) (w 0xba424e813714ae 0xe6458641378626 0xad449480d918b6 0xa3c62483cf04d6))))))) (q (q (q (q (q (q (w 0x150c51b82151d2e 0x1aec3a0873f0b9e 0x23044a88d550c2a 0x74c09b831305d2) (w 0x3a140db41d3826e 0x2b9c5cc827084d7 0x173c552823305ea 0x1d0c3a08346851f)) (q (w 0x18540ac828f1642 0xba40e981370626 0x25943a1816c83a7 0xc4c0e988d7130a) (w 0xa3c5ea416d826e 0x28fa0e9c6151322 0x27f44c282b318c6 0x5b4471897103a6))) (q (q (w 0x4de18982e9026e 0x24a41d1843f1351 0x23742e7848f05ea 0x30e20b6c6151872) (w 0x18540b6898b051e 0x18a44b58e0d14da 0x50c3e1416d886e 0xe8c53641d387be)) (q (w 0x36fc41481d31352 0x123c57384871252 0xdec5cc88dd1316 0x5b4706837706da) (w 0x185409b862912d6 0xbb209bc31305d2 0x1d0409e416d9732 0x29041478a65130e)))) (q (q (q (w 0x23644b38a590c46 0x297401c8615149a 0x4f609b89ff0076 0xdb44b3807d02d9) (w 0x23644ff813d06f6 0x297401c8615149a 0x296209ec03b026e 0x297401c813d0c52)) (q (w 0xb6a09bc03b026e 0x9ac4ea413d94ba 0x28e410a8bcf065a 0x140c27280e103aa) (w 0xc2c4c68a0500fa 0x29c446f848f1256 0x327c031835c82db 0xacc4c6816d1356))) (q (q (w 0x25b45348617148e 0x237c09b86db027a 0x24a031c03b140a 0xe8c4d48c9f042a) (w 0x291449482b31316 0x25ac536848f1406 0xe430e861911ba 0x3182031c13700c6)) (q (w 0x28e2049c1fd0292 0x234045413d83aa 0x1874536408b835e 0x6c30f8a68811b) (w 0x2974031813712da 0x188401c41498076 0x4dc031814902db 0x29742c881c880c7))))) (q (q (q (q (w 0x14c33d41378dae 0xcbc09b80cf0436 0x297400d80ed026a 0xea417641498dae) (w 0x58c06980531c02 0x1e6449e81f702e2 0x29ec0d288250ba6 0x4bc2cf8907116a)) (q (w 0x2aec10780f1042e 0x327c1298a3903b6 0x1b5c0a489ab03aa 0xec4f4816b0a06) (w 0x18d403180ed05d6 0x294c502896d14e2 0x29e412a41af8076 0x726395863515f2))) (q (q (w 0x76c55d8b4d1169 0x63c51c8351042e 0x1b1401d8a5d00c6 0x2f7c1ef8e00831f) (w 0x63a0e9c2df04a6 0x13940e489070196 0x1cac523806302d6 0x29c401d81d31356)) (q (w 0x28140d7898d12da 0x25320c7c03b14a6 0xbb424389ab0922 0x18d45cc8ae70292) (w 0xddc4c68a7112da 0x18c0c7837b06da 0x63e01d8a53140a 0x6be0ed8e691575)))) (q (q (q (w 0x20742fc8dbb0e45 0x35f46b480b30aaa 0x1b6c268813505aa 0x327a059c0ed0d92) (w 0x2cc4d581d5035e 0xec52e801b0db6 0x26aa059c06301da 0x4dc51c892b02a6)) (q (w 0x18c05985910b3e 0x2f7c1ef40b38076 0x6be30b8a68826f 0x7264c6872b148e) (w 0x29744b6801b0166 0x6bc0d242558076 0x2aa42cf8907116a 0x28e455d81db0b3a))) (q (q (w 0xcbc4d581d5193e 0x297400d89e900c6 0x6c12a81c90076 0x29c401d8a5d12da) (w 0x63c01d8a050076 0x24ac32d813c835f 0x241c03188eb03ce 0x72601d837706fa)) (q (w 0x76c12ac1251529 0x29c2135cc9f164a 0x35a20e4c03b0392 0x494603805317de) (w 0x2c940ed8abb04ea 0x75464f83df0496 0x18540e4832f1356 0x29744b6801b15ce)))))) (q (q (q (q (q (w 0x31c41b6837b031e 0x2634031837d11d6 0x63e01d81af06ee 0x6be1ed83d91589) (w 0x201a159c0450101 0xb6e00680070016 0x54c48281e71251 0x2b241e841e78b3a)) (q (w 0x76c2aa838b05d3 0xb54722894911e6 0x28dc0f389a9026a 0x1b4419e80ed12d6) (w 0x26a2189c7411316 0x25245a6855514b6 0x22cc482812f01ce 0x85c10781db1252))) (q (q (w 0x25ac51b835101e2 0x1394189874114b2 0xf2a189c6bb02d6 0x31944c28773075a) (w 0xd1e0b580ed1dc2 0x1f8a189c73f0625 0x3b44c8434983b6 0x2c1c15d8a8286bb)) (q (w 0xfe43f887b31322 0x2524277801708f6 0x1ddc56a835d0436 0x4d461d8825103a) (w 0x1aec36884d1066e 0xaee01c8a6d0c46 0x7dc0ed833d04a9 0x26445048a57068e)))) (q (q (q (w 0x25c415d89af193e 0x29b4311861d0da2 0xa3c52b41f78072 0x25c412ac61517aa) (w 0x29b40fb80390c3a 0x3b42a441f78626 0x17543ee428f82d6 0x1ca473d87750fa6)) (q (w 0xb5409a86d10e62 0xaee35d803909a2 0x25ac51b80f11251 0x1cfc0fb85910b3e) (w 0x18c0c789710627 0x16cc2db8bb8868f 0x1aec268899101da 0x29b21aec135066e))) (q (q (w 0xe431180630626 0xd740fb4399831e 0xd76031818f0626 0x21bc583813f1cf5) (w 0x1aec36884390a96 0xc2c1eb8135066e 0x2ffa09fc99105aa 0x39ec11181c708c2)) (q (w 0x26445ea8a57160e 0x4fc19b86bb0072 0x1b4453284390a96 0x18c09a83370d76) (w 0xa3c046830b07ae 0x7dc2c5803906ba 0xd1c031818f0626 0xb1c3b9408d8732))))) (q (q (q (q (w 0x26bc5ea8a57079a 0x295c3b98a4a827f 0x18744d7813f075a 0xe41cc808d14da) (w 0xd1c031818f0626 0x29b430e8254811b 0x23401c813f92e2 0x236031818f0626)) (q (w 0x1f9a074c0e910f5 0x33c61741c78496 0x71c31186d11316 0x33e01c86150ba6) (w 0x33c4c582bb185d 0x188c6a98ae7038e 0x23ac01c86150ba6 0x262c52c886e819f))) (q (q (w 0x1b4419b81f78e7e 0x9ae1ef826a84ab 0x3802147c6d1018a 0x121c13a80450656) (w 0xf7c1258b25130a 0xcf44c589730c3a 0x18540d78255051e 0xf5c0fb41af8072)) (q (w 0x7de368830b066e 0x76c09282231645 0x92c64f8b2504e2 0xe430a80c507be) (w 0x6ae3b481aa84ab 0x7dc0d5833d04a9 0x2b9c0d7859f0b22 0xd6463880cf00f6)))) (q (q (q (w 0x5ac043836d06f6 0xddc1be88eb09ca 0x33e2e98bc680f7 0x206c3cb8817096d) (w 0x1f143e68a89150e 0x1b4426882d51506 0x33c61781ab8d76 0x25c457381c707ae)) (q (w 0x33e01c86150ba6 0x6be4c2861d1315 0xc2c1eb81ab1321 0xd641bb837d11d6) (w 0x367453284388357 0x1aec368833d05e6 0x26441ef8b25024a 0x26bc12582710446))) (q (q (w 0x33c0d5897115ce 0xd6401c861518e2 0xdf4475836d06f6 0x63c046807b06ee) (w 0x187451f407b80c6 0xe9400d408d948a 0x52452940cf94ba 0xec19781c90166)) (q (w 0x301c0d240b380c6 0x76c55d8907116a 0x28e464f803d1552 0x33c05989ab03aa) (w 0xec4f4898d12da 0x2b12059c07b00c6 0xe410d843d0876 0x1f72067c135066e)))))))) (q (q (q (q (q (w 0x39ec3e9854b0c96 0xb5406787310e52 0x1aec36b84d101da 0x4d419b80390c4e) (w 0x9aa067c30b07ae 0x26a42e7877305ea 0x25ac36b8e0d1872 0x10dc01c86290c2a)) (q (w 0x26a40f38a368293 0x3b406781490b22 0x18a44b5898b067a 0x1ec03180b30072) (w 0x2ce1198b6080c7 0x18c1bb8615076e 0x6c03d84e5086e 0x6e01d8a5d12da))) (q (q (w 0x13944b580b31489 0x189c3148377086e 0x18c00d80390c2a 0xec538401b80f6) (w 0x6c53640638036 0x18c01c807b0c52 0xec20f89c48037 0xcc46e7403b8036)) (q (w 0x1ee1fe8b6280c7 0x6e00d803b1391 0x24e201dcc9d1255 0x6a067c71f18ae) (w 0xf020a4c96b0eb6 0x265c614821d0b4a 0x6a0c7c58103f6 0x15aa0d2c96b15be)))) (q (q (q (w 0x161c38f41ab8e0e 0x1aa470141c78cc2 0x6ac39341c98e3e 0x1c7a0d5c3710e46) (w 0x16040d541e79c76 0x1c8c10e8cfe83ef 0x237c104858116da 0xac245421b9472)) (q (w 0x95616f8e388057 0x742135c6251bf1 0x1af403141d18d7a 0xa3e1ee8ca880c7) (w 0x36ba15dc6db1aed 0x14cc4b442f58a72 0x31e06f80c68627 0x156206fc52909cd))) (q (q (w 0x14fc4e0432b8dba 0xd763648b8c868f 0x1921b8c53d134d 0x191c32a40658d86) (w 0x3e61ed80f88733 0x35d2070c6d701c1 0x3cc38b43a38db6 0xf2e0728786874b)) (q (w 0x33520bec1ef02f9 0x27fc37943d98d8a 0x122405886f887b7 0x15e438f86a509f2) (w 0xaea058c6f50d42 0x14e41e542bb8c36 0xf6e4e583da8797 0x32ba1eec3ef1819))))) (q (q (q (q (w 0x1821fcc3830b02 0x1be430a863d13fe 0x10f60d284398036 0x184323864b0141) (w 0x29b430f8c3c8143 0x18e4050443f80c2 0x6a050c4d10c2a 0x28437c44619c8e)) (q (w 0x28600d81a5087a 0x258221ec52d1181 0x34d41e144638a4e 0x1c142b884728787) (w 0xf0e0ff83c288f7 0xf5221ec43d0141 0x2f4a245c7210c56 0xe842458a9d06b2))) (q (q (w 0x1bd45698c290d42 0x11ec4aa83c3042a 0x12c281838905aa 0x1b142e9843d12e2) (w 0x14a42938d3912c2 0x14a44ad89510142 0xee437c43898142 0x284294838912b6)) (q (w 0x3a3c06e89548713 0x9ec4d940dd8dea 0x10f42318d3901ba 0x37605085290712) (w 0xe2606e82b70141 0x2842938529157d 0xf0e26188a48773 0x144c11383f501f1)))) (q (q (q (w 0x2d2417d84f10e02 0x1ddc0638ad503ca 0x1344449888b111a 0x4ec2e582d50d92) (w 0x8941ed40f98b3e 0xbea0f2c223044e 0xe640f28c6b1b42 0x3e439a87010e06)) (q (w 0xe8415382c70d2e 0xd64638813b0b3e 0x854247848b1236 0xb6c24a87471366) (w 0x11cc33585550afa 0x280c16a85cb08f6 0x185431c89ff1412 0x30fc38684bb0d42))) (w 0x1be455a838d04ca 0x2adc36483b90dea 0x149c29485030712 0x3e606e80a11b3a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,54710128814497624928985140),(12,98964570349620),(13,1139459090075525184),(14,124521868339641412000743429),(15,792726454290980997),(21,108313439338637),(23,70126147164364328548991125),(28,66527433515093),(29,41209272787190440511231328546531483668),(30,1013416031312748701),(31,108203214755541699262603271),(33,129659876868988179732037639),(35,91819959591047),(37,1376313),(48,51081027056884454653599809),(49,11363739317949035880468),(50,309521886043736398337828888605),(61,9335097462319832735945),(66,900812294652559497),(67,954862087519273109),(69,3166850113202627106908418604445470220431294481),(70,1035953266741813348),(72,1376377),(73,869295345141801113),(78,389300641935207681905832873525591345864708),(80,9335173945988599160852),(87,2031784),(88,139104932864213),(89,70126147101307335890870441),(90,8596943937406124630164),(98,100064081944630),(99,130869245478019521155612691),(101,9150287705672744869909),(103,9335178526563302604960),(106,100067639189659),(109,6235476935654773530676),(110,76473745325844716591947796),(111,31133566511758590756855830),(112,314463369556634417250026561567),(113,13422567496),(116,13909115278344526790676),(117,1139547610224795829),(120,1013416031648293023),(122,1139534413736255647),(123,13422796872),(124,76473745379887912120393748),(137,1031445275242373253),(142,1071984270166769830),(145,8265100717857529208985),(149,1139531664823124145),(155,9334921801040758481065),(158,16644833400),(159,9334921795539374645353),(160,716156463525953662),(164,9334809159366651600981),(169,9335065917328345866399),(172,98964570316852),(178,963870386419859607),(179,1013416030843011231),(182,544992185599828041),(190,58337681320345773728342045),(196,1135024764445753439),(198,981897982155915292),(199,9335065921725385662621),(200,8191075032088662097983),(207,310374907631947240924395466014091417723028),(208,869298093518217373),(209,1112515014659842217),(210,1139503070607761493),(211,9335174033406887952565),(212,869298093719552159),(213,1139536614571491485),(214,1013430327111630998),(215,1035926878462746676),(216,837758051981418645),(219,4340960596770880803947945057755282),(221,1393954483208468545276599381456186535232176150),(224,702645113209921557),(225,139101979844796),(227,1139548160047816861),(228,626468995062080377694524375208),(232,13872496536165005320245),(233,9335092938926110187689),(234,16643981409),(243,1139548159980830929),(244,9334921799391356649631),(248,1013416030306050078),(251,1139536614907035805),(269,626472620215901428941217923096),(270,123709823770784),(271,1013430876330533017),(272,5829873772402676318229),(276,1315106069726666756),(291,702645112270397461),(292,1324114368627269638),(298,959367338091946117),(300,819750800968704151),(302,69519950026403262925840521),(303,9076667382909313130665),(305,981897982155816976),(309,13134590742770001485897),(313,1139516820879040657),(316,262470492295739760873408970758),(317,9335174021312259989657),(318,307041168638452088749129244700),(322,8449514115399096279176),(323,12483674284),(326,107598678099294884866072612),(327,32039670540121858879045636),(333,71335072983970160288530573),(337,15906668685),(341,19275996696641136275363822350881030152),(342,136904567087273),(343,11363739315200122454036),(344,126941269622481847775969294),(345,7379382259649973657732),(347,9187239740613239431253),(349,13208364209366677250121),(350,1108016912255041711),(358,106115355779217),(363,126035128804232467466305562),(364,1139516821348917417),(365,981897982156275784),(366,6235688627930359955582),(372,76472675527316921807872160),(374,8560158547195238596744),(376,841827035254919523731119710245),(377,11363464596172608667668),(378,84629271876933285769805832),(382,136905774579798),(387,9335043396581295685780),(391,8376892688969619483514553105850423),(393,103367843486942513972305945),(396,93696436745360301518741529),(400,104465886920854),(404,968378385771700374),(405,108203030288100962167349295),(406,9335065917327406243993),(410,8560104498502420471974),(419,299617156656046268773577433113),(420,869298093987192865),(421,128150638163960843855085594),(424,9335065917328211648672),(426,16040648878),(430,933434598162037657476048125972),(435,76472859994753809337155614),(437,106113543676049),(439,139100905971886),(440,1032472521277227706945060118553),(444,106115557081245),(447,71636271295104899744080025),(448,139100369068205),(450,1842008532686258180),(455,1040457421158686757),(456,15436062822),(458,100059920719903),(461,812120101421584147896101642248),(465,2231322579063310946033274303594518),(466,2535581006341135292618278774939677),(467,311992928795602618697247981598),(469,106115691282591),(473,9187302802008508194966),(474,1116998269227958385),(475,1117018059967373385),(479,8560320698774204096645),(480,119860593524904),(481,8301976199304294498320),(485,299616552193145460409961259033),(491,1491011),(492,56494340006368608151984496294695583748),(494,102762421305909871135760404),(495,106115691372716),(496,108311694327940),(497,109411205955716),(498,116008275722372),(499,124804368744580),(508,9335079445719279796381),(516,7822338331541218001049),(517,1026932878649892996),(518,1026937276964839556),(521,108203214796074095909396553),(523,17614096576439607659686152916426702852),(527,105561640083520),(537,1035941177416278150),(538,1035945575865442438),(540,76473745330330724033273928),(543,5050738453127618818064828571656257),(545,1121496923871510628),(553,905323041642455173),(556,623991905946996016830192525476),(560,9335061377438458765397),(562,15053020595190753755202),(564,112709740839044),(566,113809252466820),(568,120406322233476),(569,76473782489606574940274841),(570,160630559239959010684460686724348699263001),(572,74961702855362755492569208),(573,9335079445721830310041),(575,15033417849),(579,1044931881915957381),(581,76473782489595028256030880),(582,1139546510713127093),(583,1139516819939516569),(587,8744770122915042140320),(588,9335174007567559237704),(589,9335097462319430082761),(602,139103322202300),(605,626472923406641085768878587932),(629,12544200349672429617172),(645,12617996333166656798742),(648,10367493556174091501590),(654,122060220711062),(657,1013428127551529110),(677,28409253977494771330067935834976720441966164361236),(678,1139531664957284500),(687,76473819225448391952924841),(694,626464157919780223451028258966),(698,139102919237789),(703,1013416030842953887),(714,117658348167263),(730,693273021577830175329086578713),(742,8301904130163506225311),(744,15436906723),(747,6896306497859711949325325142630420),(752,16711983273),(757,70427788251393435828002964),(771,160632553102207862073846506903507935895572),(774,13208440776058035019846),(776,959376683940782227),(807,170160459558577920281647469926857583411268),(808,149741523498464220750431028799845119221782),(809,1044949476249747589),(815,107599010100150317097787465),(819,130307430383788),(820,138554371571884),(828,16040902862),(835,126452361044070),(847,128150638416193211930918962),(921,136347495833665),(929,9335065917328211648665),(934,138546921807969),(938,109959552311368),(939,16912425057),(945,138546988941409),(946,126033025614159698469126149),(947,1787965337157812228),(949,1823994134176776196),(950,107598678076773038304157764),(951,3514711),(952,12886278269),(954,36572293687334791498874900),(955,3547445),(956,124825944559043676800860182),(957,76473708391824173130383384),(959,9335183005420965167254),(961,3350799),(962,1013402835562471559),(964,9297920205609078169724),(966,968373436425642131),(971,3514649),(972,3547417),(974,1031427681043259561),(978,3547421),(979,1107986125795221654),(981,3547423),(983,3252517),(987,3252519),(989,1783483730447679532),(991,1819512527466643500),(995,2531609),(996,3449141),(999,3481957),(1000,84931318742799567664070676),(1002,3449143),(1005,3547447),(1006,126035018231867610875183154),(1007,9335065917327406260377),(1010,761196308224704645),(1012,9076667379610442629270),(1015,7121109814474292248628),(1017,869298094457823392),(1018,136900539973734),(1021,3481929),(1022,3514697),(1024,812122821762932697843678519313),(1025,9150598490336890790008),(1026,14610298737421724516418),(1028,954843394345042004),(1029,1134987379439861884),(1030,80273342496894),(1032,2941269),(1033,3449173),(1035,3514709),(1039,21103969179244283554915499449956941862),(1043,2474681780119004701627357191184404),(1044,80273342496880),(1045,51180409871725902642736388696281882644),(1046,1024121),(1047,1139532208941039644),(1049,103366958002694580072947734),(1051,963850593599782998),(1055,819735405523927094),(1056,1035908187637710950),(1057,684627416702812184),(1058,1008886589873487968),(1060,3416421),(1061,3449189),(1062,87971199107205),(1065,3383655),(1067,3449191),(1068,3481959),(1071,810728206269186100),(1072,3481969),(1073,122060220211335),(1075,124826092412252981700476978),(1077,1040455223410417811),(1082,8412530547011919970441),(1083,20106967047813608386982015733418360868),(1086,1117012568181407864),(1087,887309742174822532),(1088,9150409303414520447096),(1089,98963630596148),(1090,2040039),(1091,3383679),(1092,99517749108884),(1105,105561505800256),(1112,1040455223679312073),(1125,8560329705973257527465),(1139,1139534414541717664),(1141,810733700538114069),(1144,693273021061321325871452291079),(1149,5030604622928554734056765014597752),(1153,109959686594632),(1158,7859218305040390627481),(1160,108203546837467422882717769),(1164,711649014467035166),(1176,2576138397908276708162469263695894),(1177,139102516814029),(1178,74659729681894429093699748),(1179,968391031162069127),(1180,1139548159980830924),(1181,968374537145360519),(1183,42041886243816699322510839205570715700),(1184,959377233696587923),(1185,103366404595866019574505497),(1187,1031442526463664276),(1189,1032468592268291441402105470996),(1190,9150490364358582894712),(1191,8560158541147924627616),(1196,1139536065151541396),(1212,1022571721747150195846537592854),(1227,1139534415682330781),(1254,2454463747326441678224943078383636),(1255,64987400661665223802036359),(1256,99516809379987),(1259,1013429776952729733),(1261,990910129817165977),(1262,65969876167093161339265914265216925700),(1265,16644571256),(1267,136900540088392),(1269,1116972980930379896),(1271,1026930674659663941),(1277,74961850249144416401670215),(1289,19275996696640531701773554442796867654),(1298,812120101569158104334538973254),(1306,1139540463197888669),(1313,792726454290939941),(1319,881448370657337257603008897060),(1327,1112516666678870180),(1331,1024065),(1339,1035927977974374454),(1342,9150431835156351197269),(1343,29319661174406345270697992),(1344,12618009843414641926169),(1345,11363577188362450542617),(1347,3383639),(1348,3383607),(1349,2547993),(1350,19607897943394122334570776875350802452),(1352,30225580658762184805892100),(1353,16711131190),(1355,84931392682915844300881942),(1356,12617996333166656643094),(1357,1139516821348982960),(1358,93694961032856553415680031),(1359,626461740068109465145184551058),(1360,103366367693365725098336287),(1361,1139548159443828909),(1362,1031430430090764457),(1363,139104798736604),(1364,1139534413736370321),(1365,9297884160865784561694),(1366,9335169517714511872120),(1367,869282149525799048),(1368,108203214782563847118823494),(1369,21103786602893413379338831127438868488),(1370,16711753897),(1371,98964100153396),(1372,16711139382),(1373,9150310206077084893214),(1374,981897982156111924),(1376,103668968123693699798007840),(1379,1031445275377049801),(1381,2548021),(1386,3416405),(1388,8707894651363880632489),(1389,16712007863),(1390,1040449725517078678),(1392,1013427028241260745),(1393,1013428127148531847),(1394,136352327786616),(1395,106115355779241),(1396,693273020434010430175254290440),(1397,689132665060360244),(1398,8701411239907704825711267949256729),(1399,689132664120836148),(1400,262470492037476332793191841836),(1401,2040023),(1402,1022566885453503851782761398294),(1403,2039991),(1405,136905708085417),(1406,1139548159443738805),(1408,3088693),(1409,1108007568822427798),(1410,100063947661366),(1411,11363577185613537116185),(1412,93392766444406249623830548),(1413,16643973207),(1414,1139531664621707438),(1415,1139527817807241364),(1416,1044947826982305928),(1417,105015844151461),(1418,3416373),(1419,84931429423264009921380372),(1420,103065206037019005284663316),(1422,2924885),(1423,9187509989583680348329),(1426,855784546259771542),(1427,7895931627206777421888),(1428,139102986403949),(1430,7785350250756039655556),(1431,1139534415481462938),(1432,1107986124788383795),(1434,16643981377),(1435,1108003719121903763),(1436,13208332683068834390054),(1437,1139548159779184797),(1438,9150148067694473830485),(1440,1139516820409262233),(1441,905311496300576913),(1443,8560320698775009566884),(1447,1031427681043259565),(1448,9298203974172413624516),(1449,93091568025198314727579684),(1450,15975272215088604815385),(1451,100617461989524),(1453,314471832406338143370275766292),(1455,756683907134595081),(1458,9335097462319832735908),(1459,138546988941377),(1462,76473708599011747832791112),(1463,136905708314793),(1464,9335160511064878760114),(1471,11474298200596664598550),(1474,8389525601),(1475,106114684543133),(1477,106115489980583),(1479,869298093920936096),(1480,8412616116498780954676),(1481,84630747904707702707920916),(1482,824258248953725061),(1483,16912465985),(1484,1040433780048076967),(1485,103367843513964111937658905),(1486,106115557138606),(1488,1835073),(1489,9335079442971306139816),(1490,963870386419851397),(1491,93090424309049696622772249),(1492,314463369482712331315556114457),(1493,9150409317707030757496),(1494,99437395434389155948429320),(1495,9335097462319832473764),(1497,2810165),(1499,1785067471473744751977227037753366),(1500,19275672138467955724196192034754838548),(1501,19275672138467955724088101795205906440),(1502,6715326459403781218327),(1503,8560320698775009263749),(1504,99437395542479395497361416),(1505,1031445275242299525),(1506,990909030104334357),(1508,963854442091814998),(1509,19275996696640531701791573239889805385),(1510,1108007568553975958),(1511,905316444572688532),(1512,102762421323924269040902169),(1513,93998262389909286474366996),(1514,125352782274665),(1516,128150822743997068924469279),(1518,1139540463198052540),(1519,9334921796642577686697),(1520,869294244556046352),(1522,841837009925958029095454613524),(1523,136903963353284),(1524,981897982156251301),(1526,106115489849489),(1528,130870905874168127435481113),(1530,2150128559605231334346751075393563),(1532,3137895),(1533,963857191877664901),(1534,9076811512392852299974),(1535,1040457421158686884),(1536,71637267518359673010102420),(1537,118210789040275),(1538,9150553435095270719608),(1539,1116958684661604383),(1541,105561640116288),(1544,136905708314825),(1545,314470321470415540720478142508),(1546,59157542118928731860879054290394054676),(1547,17281748995341499459303909360840900616),(1548,1013428127618302111),(1549,1107994922022486151),(1550,9076838533990616055943),(1551,19275996696640531701773550594036367368),(1552,141574247927619700844751997859378682314760),(1553,76472970796818189708927124),(1555,815249399827603589),(1556,1139534414541824160),(1557,869295345208918173),(1558,9150485846462082768921),(1562,160632552899383761503378287184471839129619),(1563,869299193432563872),(1564,125357748330601),(1566,136900540088422),(1568,76473782476075430529114247),(1570,1035944471051493460),(1571,963880278937100359),(1572,1139516820744831124),(1573,959382182505652377),(1574,124807187701924),(1575,136347965694072),(1576,16644022392),(1577,812122821762932697843544236040),(1580,126456051982423),(1581,819742001116930071),(1582,1031423832416747653),(1583,139104060407987),(1584,869295345141809302),(1585,126451958227045),(1587,9076653868811560345735),(1588,4990002658265853808802149428289682),(1589,107598678099293235598630948),(1590,1139534415078768788),(1592,139101174472878),(1593,614092617205122999913261350983),(1594,102763306749625409194074141),(1595,9076870068535266418886),(1596,9150620958301275168879),(1597,959382179284066437),(1598,1112506216687542405),(1601,991297),(1602,16912425025),(1603,9297978755151536250903),(1604,9335115476717939490980),(1605,2064505),(1608,9298185943824139460677),(1609,1139548708260118654),(1610,1121500773102297238),(1611,16712007895),(1612,959382732328190084),(1613,125356406153333),(1615,1139516820879122592),(1616,1013431976714690761),(1617,7047444454062500708488),(1618,103366241173637),(1619,9335079428127093751968),(1621,1013430876867518665),(1622,1866199586675050582155596822380552),(1624,14647012062339038109700),(1625,1130538760830238870),(1628,869299739899117598),(1629,157906306158329487247986210662206088093716),(1630,7674777890300112208007),(1631,1139527817807634633),(1632,59487983381331663684235822655876169829),(1633,119860593524862),(1634,84930285846742924660236313),(1636,767558489956262898957153460249),(1637,107599010140684363347304516),(1638,70126147096801536703266948),(1640,1040453574143418569),(1644,1139516820879220884),(1645,113944505377854945593819144),(1646,20106967047813607907177487843408920584),(1647,107598678076773038438522948),(1648,1139516820879220900),(1649,881448370657337264750505599044),(1650,1013430875927609489),(1652,12618036865012607426579),(1653,1040449725718405270),(1654,13134604256868827963460),(1655,767558489734897463723427094553),(1656,30830043577577798159613956),(1657,8043748802220925706372),(1658,981902380337037398),(1660,74961592138865116760277112),(1661,968389382095954055),(1662,812120101569158100485777981445),(1665,8412674679794329354372),(1666,2109620692288900960889202582781972),(1667,2353014557480190524965911041089556),(1668,2941239),(1669,103065427659189656555765810),(1670,15385107033861393260612),(1671,93996048654502607250948104),(1673,119860593524848),(1674,959376134184804486),(1675,262463237744553761983627837444),(1676,16912228417),(1677,999917328266616967),(1678,1040453574142902404),(1679,7895918079571503816727),(1681,1067478469435760772),(1683,767558491468895913001336619015),(1685,9076653868811560542377),(1687,981886983952621719),(1688,515044718053547161499015979150),(1689,1013428127551529120),(1693,9335178524913900683425),(1694,113945612209534162084184086),(1695,120960574963845),(1698,4300366066397728991315568748576912),(1699,609136020865038158979241525385),(1700,92367097765961),(1701,756690505009897493),(1703,1376353),(1704,2040019),(1706,125355600846953),(1707,7785431306752970793092),(1708,1835176),(1709,87971199090823),(1711,126455112474729),(1713,138553498861689),(1717,693273020434118520415205924886),(1720,990909029500035205),(1721,1031441426146336915),(1725,905311496300576903),(1728,255046176716743414041964478484),(1729,1031445275242807497),(1730,812122821762932697843544301585),(1733,1013416029299327124),(1734,762606126184779812882075762717),(1735,905324141154082951),(1737,869282149525799060),(1738,905316444102901908),(1739,1139548159443738781),(1740,1031441426750709908),(1742,67),(1743,1013431975841890449),(1745,93696437024583479422345241),(1746,767558489956258394258014412822),(1747,1108007568553951367),(1748,117112082899092),(1750,1013431975909269657),(1752,130307430326444),(1753,1108003719927357575),(1755,1139548159443837125),(1756,1139534415078768836),(1758,2039913),(1759,8560081976655523029127),(1760,1139528917520589001),(1761,936859236700815465),(1762,1126035161941164083),(1763,1040432131183288470),(1764,138003609215111),(1765,1324087980348203017),(1768,1031445275242733716),(1770,968358042658701438),(1772,103065390765701509539364920),(1775,74357129229057803246780548),(1776,1013430876196348064),(1777,139104060408019),(1778,8456708193),(1779,999917329071923353),(1781,905316444572688534),(1782,1031424932129874068),(1783,9298122900031526633561),(1784,1135023667215736916),(1785,138555109671032),(1786,71637415128354257066598598),(1787,954862087519248519),(1789,981901280825409620),(1794,9261310487124506099878),(1797,1013429776953188487),(1798,126451958227017),(1799,113643491687322916674248729),(1800,56830784658964547859598668365763633174),(1801,1022566885453503855081363529753),(1802,1013429776953188478),(1803,693273020434118519865450110998),(1804,792726454291046533),(1805,1112506219103461523),(1806,1013416029299310728),(1807,138555109081201),(1809,12214804599),(1810,20106967047813607907177487843408920596),(1811,255046176938117856474140295190),(1813,138555109081185),(1814,136347831435361),(1815,136353804632183),(1816,123153691910240),(1817,9076667379610442653865),(1818,9076766473646994022553),(1819,123153826127968),(1823,15033376864),(1825,136905774579814),(1828,262470492037476332790507159556),(1829,869295345141883030),(1830,122060220588179),(1831,83571407527960),(1832,314463369482712331315488989209),(1833,4300366067002634613973448747712537),(1834,711654505246302225),(1835,1117009261793714201),(1836,15436030071),(1837,4665253821764709466716842863304724),(1838,954848886466486293),(1839,1013430876397641881),(1842,67103316016415098771914884),(1843,1067459227310989472),(1845,8560329705974398263431),(1848,138551350993009),(1850,990909029500002437),(1851,8117526773515532419205),(1853,11437373172956055117849),(1854,20106967047813608054895584762044809236),(1857,8523817067),(1858,87971199082632),(1862,136904567349449),(1863,16711983305),(1864,8301994210403799998597),(1865,1062179152141161841785389129750),(1866,765073542712670575809599315990),(1867,9335065917328211706009),(1868,93697912804642322722840601),(1870,896324638145159302),(1871,119687567270473414545522717),(1872,16711999657),(1873,1139534415213011140),(1874,1139534415213011077),(1876,1107989974220185766),(1878,135802303979684),(1879,1035941177416278183),(1880,487303957653347351237809703419572113162244),(1884,8523332621290513662121),(1886,16912466041),(1889,7261830582517546880698291272990743),(1890,869298643810984093),(1900,107598678058758090038738980),(1902,810731503327289365),(1903,810733705034899477),(1905,138551351017593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722853 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e40f2cab50931 0x286050852901ba 0x11e206ecb350035 0x28406e40f98b4a) (w 0xe26050896c84cb 0x1e421c6cd090c01 0x21fc0c143998ef2 0x2ebc2fa84510806)) (q (w 0x2c4c33187210d52 0xf541e783a907be 0xd7c10d89068773 0x327c1da421b86b2) (w 0xb2c33343db94d2 0x2e940908a351682 0x27140c28e851bd6 0x2db453483db0e66))) (q (q (w 0x1f451c84e50a06 0x29c446f8a050712 0x14b4293877b0ba6 0xf6e05082650a52) (w 0xf6c1fac21515c9 0x14b446f85271472 0xf6e0508a7104ca 0xea201c8fb1bd5)) (q (w 0x26ac364877b0436 0xe241ed8a470806 0x237c2938529140a 0x263428182650a5a) (w 0x6dc6f5403b8142 0x1f7c19681851d0a 0x140c201803b138a 0x1f42938a3909ca)))) (q (q (q (w 0x237c2948a050712 0xf6c52382650a5a 0x149c51c83f50142 0x29c4132852d11be) (w 0x1d0c572403b8142 0x28e429688df0076 0x29c41c482650a4e 0x39c474403b8142)) (q (w 0x11d434d8bb68143 0x522073c1350dbe 0x67a0a4c9610a4e 0x1c9c1838707053a) (w 0x160459d83830aea 0x8f40ff8ba4833f 0xc1444481850302 0x2bdc37a86a710ea))) (q (q (w 0x6dc05088c0836f 0x130c2e240a1833e 0x63c23d85ae833f 0x8242e1821d12b6) (w 0x14a446085030b02 0x3cc55b418f8a5a 0x52401d818f11d2 0x140c05081a50a52)) (q (w 0x28601d814901b2 0x2842948e8f12b5 0x85465340a1834a 0x63e43087d68293) (w 0x3b72050c0a112d9 0x3b44c881a58e8e 0x694471803b0036 0x28415b803b0036))))) (q (q (q (q (w 0x6de55a80a0834b 0x282400d8a65087d 0x6de23081b70142 0x3cc030882f08e5) (w 0x24fc30a86390d42 0x6dc2d886f90dea 0x69401d85030036 0x3cc25d41b78142)) (q (w 0x6dc2938529156e 0x28401d8503034a 0x6de21c80a0834b 0x1b141f78d0d10a9) (w 0x19245268a410576 0x6dc37c861500c2 0x6c55a8b1f1d42 0x6de05081a509ca))) (q (q (w 0x6940db852903c9 0x199400341a58142 0x3760d280dc836f 0x28145e7821513c5) (w 0x149c29488df1472 0x2840d280dd0a5a 0x258a01dc03b01b2 0x256a050c95b0c4e)) (q (w 0x320c00d40dd9a92 0xf8a00dc03b0a56 0x186452b41a58856 0x318c04641e59496) (w 0x7fe3548722811b 0x86e501861d13f9 0x5ca11ec01b12b9 0x2c2417c4265952e)))) (q (q (q (w 0xc1e2888172856f 0x2c3a196c4dd10f9 0x30aa1c1c10109be 0xb428043898416) (w 0x170a1edc407177e 0x2aec4958c2901f2 0xb2458640f99472 0x95c14343f587a2)) (q (w 0x15c42be8dfa84af 0xf3c09583d48807 0x10ae3198ada8257 0x9c4243829d047d) (w 0x10f615a82868873 0x1aac3828cbf10f9 0x232c69f81a4887f 0x118635886b305ce))) (q (q (w 0x34fc22f84dd1005 0xd52231c40100ee 0x1ab430588cb057a 0x94c374872303fe) (w 0x121c0228baa857b 0xf241768b250646 0xaf41b68c71078a 0x327c2bc82530dd2)) (q (w 0x8d45df42ed8856 0xd8c3df43558b9e 0x9ac402435b86b6 0x10ae28689dd09ae) (w 0xc8a23ac4810815 0xaf464f8461078a 0x18d412986e90af2 0x118626c8cf0857b)))))) (q (q (q (q (q (w 0x1aac26f8d970231 0xffc2bc8d830a02 0x14341cf846088f3 0x1b7c5438e1315ea) (w 0xe7e09a830b07ae 0xf82230c5391859 0x101c202800b001a 0x11141f68416880f)) (q (w 0x83c09543ed888e 0x104285441786fa 0x2a1c09a8af5073e 0xe7e09a8bbc8083) (w 0x36e2052c0a50171 0xae463840b98816 0x752223c3d307aa 0x2ad46a744918a62))) (q (q (w 0x38e29780e30922 0x13e2248c8831315 0x12762b9849989ba 0x75425bc7411bc9) (w 0x12ee07e882883ab 0x39ec1958363074d 0x2c54544885305ee 0xcbc0b987930f22)) (q (w 0x1b1c072813505aa 0x18a1d3c5cb0c2e 0x12fe19881730f8e 0x143454c868b05ed) (w 0x1e4c3c88b15150e 0x4bc07284e782e6 0x3a4c3ec44f3867a 0x141e09d8e7b065e)))) (q (q (q (w 0xe8409d8b7f1539 0xfcc02d801c8a13 0x23c11280a301de 0x11945fa8783070a) (w 0x289200ec18b030e 0x389200ec01d0966 0x2a1c708408f81b2 0x1bbc43d88710fb6)) (q (w 0x8ac18040a38da2 0x22d402f8a04830f 0x9fc14083ba8967 0x5cc3488b168777) (w 0x2a1c54044e789ce 0x46427f450d8f22 0x34003800b07ca 0x13e227fc661080e))) (q (q (w 0x143e38f8d3f1a46 0x365a283c3a10a0d 0xcbc47145118b0a 0x2f042224527935e) (w 0x20943978b548a57 0x186c20a83130746 0x14c609a85910b96 0xe32299c68b1989)) (q (w 0xe365db83170d32 0x2b022a1c7051a25 0x242c285855503c2 0x12e420a813b0a1e) (w 0x28244d786390a22 0x2bdc37c86a10d4a 0x1bd455a8595125e 0x3a8452b8503091e))))) (q (q (q (q (w 0x5cc28683a68a93 0xe9e09a80e503de 0x82c53f805f1171 0xdf40d0812b125e) (w 0x10541d3890b0b0a 0x22e21d3ca651392 0x14c02f8275059e 0x144448581ef0a56)) (q (w 0x90431c8b6f0d42 0x4d41d3838d1496 0x152447186db05aa 0x282420a84b90c3e) (w 0x27247508a57156a 0x9cc2ca850a874f 0x17c3c888b9150e 0x1436281852b02e6))) (q (q (w 0x32e416cc2d90765 0x26bc092812f125e 0x242c16783888767 0x143402f80e51172) (w 0x327c0ed83b30a56 0x152447183a7135e 0x282420a84b90c3e 0x27247508a57156a)) (q (w 0x213c5218c6a8713 0x389c576867d0482 0x9cc16785950746 0x140c029805f1172) (w 0x172c20a84b90c3e 0x21241468978874f 0x305c3fc87f705de 0x292c36383a7088a)))) (q (q (q (w 0x327c15683b303b6 0x10541c48527065e 0x2ad4504861f0972 0x3a8452b854911c6) (w 0x7540718a6d1392 0x12446a785b11742 0x73424a801c851b 0x344c12282430396)) (q (w 0x389c3d587fb03c2 0x2a1c48285730b06 0xe8452288251042 0x18e428585110a1e) (w 0x1a8435289a90c2a 0x2bdc37c8c5b1252 0x164446e848f0dea 0x311c5018a5913ca))) (q (q (w 0x3a845288503156a 0x24140be8d6a803b 0x1a8473d85110716 0x20945b787db0f32) (w 0x4d41978313148a 0x2ad46238a030a62 0x5ac7508a510a06 0x16c45d089c3003a)) (q (w 0x12446a7828d0e8a 0xb620bec0e303aa 0x4940978929075e 0x24a426c80c68397) (w 0x22cc3da82730002 0x15c02e805f1b96 0x26a44f280e502e2 0x17c1cd40018f32))))))) (q (q (q (q (q (q (w 0x4482820b1166 0x209441086750ff6 0x72c2858e270746 0x110c0ed86150b96) (w 0x5f44d48c9f15b6 0x29445018c47003a 0x1d144e18ea1156a 0x12446a7828d0b22)) (q (w 0x38c2d885031742 0x1a741c6400183aa 0x69c37a401d81ce 0x2e844e440e386ee) (w 0x7542d880e301cf 0x38c4e1417d8002 0x40be87490e8a 0x38e4b0800183aa))) (q (q (w 0x5f62cf81dd09e5 0x4ec2cf83a10145 0x23e0ed808e8147 0x69e2cf81dd04c9) (w 0x5f629c86d102f9 0x4d473d83491c49 0x383c43d87db067a 0x28a0e5c6d10a72)) (q (w 0x3944e641cd866e 0x1444391890b06b2 0x82e072806283c3 0x99629c85351199) (w 0x1712146c59f0a11 0x141c48342ad9576 0x15e469f80b885b3 0xbbe20a83a28173)))) (q (q (q (w 0x68a00ec1350039 0x38fc51c41a386ee 0x13e21a4c0010627 0x3f4499800b07c2) (w 0x172423d86ab021a 0x15e410a847312b2 0xe362a189388713 0x238a1cdcc931271)) (q (w 0x107c4e443a79c9e 0x19c05243b39906 0xb34052c47100cf 0xdb463884cb01fa) (w 0x360c69f84fb0056 0x127439185111546 0x344c20fc70509ba 0x15e410a85c91266))) (q (q (w 0x1cfc20f8cc28887 0x8542e489330886 0x67220fc3b30af2 0x2ac0ec81d701a2) (w 0x24a410285ab0756 0x31c4482898b02fa 0xdec1be837706da 0x262a055c46f06b2)) (q (w 0x39220cec9050416 0x33a420981d789ae 0xf2c1b341d99066 0xf2e482898b1352) (w 0xe2210dce0d0435 0x394485441f883e 0x110e1ac837d139a 0x110c0e18bc50395))))) (q (q (q (q (w 0x784355870715ce 0x1af429c86d10736 0xdf40ce444585aa 0x814239c2e906b2) (w 0x111439f81cd1252 0x1f6c3bb8e7b0716 0xbac35e8e0f10f6 0xe9c29c86d10af2)) (q (w 0xd240488503083e 0xd44047854c888b 0x23e52589910d72 0x1ae40e680f51251) (w 0x1114047873f148a 0x1b442bc8135066e 0x140c20f83a70a72 0x242a222c3490122))) (q (q (w 0x54c01e892f0b6a 0xf41e5447b935e 0x1e6423d873f1352 0x1af419e8e0f10f6) (w 0xf2e29c86d105d6 0x40c2468c6708d1 0x4dc5ef82550efe 0x1fbc1bb8afd05be)) (q (w 0x1c2c1cd8991135e 0x12340818c6884ab 0x2f7c66c81530efe 0xddc57e82df026e) (w 0x95439f898b1352 0xe9c2bc84450796 0xd240488503083e 0x170410285ae84ab)))) (q (q (q (w 0xe344998c2908d6 0x9545ea8c390e7e 0x9561a485790a06 0x1c145ee86611985) (w 0x15e416a81e10886 0x8cc3568300871b 0xf2a1cdc37715fa 0x14e43688991071a)) (q (w 0xe6c281841f074e 0xd242bc809104aa 0x39ec1c58472871b 0x24a43ed8777040a) (w 0x383c1e581cd10f6 0xe3439f898b0d7a 0x107c1d385390da2 0x24412a839b0a06))) (q (q (w 0x11e20e6c3490af2 0x18745048a5706aa 0xe3630a8a6d0c52 0x3394285843b1405) (w 0x39ec17a88b30e62 0x2a1c3cb81db03d6 0x1f143e684bf1512 0xdf4482819d01ca)) (q (w 0x1cfc4c5853906b2 0x9541cd81cd071a 0x107c1d381350af2 0x6761a480910a06) (w 0x2f7439186610a85 0x5f41b342f58af2 0xdf40ce89051352 0x1cfc4c582f506b2)))))) (q (q (q (q (q (w 0x9541cd81cd071a 0x15e4281841f074e 0x242a0bec0910692 0xe2c733819d841e) (w 0x72c73d866701ca 0x21ec22187db17ba 0xcdc04786ef05aa 0x14e43688579026a)) (q (w 0x2a6a047ca4b0d72 0xf2c4d78991026e 0x2b9c10f83a7011e 0x119c2bc89390e0e) (w 0x23e048834902fa 0xf2c0e580d912b1 0x1ae433381871316 0x1cfc0558a4517ba))) (q (q (w 0x1ab43838ae7011e 0x2441d384671272 0xd242bc817d043e 0xba4072819c811f) (w 0x39ec573838b0396 0x78422187db0e0e 0x383c1e582d510f6 0x14e436889910d7a)) (q (w 0xe6c0be821f074e 0xd242bc8091011e 0x8141d582e8826f 0xf2c33180a31252) (w 0x262c5ee86bd067a 0xe6c09b873f0156 0x2441d38539011e 0xd242bc817d043e)))) (q (q (q (w 0x2f5409f838c811f 0x182425685c08147 0x30e409bc4230982 0x182a09fc615011a) (w 0xa1c10d8677049e 0x1c1c09f86631b06 0x1c8c0ff86a10d56 0x28c39f80ab17ba)) (q (w 0x87c1d3808f0c2a 0x2441a4857902fa 0x32408c408f8766 0x281423082ee8123) (w 0x360c650832c8147 0x118c26f894c8157 0x25b45028cbf08be 0x79c52384890c4a))) (q (q (w 0x185453485791272 0x15e410f8388827f 0x676047896c82fb 0xddc0c3866717b9) (w 0x72e2bc89390d5a 0x294c30486350171 0x1f6c44987350cd6 0x6740e5898d1cf6)) (q (w 0x12b4253892b0742 0x237c585858b0b56 0x29c43a389c502fa 0x1aa4350850314d2) (w 0x1c1443e86fb0d56 0x23c1a485791272 0x28c5f8885c839b 0x4d42e5866b1222))))) (q (q (q (q (w 0x127c15640a3940a 0x19dc48386130a0e 0xdec638837d1732 0xb6455d41e1938a) (w 0x7841ea8255841e 0x72c4c680a314a6 0x3284230896d15ce 0x1c1c382887d039a)) (q (w 0x449c86a10d52 0x5f446f8a470af2 0x29a45388747138a 0x73604785030692) (w 0x5d207cc57901f1 0x1f34020879700ba 0x241c07282f70f8a 0xb5409a835906fa))) (q (q (w 0x16bc07a896c8083 0x29a45388747138a 0x119c04785030692 0x17020f0c1cd08d6) (w 0x2f4c73d42ad898a 0x241c39880e505b3 0xb541ac837d0082 0x9542e24041865e)) (q (w 0x28c0208bdd090a 0x281452380010d8e 0x140c0be88df08c2 0x7342bc81e1055a) (w 0x29a45388747138a 0x305a020c349011e 0x2e2c1608ab318e6 0xa1c1e6805f097a)))) (q (q (q (w 0x199406c8ae7116a 0x153438381db042e 0xd445ee81ff091a 0x1044c6837715fa) (w 0xab4502846112da 0x15e409a81cd03c2 0x1d1c4e2817d11be 0x140c1a48a6914e2)) (q (w 0xfcc6294041811e 0x212454387fb0856 0x1e4c3c887950147 0x4bc072805f02e2) (w 0x263448388b5180e 0xf40ed82171576 0x11840ce8c9f0396 0x29744f48001140a))) (q (q (w 0x5f446f8a471616 0x29a45388747138a 0x125402089ab0a06 0x15e449c870510fa) (w 0x207a0e6c08f0692 0xc94193838b0482 0x46452980c90cd6 0x83c4b681cb057a)) (q (w 0x8744ac8d3f0b16 0x1c1443e81cd1942 0x1a8435586ad0df6 0x291c58585791272) (w 0x29c43a389c502fa 0x26ac281834914d2 0x28a0e6c08f0082 0x1e4c3c887950822)))))))) (q (q (q (q (q (q (q (w 0x26340728171182e 0x12f45598a5303a6 0x22d4603812f00be 0x76c10b8abb120e) (w 0x11840ce8c9f007a 0x29744f48001140a 0x5f446f8a471616 0x29a45388747138a)) (q (w 0x1044d585030692 0x7142d74041811e 0x11ac02080f9055a 0x428181cd08ce) (w 0x29c43a383490af2 0xf82020c08f14d2 0xac07e82c900ce 0x144427d8d3f18e2))) (q (q (w 0x137424e87231546 0x24cc265887d0e0a 0x15e410a821f0b92 0x19e07a892a8057) (w 0x27145388415051a 0x2e3c70240a3865e 0x83c1be85110356 0x141c1468907081e)) (q (w 0x19c2e7832f0af2 0x28c529862f00cf 0x237c2308a0514e2 0x27141cd898d0056) (w 0x2acc4fd40a38af2 0x39402f84bd182e 0x2aec48388b5025e 0x327c01e81db042e)))) (q (q (q (w 0x28c4d540f9938a 0x6741cd898d01f2 0x281401588df08c2 0x27141a485790002) (w 0x23c5348a710e8e 0x39dc08c40a38082 0x21f425084a7043e 0x144457e86610156)) (q (w 0x127435584df0e3e 0x28c6e88d8307fe 0x27141a485790082 0x23c5348a710e8e) (w 0x263403389aa8083 0x291c230839b05da 0x189446f896d14a6 0x15e4502802b0c3e))) (q (q (w 0xae30a89c514d2 0x1a843548137087d 0x4fc38f40678af2 0x291c30b8a5300ce) (w 0x19e30a8a690af2 0xf6c43e821f0231 0x137c26e851115fa 0x360c24d86ab0d5e)) (q (w 0x185401580671ba2 0x29c43a389c50082 0xd242bc808f14d2 0x39ec39883a28057) (w 0x20044544041826a 0x1dbc5cd892104e6 0x244420a885b0ffa 0x19e4b08ea11462))))) (q (q (q (q (w 0x105415d872d0a15 0x1f643b787d710b2 0x28e5d089b8811f 0x2ae39a86950a25) (w 0x167c07cc13b0742 0x2164490876f111e 0x244420a848f10b6 0x28f451886430cd6)) (q (w 0x1b2c37086f9133e 0x28bc4fc86f515ee 0x23c0204137946e 0x172c20a8a3d0cd6) (w 0x3a840758a311302 0x28bc015813512c2 0x10629b8001146e 0x1044cf80671479))) (q (q (w 0xac09b88d30a6e 0x44fc8a37145e 0x38a000c0010146 0x6000802b0bc2) (w 0xac0008ab501c5 0x2e2000c02b1b7a 0x1aac6dc40418d56 0x23e42c8bd880cf)) (q (w 0x15e40f389330081 0x28e35086f08083 0x2f7439185e700cd 0x378c6dc40678af2) (w 0x38e2bc840709fe 0x1aac0e3800b07c9 0x38c6dc83830226 0x28a071c579080e)))) (q (q (q (w 0x19e2bc872300ce 0x25ac4ad861f12c9 0x26cc30f89bc8147 0x2c400040eb9386) (w 0xae11e80018056 0x283450a87451435 0x20ca089c01b0002 0x1cfc50d41378d3a)) (q (w 0x285c09fca150277 0x67600d800102fb 0x6ae4da87471435 0x223c57b80f91335) (w 0x167c42d88590ede 0x286c48e8911188a 0x105436d8a0f01ea 0x6c50a8ea11422))) (q (q (w 0xac50a81ab0002 0x44fa8113033a 0x6c09f40f98036 0x178450b41138002) (w 0x6c07c802b0226 0x1cfc50a40f98002 0x44c55a8a16833b 0xac07c80010036)) (q (w 0xae7478a168003 0x2f605e829f1a61 0x3e6336841b1561 0xf541e982bf18e1) (w 0xb3c03c8211017e 0x6ae08684ba8227 0xffc03e863b08bd 0x1ee357807a838f)))))) (q (q (q (q (q (w 0x73634c85050bf9 0x33820e9c63b168d 0x69422d41e18466 0xd5403e8d7307fe) (w 0x9563148a08834b 0x10d4005807b197d 0x71c24e845b093e 0x29b203dc3ff00fa)) (q (w 0x18a4482425584aa 0x1c1f2427391ea 0x295c3108a08851b 0x7c60f88954855b) (w 0x8ea15ec10d1999 0x2bac47140298052 0x31c41e28d2a857f 0x3892174c6b30d4a))) (q (q (w 0xb72176c33d01ca 0x17467e42dd81fa 0x10546748eb085df 0x25e4188860285eb) (w 0x1d0c4e1431190a6 0x12f460b432d9316 0x94c3748ea88693 0x2a1c42982f486ab)) (q (w 0x734684831486cf 0x16c3b241cd8d3a 0x89c1f980ef0112 0x109c31a860e80b7) (w 0x3be08b8c5c8113 0x29721c1c4db0a35 0x336c37743899d06 0x29945798388871b)))) (q (q (q (w 0xaf427c43899446 0x3a437742bd8a02 0x3a635e833b06be 0x29ba1afc6d91b45) (w 0x31d201dc03b189e 0xe6e36080f31632 0x2d4215cc2b9186d 0x6cc0cb43cb8d46)) (q (w 0x3460e780d1069e 0xefc4f543db8e46 0x1046571844b03ce 0x106e235846f0995) (w 0x1c1420d8d8303cd 0x10441c3441f8ae2 0x147435187231546 0xf6c0c981951606))) (q (q (w 0x7ec382846b165e 0x15c42e085c3040a 0x107e26e841e8823 0x10442654423942e) (w 0x11bc211801b1452 0x170c10185c108d6 0x1d1c51344118ae2 0x304437182fd136e)) (q (w 0x1c142b8841b03ce 0x8142e084110002 0x10462b885c30406 0x11c220dc759144d) (w 0x112c5818a5f0472 0x10ae571851d0892 0x26da21dc6cd1459 0x79c215843f8836))))) (q (q (q (q (w 0x64c2e084110002 0x7ec0ca8387039e 0x1c7c15085c3040a 0x132c38285710e46) (w 0x170c101846b08de 0x10fa0c9c5710b82 0x10440008193165e 0x64e2b885c3040a)) (q (w 0x656382846b1271 0x1c8c0d98b2f0835 0x132410c801b0e0a 0x15c42e183bd0b82) (w 0x6c40c041cf8326 0x14742268723069e 0x64c3828b2f07b6 0x7ee2b885c30b82))) (q (q (w 0x73c0fd801b0835 0x16c40fd8b26839f 0x28b2101c5710b86 0xe1e00d82a18e7e) (w 0x289a208c12d1c49 0x29da1c3c01b070e 0x14fc7078173025a 0x2c543cb8873074e)) (q (w 0x104220dc2f30f9a 0x230c0d789730a7e 0x24ba0d7c6bb0836 0x231220dc9290e7e) (w 0x25ca215c33d0662 0x6bc21588c3066e 0x17cc1ac82230836 0x1124225872303ce)))) (q (q (q (w 0x3b7c35186cb0dd6 0xf6c57e851f0a3a 0x13242e181db0432 0x6cc39141af8b82) (w 0x138459788b1035e 0x1c140e78203070e 0x15c400d81930b86 0x22cc39f88b8835f)) (q (w 0x14740048432839f 0x1c8c1a780d1032e 0x10ae366838c8407 0x110e29f853b1199) (w 0x2c0a21fc01b087d 0x80e10186e707b6 0x85c106843f165e 0x11ac23781af0996))) (q (q (w 0x15c42e185c10e0a 0x11bc10141af8326 0x64c2b885c30e0a 0x8342654203965e) (w 0x170c235846f0406 0x28b2101c5710b82 0x85c4db820d8e8e 0x11bc10184cb144e)) (q (w 0x15c42e085c308d6 0x3a3c0f3443f8036 0xd7c5658a82888b 0x6cc10c8afd131a) (w 0x1bac39189ab06b2 0x2cbc1ed851f14e2 0x237c4958a2909c2 0x1c1421f84c9088a))))))) (q (q (q (q (q (q (w 0x64c2b885c10b86 0x28a20d9c1af0036 0x1704382844503f6 0x15c40d981af0036) (w 0x11bc0d982130996 0x15c42e085c308d6 0x6ce0008a0a835f 0x6c20fdc62905d9)) (q (w 0x13746368553069e 0x1c8c0d985710e0a 0x15c42e187050406 0x108a0c9c1af0326) (w 0x15c40f384c91d1e 0x107c50a813b0e0a 0x17040c981af0992 0x18a4513413b8ae2))) (q (q (w 0x2e4460a89828327 0x31c40688b24835f 0x4ea068c723078a 0x1c14068413b8b46) (w 0x1c8a068c04b0ae2 0x34ec2a941b185d2 0x15c4382804b0362 0x17a411f40d181a2)) (q (w 0xacc0f3c27504de 0x92c5928bfb0e3e 0xdec1e283c918e2 0x1c142b88afd01a2) (w 0x85410b82050276 0x19e416140d18096 0x2fec0f3806f015a 0xf24638824b164a)))) (q (q (q (w 0x1c8c38f837b078a 0x15c457e846f0dd2 0x85c102813b0e0a 0x1bc0b14203842a) (w 0xc8c5fd82e703ce 0xf24638824b164a 0x1c8c38f837b078a 0x344101816395fa)) (q (w 0x4ec38285710096 0x257a068c215040a 0x4ec102821502c6 0x58e00087050ae2) (w 0x80c109c00112bd 0x10aa0b1c13b02c6 0x64e35e85470326 0x64c101caf71451))) (q (q (w 0x27dc072805f145a 0x25fc47c88a711a2 0x1c1409d857115fa 0x34410a821703b6) (w 0x1b5c09781a681a3 0x58c00080d08327 0x58e64f895e81a3 0x2572068c0d10276)) (q (w 0x406841a7993e 0x58e00d816281a3 0x69c09d80d1041e 0x1c14068820f0a22) (w 0x69e64f8ca681a3 0xddc11b83df079d 0x2b9c1e642b399c2 0x324620883687b7))))) (q (q (q (q (w 0xc8c19086a10dd6 0xf7c1e682d11716 0xb416f8377046e 0x8de5548cd919c2) (w 0x16f45058e4d153d 0x69c1fc8ba30af2 0x348a0d3c001046e 0x25747518bdd19d6)) (q (w 0xc9c13f837b04b6 0x1437581570fd2 0x44af82e70012 0xfe6210851a84b7) (w 0x136c752811918d9 0x15e420b895f083f 0x69c000825b12ba 0x32241bd802884b7))) (q (q (w 0xff433084930e4e 0x169c0714029898a 0x28a426d8ea519f2 0xe0c7268dde8847) (w 0x136c75280e30b4e 0x3444af83838dd6 0x40d3825b12ba 0x27dc2a381fa834f)) (q (w 0xba45928d83024a 0xf447c83c518e2 0x15e421d8c9f03b6 0x7844bf86bd144e) (w 0x1c8c331855e83f7 0xe0c46881fb17ba 0x406881e10846 0x7860588579034e)))) (q (q (q (w 0x28a40fdc2a1144d 0x2c4150c00104b7 0xddc0e181ca8707 0xf140e1800c8397) (w 0x55c72683250b4e 0xf464f841f05ce 0xe0c3758ea30396 0x69e0d380d103c2)) (q (w 0x1fa20becaf302f9 0xb7c5ef8a9f02ae 0x69c0be8a0a8397 0x1bac0e541a78002) (w 0x35c1d4819a8397 0xb9c2718157064a 0x6dc39341e18dd6 0x147c29085bd07c6))) (q (q (w 0x27bc27741b78a46 0xe34173c68f0d9a 0x5e43c98ad5011a 0x294c3068a68883f) (w 0x214c20f8a4714e2 0x307a0bcc1790f22 0x28142e5861b07de 0x261220fca4714a6)) (q (w 0x2e444c1897b0556 0x5e420f808d067a 0x3abc2d3851e82f3 0x1bac06881b70a42) (w 0x395c50241b7993e 0x14c0bc82ab8a7e 0x148c207863f04ee 0x195c33180070a3a)))))) (q (q (q (q (q (w 0x1c8469d822d0afa 0x6dc3558b2d0362 0xc9c1e283c714fa 0x24ec6e383250fd2) (w 0x76c57986eb09ca 0x54c0f088eb193e 0x31c20bcc0d1007a 0x147a0d8c3c5164a)) (q (w 0x1ab435981b11a76 0x5e664f86eb02f2 0x6c6172831d07b5 0x6de1e6835715cd) (w 0x146c35a86050ba1 0x2eec03b82aa85cb 0x14c17284cf07ca 0x198c14e827104de))) (q (q (w 0x6dc1ef83c7063e 0x1c8469d87230aaa 0x76c57986eb09ca 0x54c01e8199193e) (w 0x6c40af812501a2 0x8b400f82a48333 0x16f438c851b07c6 0x127c265401f8d56)) (q (w 0x6de28d85c1089e 0x330c29f86cd05d9 0x8b60c6887d157a 0x314a152c2e71c1d) (w 0x22d45348a0507de 0x21e40d782a5148e 0x1e5c56a88490ff6 0x6be0b887930f2a)))) (q (q (q (w 0x185411685a7036d 0x199414e843904de 0xc7c00f87270cc6 0x1c1c57383cd07be) (w 0x1bac06881990d56 0x327c0ed8aa915e6 0x57c092803d11d6 0x78457981b114fa)) (q (w 0x5e40688153007a 0x12ac25482c2803f 0x16f428d83e3000e 0x121400341998afa) (w 0x6c628d85c1093e 0x27320dbc4e50555 0x228445c82a58d9a 0x25ec1528a088557))) (q (q (w 0xa9625982ab00be 0x6bc64d86c5148d 0x19e404481b7054a 0x2b400382c30cc2) (w 0x121c30a81b10b4e 0x8b2044c65715e6 0x1aec04085bf1b86 0x11a44f581e70a36)) (q (w 0x2241f083e308da 0x66447581db15e6 0x2260ac89908103 0x317a056c3ef19bd) (w 0xb4c35881990102 0x31c4174824b0646 0xd641bd83c50792 0x5e4092815f003e))))) (q (q (q (q (w 0x2aa40e5808703c2 0x34401e8153193e 0x7e37581a709ca 0xf6314805f0719) (w 0x7c57983a711bd 0x6c39f8a28803f 0x6c5168af7144e 0x7e00f8081834e)) (q (w 0xfe20a9c01b12bd 0xa9c04541598b4e 0xf920bcc35918e2 0x56468d8e4d0ca6) (w 0x169c37584c10842 0x2bcc00f896c8333 0x1b346ec41af8102 0x25c44ad896317a2))) (q (q (w 0x28435d804b11d2 0x7c0d384431182 0x6c62c08555035e 0x1c9c27786570ed9) (w 0x21cc1ac8ad51092 0x1b341f786ef068e 0x25444b8895b12c6 0x28646080a10d76)) (q (w 0x69c221804b1dbe 0x7c0d88ba3035e 0x110c02580a08397 0x6c45d181af034e) (w 0x36461140a1803e 0x72c1be820f0142 0x57469740a18362 0xf7c08f856d037a)))) (q (q (q (w 0x1394068800d000e 0x6c00f82370102 0x198c330820f034e 0xdf43918707146a) (w 0x6f40138094823f 0x14940ae8d2f037e 0x169c2e284c3093e 0x198c3558707023e)) (q (w 0x28d410787230cc2 0x20437580d106fa 0x226c70b889c804f 0x21ec3cc8e251caa) (w 0x25672c83a70dde 0x47e2e782570c25 0x1494092815d0129 0xfa41118033199a))) (q (q (w 0x21cc3bb894b05e6 0x191472c86ef10f6 0xdb41bd8097023e 0x127c042812b06b2) (w 0x171406e84c30946 0x1aec57986eb0096 0x139404381af0886 0x28411b80271dbe)) (q (w 0x119c0d3801b003e 0x256a019c0810b4e 0x374460838d16be 0x2563668970810b) (w 0xcc0ed8217010a 0x6bc22186bb0096 0x28411b80271dbe 0xce0d3801b003e))))))))) (q (q (q (q (q (q (q (q (w 0x21ec1f487771055 0x72430a86ef068e 0x1aec393835906f6 0x98c0f58084812f) (w 0x230404b8661031a 0x25476f84430d76 0x330c26385c8810b 0x85c0d780d10d9a)) (q (w 0x1c6c6e289cc812b 0xf941f383f506b2 0x3400383df01ba 0x25c33086630016) (w 0x21410b80951182 0x1bac02580d10066 0x3b7c0d784430102 0x7c0508237004e))) (q (q (w 0x8dc4a881a70036 0x69c00d801f0142 0x28411b8950804f 0xce0d3801b003e) (w 0x27343d783630451 0xfac34e84d3100a 0x2b5427584ed07e2 0x1b34377887306ba)) (q (w 0x25c44ad8957092a 0x34435d83c111d2 0x6bc221804b0712 0x3b7c2be85550ba6) (w 0x28411b80270b02 0xcc0d3801b003e 0x6bc00f80dd1182 0xa62be8028804f)))) (q (q (q (w 0x155409284cf1771 0xf04655852302b2 0x8dc76f80290067 0x7c025801b01a2) (w 0x9c35d80810dd6 0x76c0d781a70a7e 0x12c0194029841e 0x23aa019c53f0d76)) (q (w 0x3b0a042c0d919b2 0x103c21389650b96 0x115c3558db6812b 0x1dac3dc80950a42) (w 0x164092812710a6 0x3894438805300aa 0x227c36686ef071a 0x25c44ab896303e2))) (q (q (w 0x214019857d098a 0x76c10b820f0052 0x12c068830b077a 0x9c35d86eb003e) (w 0x6bc0d3853f0102 0x30a469983c08053 0x7c06880290067 0x3552014c081004e)) (q (w 0x6641e0857d0936 0x6bc00f80d10c2a 0x2302013c081004e 0x7e00f80270052) (w 0x96a013c57912b9 0xee46388c6102a2 0x6c00f821515ee 0x340904027804e))))) (q (q (q (q (w 0x34cc0bf884d0053 0x257202ac21502a2 0x30a42c0805502a6 0x9c653857901a2) (w 0x85464f801f042a 0x1bac71a4027803e 0x36e46fd801b19ea 0x1c1f083e307ca)) (q (w 0x30a4013821d001a 0x7c10a80d11b1e 0x31840a885ae804f 0x132c4738c710126) (w 0x3442e1821d0b92 0x7c5548027042a 0x7c10a816280ab 0x327c159814880b3))) (q (q (w 0x282a040c01f042a 0x15e464f823d00b2 0x16600f821500aa 0x20402c81511a89) (w 0x15e42c08c9f1552 0x7c10a802700aa 0x4840418184803f 0x15615c8258804f)) (q (w 0x1b9c28d86af0c25 0x1aec72c8e7c80b3 0x2e42040c4cf12da 0x13b4275869d05ee) (w 0x21ec439877715aa 0x25b41ac86bb0dde 0x1a843658a5f0916 0x191405180810a36)))) (q (q (q (w 0x20e29d895a8103 0x17cc52f86af0a35 0x204041896c810b 0x364016895d0103) (w 0x2046a589508107 0x20c0c2802312ba 0x127c251805500b2 0x9c00385a70b8e)) (q (w 0x10246a2814f028a 0x854025801f15e6 0x15c42c0857d0aaa 0x127c00584328047) (w 0x15c42be83c0804f 0x2066a5806280ab 0x14ec041c9031411 0xdf4040409383a2))) (q (q (w 0x239c1e0408186b2 0x24c43d87770102 0x2bcc4b680dd043a 0x257410a85c30b46) (w 0x2064a8801f12a6 0x139404040238046 0x15626180548103 0x8542e385a70781)) (q (w 0x8a04ac5710afa 0x25404084e500aa 0x367c01140558102 0x8542bc84030b4e) (w 0xf84751402380aa 0x275c6fd800b001a 0x24cc2654081898e 0x8742d1808112ba)))))) (q (q (q (q (q (w 0x1540118e5f0b86 0x169c6cf4023842a 0x15c416883c100ab 0xf3c473812b056a) (w 0x8c74b83770702 0x386404c4023842a 0x44c2238ca3098e 0x2d040c2837b18e2)) (q (w 0xb3c03c83d507a6 0x15c40144095842a 0xd442658e5f0af2 0xb1c5a08095042a) (w 0x73c45a40298046 0x21cc049813e812f 0x345a050c063162a 0x2745fa81390696))) (q (q (w 0xbec39a82250ce2 0x1eac3bb805b110e 0x1ffc3fc87f70ff6 0x1b2436c83ef0882) (w 0x29c44838a69148e 0x285c52e892b140a 0x12c41c582d50142 0x28606289ae80b7)) (q (w 0x1cfc4c840c59356 0x16c068c98d065a 0x18543178097018a 0xef435486fb0c16) (w 0xa9c1a8801f07ae 0xd645a0848f0572 0xb1c1e982c107aa 0x351c207871f042a)))) (q (q (q (w 0x138c0298aa70a42 0x48406181451d0a 0x170c49984850b16 0xa423b857d1cbe) (w 0x2541a88af301b2 0x85401182c71682 0x3cc58a80628053 0xb5418a88090fa6)) (q (w 0x217c36c833118da 0x20fc4f583e5001e 0x356c09281451baa 0x2bcc00f802902fe) (w 0xf541ac8b4106a2 0x8c16383d30716 0x38643f2400f842a 0x85416382b9001e))) (q (q (w 0x31c4473400f8046 0xa202dc0070053 0x1cfc6894029842a 0x3443e800b101a) (w 0x2bcc007805b0052 0x30e2007c2150276 0x24a014c615010a 0x28416a83311a7a)) (q (w 0x494014813f1c46 0x31a014c38b0a3a 0x22c1ad876b09aa 0x195c34288650f4a) (w 0x19ac12182450e42 0x494120805914a6 0x77c5348a5d0a3a 0x195c335868480b3))))) (q (q (q (q (w 0x16e5ff872114a6 0x16402d818f0635 0x29c44838a6905aa 0x285c4d588b51256) (w 0x147409283d70052 0x34404286150716 0xd44579801f077a 0x16042aa8495012a)) (q (w 0x12c410e85790812 0xf3c28e814b0946 0x8c24583d5058a 0x8542e3849f08ce) (w 0x294a014c00f0b4e 0xa471189ab0dba 0x3641a9848b17fe 0x443f2802d15ce))) (q (q (w 0x31c423683d5079e 0x15e42048af3003e 0x53c0118467043a 0x171c24f851d028a) (w 0x4600785a7042a 0xb416382b904dd 0x11b400880730fca 0x127c28e814f028a)) (q (w 0x8c00785a70b8e 0xb1c137400f842a 0x30a415c83c100fa 0x8540078d330276) (w 0x4ec019800e8023 0xdfc51a4023842a 0x2f3c1a882cb0242 0x33cc63883d50046)))) (q (q (q (w 0x341f283e11b72 0x4ec61480070016 0x8e10a800f1a66 0xd441638b410241) (w 0xf3a014c215179e 0x8ec74b83771626 0x9fc14180110052 0xf941f08db90046)) (q (w 0x4ec003800b001a 0x8540078c291a66 0x7ac30e82ec801f 0x1b9c09282631082) (w 0x14740c684c91a26 0x8144cb8c190a36 0x4ec1af89190b52 0x20fc36c800f1086))) (q (q (w 0xd441e04011803e 0x8e00f8161040a 0x146c014c5a902c1 0xd42019c6e715ba) (w 0x148435083c11a76 0x3c09d85a902c2 0x147202cc377003e 0x4442f80590046)) (q (w 0x344a008c00f0276 0x2a2443886ef0c3a 0x14fc19b86bb0022 0x37ec41f86d91086) (w 0xcc420813b1b72 0x1482008c01f001e 0x21f4371851b0052 0xf84406846d0022))))))) (q (q (q (q (q (q (w 0x4ec679800f003e 0xd7c3ea87a08023 0x241c45a898d02f2 0x26ac52e892b0196) (w 0xddc1eb8a1711be 0x1aec35e897c8047 0xce2bc819c8053 0x3b7c02cc53f1c49)) (q (w 0x15e401485810066 0x155400f8023074e 0xce1bb85810af2 0x238c4c883471435) (w 0xd641bb803314e2 0x185431d87210096 0x11741f4840d0bce 0x49436586e308ae))) (q (q (w 0x76c10b8dc910c6 0x169c29181590af2 0x2c24a8cab1a66 0x33cc0088ae31c16) (w 0xca008c13b001e 0x155400f80230d9a 0x388c1a340238b02 0x29c447189911436)) (q (w 0xd641bb80230067 0x18dc31d87210096 0xfa420685e70c2a 0x218c092845708ba) (w 0x169c29181db042e 0x2c24a8cab1a66 0x136c1f28ae31c16 0x7c67980110d56)))) (q (q (q (w 0x2302008c13b001e 0x83c0ed8edf00b2 0x25b401486cd0096 0x2bcc137803312ba) (w 0xdec1bb83c9047e 0xfa40e183fd06b2 0x13458884570c2a 0x3c00f8125008a)) (q (w 0x10a461484c51b82 0xce579896c8047 0x1f4c1ac8b151505 0x263422b835f0386) (w 0x1bc46f89ab1256 0x3c00f80330c7a 0x10a46148205098a 0x1363508cb28067))) (q (q (w 0xcc50b863d12b9 0x10a40268afd1b82 0x13438f40338afa 0x18e29f838c80b7) (w 0xa44ae8edf074e 0x76c00780330d9a 0x13457e8c29041e 0x37043308df50c2a)) (q (w 0x115c037804b00a6 0x13142be805b0912 0x115c03789710852 0x10a4011805b0912) (w 0x4423484c50afa 0x8e29f86ee8023 0xa600680070021 0xce6998b930a45))))) (q (q (q (q (w 0x4402dc00302c1 0x57c0ab83e0810b 0x2561b2820a8127 0x1b7c122841d0039) (w 0x25e2bb84f8803b 0x1732061c2db080e 0x12c078837306d2 0x1a9c359851a818f)) (q (w 0x267400d899a81a3 0x47e750895c8227 0x1d44090c0011431 0x83c1bc83ce824f) (w 0x47e08f8a108273 0x4820a4c7391429 0x48650d8a150e72 0xf7a0a5c2d505b1))) (q (q (w 0xca416f825f030e 0x54e000897e82a3 0x180a0b1cda90815 0x5e636e82450832) (w 0x14020c3cbb31285 0x81460c418d8af6 0x66624185c2831f 0x3020cec56f0b85)) (q (w 0x2ca42ee40c1898e 0xd6427586990aaa 0x2bcc43e41a787ba 0x11a4238846d0e7e) (w 0x6c616a8da4835f 0x20320d7c1af1019 0x33d4000880b0e72 0x11c4234846d035e)))) (q (q (q (w 0x6f62bd84f8835f 0x1b6c543885303b1 0x7262d38da6837f 0x2f2a0e5c5a31b4d) (w 0x73e34a86930d12 0x20da0ecc10d09f9 0xac20f0c0fb0216 0x6ba0f3c5ff10ae)) (q (w 0x340f8cd13000e 0x2a0a105c4c51c16 0x61e29684d1030e 0x8a64d782d51a09) (w 0x13a2116c3650735 0x1b1456a8849149e 0x35440b18c4a846f 0x8cc11886f90c7a))) (q (q (w 0x264450d8aeb12e2 0x18f46a88d0282c7 0x1a04509423b8df2 0x25e43fe82ef037e) (w 0x19642ef8847109e 0x29b42468a730d7e 0x26bc20a8537026a 0x2bdc37a8a09145a)) (q (w 0xd46de8ab515e6 0x8ec08182ff101a 0x29947508a570b96 0x292c118822313e2) (w 0x1d4453941bf8466 0x15c36d83668477 0x6fc50d423d80ba 0x29c40b188e31322)))))) (q (q (q (q (q (w 0x6fe2f584fc82c7 0x5da0b1c16312e1 0x95e09a8b530f8e 0xf5463e8299047d) (w 0x85431c82690dea 0x5fa12cc9c90df2 0x96e0a0818305ba 0x2c45398a6704b1)) (q (w 0xd94485425985d6 0x98e06c810905f6 0x1bd4539800105f9 0x96451e8a6d0ea2) (w 0xada12cca7112e2 0x6fc52580d90d8e 0xb5435282230c72 0x14dc37289af026a))) (q (q (w 0x20ca141c2fd1412 0x2c5454382f90d16 0x14dc0b987930f22 0x2bcc5168135054b) (w 0x88c378863d1412 0x238c61e832f05aa 0x5dc29982568557 0x22e20bbc135065e)) (q (w 0x7cc4e4890b06d6 0x2f9a0f7c1f503de 0x8742d28cc30902 0x28f40ed85c30b92) (w 0xb3c2bf41f383de 0x7b40f589c91172 0x28f40f9857b1216 0xa641d541ed83de)))) (q (q (q (w 0x8045f682cf07a6 0x7ce3a88a3c83df 0x22e402f81771571 0x4539836503de) (w 0x282451684150a6e 0x3a8455a8af314ae 0x2e5a0bbc1ed0446 0x7b65798a2d0002)) (q (w 0x5de47181771392 0x6865c38ec50341 0x5dc48581ed1392 0x5540ad880c82ef) (w 0x25c40bb8a7082ab 0x56e50d816304b2 0x2bcc0bbc0011459 0xfa468241ed94e2))) (q (q (w 0x6fc27c85cb01b2 0x88c30a86391496 0x1b944d782d50d4a 0x6fc0dc83d483df) (w 0x9a414181ef03b6 0x1a9437285270df2 0x3a8455a8a570dea 0x2b2c54e41b991c6)) (q (w 0x28b44d7839516a6 0xce41b08af315ee 0x29cc36181b91392 0x25c4538822303da) (w 0x6e6497825911c6 0xaac72182a513cd 0x26bc293812f05aa 0x88c5798af7145a))))) (q (q (q (q (w 0x24bc47181dd01ca 0x7b65798a2c837f 0x56c0dc81bf1215 0x29c40b1897104b2) (w 0x4b474a415b9436 0x58e072833d055e 0x324375804502c1 0x148c0ac845702aa)) (q (w 0x15bc6798cc31c2a 0x25c20dcc4db15c2 0x185415685cf1cd6 0x1b2c60e8e58837f) (w 0x101c04b8cc283df 0x25e26d85a70b46 0x6fc4b882351019 0x7d61198970837f))) (q (q (w 0x375429142359322 0x2b840dc856f1986 0xcf411a41b989b6 0xb40dc847e84af) (w 0x56c4a383ff158e 0xb5472d41b99436 0x34741b289af055a 0x4640488a731c9a)) (q (w 0x25c2bd85791216 0x2824471854701b2 0x75451e42599322 0x1bb412cc25904d3) (w 0x17b45ee8c8a8507 0xa0c25b8a3d09f2 0x3992141c02d09b6 0x244004851d093e)))) (q (q (q (w 0x170c2e081b50232 0x9643768269012e 0x7d401686ed0506 0x6d60dc815b1436) (w 0xf142a787230e99 0xc840c185ad0d5a 0x3a44e48aaf1836 0x10bc0248a3d0a82)) (q (w 0x379c49b8db3012e 0x12626d81ef0dd6 0x171c2b78577004d 0x8541d940e98b86) (w 0x25c28e8d1d01d2 0x21cc0e88541147a 0x1244d782af162a 0x4240df880d1216))) (q (q (w 0x6d407e8dd515d6 0x88c50d80d9005a 0xb60dc8a0902b6 0x56c636874f14e5) (w 0x12650d84db005a 0x9c0248dad1391 0x25c2b7851d1a3a 0x37540dc8da909f6)) (q (w 0xb426d84fd0062 0x12dc0ad40499436 0x1260248a3d01d3 0x14842a784a7080d) (w 0x6d637384db1a3a 0x15ec48581630469 0x11fc27d85470446 0x5544978093135e)))))))) (q (q (q (q (q (w 0x12447184fd0062 0x136c0dc8a09005a 0x8d20dfca1b02b6 0x1bbc43d8777012a) (w 0x29cc37586b7135e 0x15ec6368bcd1216 0x39640748a3d012e 0xc412a81bf036a)) (q (w 0x286c26d84fd09f6 0x6e45048547005a 0x56c02488e304ae 0x1b9c2168bfc805b) (w 0x2562918be88093 0x25e26d856f09f5 0x25c6d480951a05 0x1bba04ac03109b6))) (q (q (w 0x36544718545066e 0x108429086eb135e 0x79472c8a4b0d72 0x35c406409795ba) (w 0x147428f84290d4e 0x2fa427d854f0aa2 0x178c4248873012e 0xfec52b81e50b96)) (q (w 0x1ae426d822315ba 0x28f401883e91496 0xc426d8d03012a 0x25e0188d02812b) (w 0x15bc2b9874d1479 0x28f46368c8a81d3 0x212443986ef0a8a 0x295c0f285cb0bc6)))) (q (q (q (w 0x6d652586b90446 0x12b422e82610239 0x6d466886350942 0x13ec0748cf317d2) (w 0x238c19b809707f6 0x24c6ea89af1c46 0xc41f484db012a 0x39642e58876812b)) (q (w 0x26ba04bc6b914ae 0x238c48581631b8e 0x3f408080cd1322 0x1484218880d1a2a) (w 0xc426d82230dce 0x25a066c92f012a 0x88c066809783ca 0x33ca074c3e91496))) (q (q (w 0x282451e83fb0b46 0x341208ec5470a8a 0x90408e82bf1662 0x148428f840f0c02) (w 0x36401884db0dd6 0x396450d8971012a 0x172c2f1884710a6 0x1ae41f4822314ae)) (q (w 0x6d60ad802d1496 0x10a429181ad17d1 0x20345048a3d07f6 0xafc08185470a8a) (w 0x25c404a80311322 0x6e650d815b005a 0x295c0da85cb0451 0x3641f48a4b0446))))) (q (q (q (w 0x56c0168971012a 0x238a0dac1b91436 0x10c408e880d01fa 0x136c3738d1d0a42) (w 0x4740f281b4823b 0x25401880e9036b 0x286c0ad802d12e2 0x94431f8dbe81d3)) (q (w 0xa4407e880d19f6 0xcf411f89af11c6 0x6e408e82eb0662 0x25401884db0dda) (w 0x286c0ad802d12e2 0xb4c1318a72823b 0xa7414c893b0e4e 0xcc411f880d135e))) (w 0x238c15f89db01fa 0xc452586b90446 0xb44b8809509ee 0xdcca1b02b6)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,1139534415212847257),(8,76472860093842898354847876),(9,54710128814497624928985140),(12,98964570349620),(13,16979255381),(14,257522661258232974810745610247),(15,139103321989303),(17,930967483902603385389214793753),(19,8486484173537817460935),(20,626465669999504545310672756929),(21,1031440876390252628),(22,1031442523241824340),(23,70126147164364328548991125),(25,5679631827027546801433676232204308),(28,66527433515093),(29,1116962534630023253),(30,164716274055711358896932414646899735429137),(31,108203214755541699262603271),(32,9335079445721427615944),(33,129659876868988179732037639),(35,91819959591047),(36,1040455223410835663),(37,1376313),(38,138003139313814),(42,1013428127551193233),(44,20106967047813607796497023401151610900),(45,6715326495144419672197),(48,51081027056884454653599809),(49,20106967047813607796497023401151594504),(50,309521886043736398337828888605),(51,9335174023513430991036),(61,5132024103423785234220576025157785),(64,626465669999504546960073957460),(65,13422764104),(66,42041399441233758642840394191246385298),(67,954862087519273109),(68,12080586804),(69,3166850113202627106908418604445470220431294481),(70,126459139006569),(71,108505778175259344835493919),(72,6641530511650326749316),(73,968382234062151812),(74,4624921768232042243021281701118073),(75,4665518747583426215751823951069220),(78,389300641935207681905832873525591345864708),(80,12214804534),(81,126457260343401),(82,4442283510989952532075843041722500),(85,63477573697286619151314080887885774870),(86,881448370804924730888380129353),(87,2031784),(88,139104932864213),(89,70126147101307335890870441),(90,8596943937406124630164),(92,76472970819349935096955080),(94,515044718533180521813973803150),(96,68009641311114617072746632),(97,567044548113797287115417518152),(98,16644489270),(99,1013416031178448953),(101,9150287705672744869909),(102,2576046443676241896490704630678720966099411032),(103,9335178526563302604960),(104,122060220711091),(106,100067639189659),(109,6235476935654773530676),(110,109962438058089),(111,31133566511758590756855830),(112,314463369556634417250026561567),(113,626466879183592091619088040088),(115,15033958526),(116,532373762577466734230582755384),(117,1035937878343753792),(119,1031441424804364421),(120,1013416031648293023),(122,1139534413736255647),(123,13422796872),(124,886400735609443500039659511887),(137,1139528367697477686),(142,532373762577430692236941230137),(143,136903425572948),(144,14227791956),(145,8265100717857529208985),(147,954825249919787092),(149,1139531664957341856),(155,103366958002694579468787734),(156,1013416031782551709),(157,139103322202327),(158,16644833400),(159,14228070484),(160,716156463525953662),(164,116556756394068),(165,2352974934330993490893130210418708),(168,74356870875546734896160918),(169,139102583685172),(170,968361341193584766),(172,9076811512392852299977),(173,90718165991508),(177,299608087904474107049022824473),(178,963870386419859607),(179,1013416030843011231),(182,544992185599828041),(187,16980295806),(188,108202919607636518232317959),(190,14430142548),(195,26297272838395678129823769),(196,1135024764445753439),(198,1013427027301343380),(199,1013428127618572447),(200,8191075032088662097983),(201,2576083923407838465634579584851988),(202,139103523537115),(204,1013431975976476832),(206,1013431976647631008),(207,8302034753246746378385),(208,106114214781085),(209,9335165016312028504233),(210,70126220964851972092272793),(211,3969995471396651779237712911663761358972231700),(212,869298093719552159),(213,959350843269759088),(214,1013430327111630998),(215,80273342496881),(216,93696104730988573517619222),(217,139102583947348),(218,20828795952027520829395010031755287143926605709368),(219,1117002664724045849),(220,762636051231358863910950608920),(221,1393954483208468545276599381456186535232176150),(222,1013427028241186973),(224,702645113209921557),(225,139101979844796),(227,8449568166842304110745),(228,9076811512392852299911),(229,9076811514592211124359),(230,160631556181250640491030077631142855893014),(231,304565894498710824090293936201),(232,13872496536165005320245),(233,8449626716386238996644),(234,2031713),(235,2150150844642001512495151921020932),(236,959382182505422981),(240,7896021699202881994838),(242,1035953267077488745),(243,19608344260406572436133050232445648910),(244,9334921799391356649631),(246,16711139414),(248,981897982155833478),(249,123153759051889),(251,1139536614907035805),(253,14362288214),(255,139103456428220),(257,117660026077270),(261,1013429776953229513),(262,117655328178241),(265,16980295848),(269,126457259958377),(270,123709823770784),(271,1013430876330533017),(272,5829873772402676318229),(278,309511609325692409056575504413),(283,8458022326779689468425633375223844),(285,138546921742433),(286,68623504908040331697814292930874253321),(291,702645112270397461),(292,1324114368627269638),(301,64381535614639279203975294),(302,69519950026403262925840521),(303,9076667382909313130665),(306,900803496478711895),(308,16644833406),(309,13134590742770001485897),(313,900805695502098460),(316,262470492295739760873408970758),(317,9335174021312259989657),(318,307041168638452088749129244700),(322,8449514115399096279176),(323,12483674284),(326,8043730788922128744582),(327,32039670540121858879045636),(333,71335072983970160288530573),(336,16980574422),(337,15906668685),(343,11363739315200122454036),(349,13208364209366677250121),(350,574473397349116151990498689177),(351,671105619348324376),(358,106115355779217),(363,126035128804232467466305562),(374,20106967047813607907163977044795269142),(375,812120101569158100485778120709),(376,841827035254919523731119710245),(378,32704912723338460771323661121564106354854406963204),(382,136905774579798),(387,1906764406486890619787100750528532),(391,8376892688969619483514553105850423),(392,68623788879107757350288349883804409911),(393,16644833376),(396,93696436745360301518741529),(400,104465886920854),(405,108203030288100962167349295),(410,8560104498502420471974),(420,153824911597242194916258282357250884509704),(424,9335065917328211648672),(426,1040435979809628329),(431,11437553313092724842521),(439,139100905971886),(440,1032472521277227706945060118553),(444,106115557081245),(449,139103322161365),(450,1842008532686258180),(451,139102583201877),(454,20106967047813607907177487843408904200),(455,1040457421158686757),(456,15436062822),(460,84931392511760914035556374),(463,819741999438700567),(465,2231322579063310946033274303594518),(466,2535581006341135292618278774939677),(467,10201538584),(469,106115691282591),(473,1572985),(474,1116998269227958385),(475,1117018059967373385),(477,105015575683230),(479,8560320698774204096645),(481,8301976199304294498320),(485,9298271529816292950212),(491,1491011),(492,56494340006368608151984496294695583748),(494,102762421305909871135760404),(495,106115691372716),(496,108311694327940),(497,109411205955716),(502,245448422574926069058715598029328151317532899547348996),(513,9335065932723455115348),(518,1026937276964839556),(520,164716274055689075975598083999846201761812),(521,108203214796074095909396553),(523,1139534415548391581),(525,10604191774),(537,1035941177416278150),(538,1035945575865442438),(542,105015844151468),(545,900803496478711893),(553,905323041642455173),(556,623991905946996016830192525476),(560,1117002664724062233),(562,15053020595190753755202),(566,113809252466820),(570,1026935627428962436),(575,15033417849),(582,1139546510713127093),(587,8744770122915042140320),(588,120960977641668),(589,9335097462319430082761),(601,9150485859658302169097),(602,139103322202300),(603,991329),(607,2454389457624683023001919437324308),(627,15620214017937585642841472216059789332),(629,12544200349672429617172),(643,314463369556499307610327195673),(645,12617996333166656798742),(654,122060220711062),(657,1013428127551529110),(661,17281748995341499459411999600389832712),(677,28409253977494771330067935834976720441966164361236),(678,1139531664957284500),(744,15436906723),(747,6896306497859711949325325142630420),(752,16711983273),(771,160632553102207862073846506903507935895572),(776,959376683940782227),(807,170160459558577920281647469926857583411268),(808,149741523498464220750431028799845119221782),(815,107599010100150317097787465),(819,130307430383788),(820,138554371571884),(835,126452361044070),(847,128150638416193211930918962),(938,109959552311368),(939,16912425057),(945,138546988941409),(947,1787965337157812228),(950,107598678076773038304157764),(951,3514711),(952,12886278269),(954,36572293687334791498874900),(955,3547445),(962,1013402835562471559),(964,9297920205609078169724),(966,968373436425642131),(971,3514649),(972,3547417),(974,1031427681043259561),(979,1107986125795221654),(987,3252519),(989,1783483730447679532),(995,2531609),(996,3449141),(999,3481957),(1000,84931318742799567664070676),(1005,3547447),(1006,126035018231867610875183154),(1010,761196308224704645),(1017,869298094457823392),(1018,136900539973734),(1022,3514697),(1026,14610298737421724516418),(1028,954843394345042004),(1029,1134987379439861884),(1030,80273342496894),(1032,2941269),(1033,3449173),(1035,3514709),(1043,2474681780119004701627357191184404),(1044,80273342496880),(1046,1024121),(1047,1139532208941039644),(1049,103366958002694580072947734),(1051,963850593599782998),(1058,1008886589873487968),(1060,3416421),(1061,3449189),(1062,87971199107205),(1065,3383655),(1068,3481959),(1075,124826092412252981700476978),(1077,1040455223410417811),(1086,1117012568181407864),(1088,9150409303414520447096),(1090,2040039),(1105,105561505800256),(1139,1139534414541717664),(1144,693273021061321325871452291079),(1158,7859218305040390627481),(1160,108203546837467422882717769),(1176,2576138397908276708162469263695894),(1177,139102516814029),(1178,74659729681894429093699748),(1180,1139548159980830924),(1181,968374537145360519),(1184,959377233696587923),(1189,1032468592268291441402105470996),(1191,8560158541147924627616),(1196,1139536065151541396),(1212,1022571721747150195846537592854),(1254,2454463747326441678224943078383636),(1255,64987400661665223802036359),(1256,99516809379987),(1265,16644571256),(1267,136900540088392),(1269,1116972980930379896),(1271,1026930674659663941),(1306,1139540463197888669),(1327,1112516666678870180),(1331,1024065),(1345,11363577188362450542617),(1347,3383639),(1348,3383607),(1349,2547993),(1350,19607897943394122334570776875350802452),(1352,30225580658762184805892100),(1353,16711131190),(1360,103366367693365725098336287),(1362,1031430430090764457),(1363,139104798736604),(1365,9297884160865784561694),(1366,9335169517714511872120),(1367,869282149525799048),(1370,16711753897),(1372,16711139382),(1373,9150310206077084893214),(1379,1031445275377049801),(1381,2548021),(1386,3416405),(1388,8707894651363880632489),(1389,16712007863),(1392,1013427028241260745),(1393,1013428127148531847),(1395,106115355779241),(1396,693273020434010430175254290440),(1397,689132665060360244),(1399,689132664120836148),(1400,262470492037476332793191841836),(1401,2040023),(1403,2039991),(1405,136905708085417),(1406,1139548159443738805),(1408,3088693),(1409,1108007568822427798),(1410,100063947661366),(1411,11363577185613537116185),(1417,105015844151461),(1418,3416373),(1422,2924885),(1423,9187509989583680348329),(1427,7895931627206777421888),(1431,1139534415481462938),(1434,16643981377),(1435,1108003719121903763),(1436,13208332683068834390054),(1438,9150148067694473830485),(1441,905311496300576913),(1447,1031427681043259565),(1451,100617461989524),(1453,314471832406338143370275766292),(1458,9335097462319832735908),(1459,138546988941377),(1463,136905708314793),(1464,9335160511064878760114),(1474,8389525601),(1475,106114684543133),(1482,824258248953725061),(1485,103367843513964111937658905),(1486,106115557138606),(1490,963870386419851397),(1491,93090424309049696622772249),(1492,314463369482712331315556114457),(1494,99437395434389155948429320),(1505,1031445275242299525),(1508,963854442091814998),(1510,1108007568553975958),(1511,905316444572688532),(1512,102762421323924269040902169),(1514,125352782274665),(1518,1139540463198052540),(1520,869294244556046352),(1522,841837009925958029095454613524),(1524,981897982156251301),(1526,106115489849489),(1532,3137895),(1536,71637267518359673010102420),(1537,118210789040275),(1538,9150553435095270719608),(1541,105561640116288),(1544,136905708314825),(1545,314470321470415540720478142508),(1547,17281748995341499459303909360840900616),(1548,1013428127618302111),(1551,19275996696640531701773550594036367368),(1552,141574247927619700844751997859378682314760),(1555,815249399827603589),(1556,1139534414541824160),(1557,869295345208918173),(1562,160632552899383761503378287184471839129619),(1564,125357748330601),(1571,963880278937100359),(1572,1139516820744831124),(1574,124807187701924),(1576,16644022392),(1580,126456051982423),(1581,819742001116930071),(1589,107598678099293235598630948),(1590,1139534415078768788),(1592,139101174472878),(1595,9076870068535266418886),(1596,9150620958301275168879),(1597,959382179284066437),(1598,1112506216687542405),(1602,16912425025),(1603,9297978755151536250903),(1605,2064505),(1608,9298185943824139460677),(1610,1121500773102297238),(1611,16712007895),(1612,959382732328190084),(1618,103366241173637),(1621,1013430876867518665),(1622,1866199586675050582155596822380552),(1624,14647012062339038109700),(1629,157906306158329487247986210662206088093716),(1630,7674777890300112208007),(1632,59487983381331663684235822655876169829),(1633,119860593524862),(1636,767558489956262898957153460249),(1637,107599010140684363347304516),(1646,20106967047813607907177487843408920584),(1649,881448370657337264750505599044),(1652,12618036865012607426579),(1654,13134604256868827963460),(1655,767558489734897463723427094553),(1657,8043748802220925706372),(1658,981902380337037398),(1661,968389382095954055),(1665,8412674679794329354372),(1666,2109620692288900960889202582781972),(1667,2353014557480190524965911041089556),(1668,2941239),(1669,103065427659189656555765810),(1671,93996048654502607250948104),(1673,119860593524848),(1676,16912228417),(1679,7895918079571503816727),(1683,767558491468895913001336619015),(1689,1013428127551529120),(1693,9335178524913900683425),(1695,120960574963845),(1706,125355600846953),(1707,7785431306752970793092),(1708,1835176),(1709,87971199090823),(1711,126455112474729),(1713,138553498861689),(1720,990909029500035205),(1721,1031441426146336915),(1725,905311496300576903),(1728,255046176716743414041964478484),(1729,1031445275242807497),(1730,812122821762932697843544301585),(1733,1013416029299327124),(1734,762606126184779812882075762717),(1737,869282149525799060),(1740,1031441426750709908),(1742,67),(1752,130307430326444),(1760,1139528917520589001),(1764,138003609215111),(1768,1031445275242733716),(1770,968358042658701438),(1776,1013430876196348064),(1782,1031424932129874068),(1783,9298122900031526633561),(1784,1135023667215736916),(1785,138555109671032),(1786,71637415128354257066598598),(1787,954862087519248519),(1797,1013429776953188487),(1805,1112506219103461523),(1806,1013416029299310728),(1807,138555109081201),(1809,12214804599),(1810,20106967047813607907177487843408920596),(1813,138555109081185),(1814,136347831435361),(1815,136353804632183),(1816,123153691910240),(1817,9076667379610442653865),(1819,123153826127968),(1823,15033376864),(1829,869295345141883030),(1832,314463369482712331315488989209),(1833,4300366067002634613973448747712537),(1835,1117009261793714201),(1838,954848886466486293),(1839,1013430876397641881),(1848,138551350993009),(1850,990909029500002437),(1853,11437373172956055117849),(1858,87971199082632),(1862,136904567349449),(1864,8301994210403799998597),(1868,93697912804642322722840601),(1870,896324638145159302),(1871,119687567270473414545522717),(1872,16711999657),(1873,1139534415213011140),(1874,1139534415213011077),(1878,135802303979684),(1884,8523332621290513662121),(1886,16912466041),(1900,107598678058758090038738980),(1903,810733705034899477),(1905,138551351017593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722853 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27244c886eb02a1 0xcdc19f833d135e 0x21443bb81b902a3 0x295c0f285cb0bc6) (w 0x88c074811d019a 0x25c41f48a4b0d72 0x33650d815b005a 0x96c19d81fd1391)) (q (w 0x286c0a888e3057e 0x25e04b8a4a81d3 0xfa404b886b08fd 0x33407481b4823b) (w 0xc450d802d012a 0x20320a8c15b12e2 0x1b9c2908431023a 0x3340748151012e))) (q (q (w 0xc41f484db0446 0x56c0168971012a 0x172c68240979436 0x1edc67782490c32) (w 0x1f1414487bb1512 0xb5411f8397073a 0x88c1758775055e 0x5645f440cd866e)) (q (w 0x322c39286a10e0a 0x282451e83fb0cce 0x136c71285470a8a 0x13dc06c8a4b0d72) (w 0x242c0ee8bd5012a 0x2644115811505fe 0x203419b8035019a 0x26bc71188e3125e)))) (q (q (q (w 0x24c6ea81550192 0x25406c8097024a 0x286c53283e90062 0x25c40168a4b02b6) (w 0x322c7518268805b 0x286c0ad802d0dda 0x28b40008ebc805b 0x24e0008c8a8063)) (q (w 0xb60ad802d0061 0x762018c5a31605 0x4240c640958802 0x137c08184fa812f) (w 0x28f40588a72819b 0x2c45b340e99436 0x47631c896e822b 0x271c08ac11501d1))) (q (q (w 0x16c427280b1042a 0x3f43c4896e82a3 0x2c40a8818302fe 0x1dbc44780aa82a3) (w 0x2444335885b10b2 0x281c5248a6b082a 0xe844b78ab50bc2 0x4940a3892d0312)) (q (w 0x28ac370815114aa 0x3a436c8af30dea 0x3f440584e50b62 0x452055c0b1021a) (w 0x3262074c5b109ca 0x356c0c284fb004a 0x96104857b012e 0x3874228811d1a05))))) (q (q (q (q (w 0x31f435280ab09fa 0x1be410a86f5135a 0x2c407489c715ee 0x2ae76f8cac812f) (w 0x3a6233846f0b11 0x4566798421000d 0x1604055411d8a42 0x2bcc0a940ab8aaa)) (q (w 0x2f3200cc019131e 0x12a0a3c6eb02ba 0x644c84151956a 0x34e06986b48033) (w 0x15e02e80570ecd 0x349a02ec6e718ed 0x2a405e403f807e 0x355a054c2c90402))) (q (q (w 0xa7c04c407580ea 0x54e0868c7a817b 0x55627c8e9d0aa5 0xfbc32c876d07b9) (w 0x20220adc84915aa 0x1160648021008a 0x5761a682930879 0x124a0c6ce57119d)) (q (w 0x39447c41b58536 0x1cdc50d41b991a2 0x7660d78828837f 0x15a0f2c4e116e1) (w 0x151c4fb41ef89b2 0x7d62308a2904ca 0x8061ef8b9d169d 0x37cc7388c851385)))) (q (q (q (w 0x3fc08881d88413 0x233c00d88d081ff 0x37606e896c8223 0x8a650b801b1451) (w 0x8ae07e810d08d9 0x7a202ac21700a9 0x2ba20f4c20506ee 0xb8c0d7423581ca)) (q (w 0x8e618482390606 0x51a11fc5790805 0x5ac0fa41478b52 0x4e175801283eb) (w 0x72a0d2c63b0349 0xeb410041cb89c2 0x9262c084168403 0x2b207cc6db01f1))) (q (q (w 0x130c04040ad8d8a 0x8e35d80228103 0x1ea128c6731261 0xcbc0a5407b834a) (w 0x6961f782368297 0xc4211bc6bd05d9 0x1aec03142558dba 0x16635d805880c7)) (q (w 0xf201fc6dd007d 0x77c045403d8a8e 0x2ae0b580aa8117 0xbd212bc52d0a95) (w 0x186449142598db6 0x2b9c19a425b924a 0x94c1aa83a907be 0x98600d8c8a84a7)))))) (q (q (q (q (q (w 0x98e47080ed131d 0x99648d86291251 0x9a650f801b141d 0xb5419786c305ed) (w 0xd141a183148507 0x16a40cc8c188513 0x146c26284328333 0x1a8423385c11b92)) (q (w 0x98451542918d56 0x16940ce42999432 0x271c10b87f2833b 0xce44d68359116e) (w 0x341458382fb1b0a 0x213c34e87770ffa 0x172c76c8d8110a2 0x361214dc53d01da))) (q (q (w 0x14a41ee429f975a 0x2ad450342a589a2 0x207442a82588557 0x181c14d8371044e) (w 0x238413181350266 0x1b6c2e5841513da 0x298400980db0d8a 0x2044152401392de)) (q (w 0x362c53980d91222 0x271c07883590026 0x25bc5308c9100c2 0x26b2009ca49140e) (w 0x25c470813515ee 0x2382009c0131432 0x1866f78537012e 0x281c52a8a6b0026)))) (q (q (q (w 0x185431e86330c72 0x4e515896f0df2 0x28ac0098af7190d 0x216415d8a488027) (w 0x134441988210bc2 0x295433582ab01e3 0x25bc7508a6b14e6 0x4ce50c80131456)) (q (w 0xc6c04d8aab0321 0x7412280430666 0x1194402838500ae 0x20cc674869d04d6) (w 0x167c2cb87db0ede 0x217442d858b0312 0xaec17782510746 0x18e44d68a490b96))) (q (q (w 0x27b453086f915ee 0x25e442387f70db6 0x19ac515861f082a 0x767508a5514e6) (w 0xe4c19981cd0ca1 0x7415540438db6 0x4cc04b88e114d6 0x4e009896f0b62)) (q (w 0x4c55a8061140d 0x3c2009ca2b12de 0x29cc50c8def0cd6 0x494515809714d6) (w 0x295455a8a070026 0xfb200ec96f1d42 0x9ac258880500ae 0x2aac4198ce90b8e))))) (q (q (q (q (w 0x162c2cb80430ede 0x9441d1885b05de 0x172c15d87f7108e 0x19ac52481c512f2) (w 0x185431c89ad02ca 0x1be457b8a6b14e6 0x105400e88e10a6e 0x2ad47508a0714aa)) (q (w 0x25bc2d889ed14c2 0x4e00981251456 0x4a00ec0ed07b9 0x15ec6b8401395e6) (w 0x13742b78d828087 0x2a94573827080c3 0x1e3414c409b8466 0x1f40bd87890c22))) (q (q (w 0x4ce10a8ee281e3 0x29ba0b2c10b030a 0x28ea0c4c01304c2 0x1d1453941918e82) (w 0x62653581891476 0x271a0e2c76314e5 0x309a0e6c1231a32 0x202a0a9c1530d66)) (q (w 0x29ba0a2c14f028a 0x612099c0130266 0x25bc099817f01e2 0x43c51d801314de) (w 0x16c40e6896e81e3 0x1d5c53740f181e2 0x6044e887888267 0x5ec0b28190839b)))) (q (q (q (w 0x62451581cd028a 0x59653980f11432 0x5940c2878d0f11 0x3c450c81891456) (w 0x28ec6c58ee282cb 0x59411881450eae 0x3c450c81891456 0x5945798a6e82cb)) (q (w 0x3c450c81891456 0x6245798a2a82cb 0x4cc0c8c0f11432 0x6446428a6e8267) (w 0x4cc51d8215138e 0x134c26a82788267 0x1e2409981828323 0x59408580fb028a))) (q (q (w 0x3c450c81891456 0x13ac0c884ec81e3 0x5160a78d7a8267 0xa3a078c0f112dd) (w 0xfbc27583dd08fa 0x6461088b4282cb 0x23c20e6c6bf0c9d 0x78c66e41318262)) (q (w 0x2244c6421180be 0x2265ce80198032 0x9162b8857d19e9 0x2a12cc3770031) (w 0x13e20e4c1cb0392 0x95a0e5c5771bc2 0xcbc3648e7b026a 0x98e1d8837884af))))))) (q (q (q (q (q (q (w 0x6220a9c17b02a5 0x25aa0bdc01b0e76 0x28da13cca03156a 0x62450c42998e76) (w 0x2e14535429b9456 0xaae39d8a1c854b 0x344a156cba91251 0x4ec2bc8dc11956)) (q (w 0x28dc50a8c8b0563 0x14e42a2853f144e 0x30a40198d128567 0x344a019c13b040a) (w 0xad609d8d3311ce 0xad40ed82050559 0x24a2156c2b1142a 0x2a243cb835f0066))) (q (q (w 0x3b454187c50f9a 0xac41568a1506b2 0x1d0451b8001144e 0xcc453682b31916) (w 0xce13c8a0314d2 0xab6107857b0b85 0x322c00082b1144d 0xa24154827c8563)) (q (w 0x75213ec317062a 0x3c645428984f2 0x24c51342a9946e 0xcc46e82890552) (w 0x762019c27914d2 0x516229878d028a 0x24344a08d5b03b1 0x289c1308a1515de)))) (q (q (q (w 0x6410a8453028a 0x9e40498a68828b 0x322c1bb82b48553 0xcc00c82a9144e) (w 0xaa613c8a691406 0x357c04d8e9914d9 0x26e30a8337011a 0x9042aa81ff0c1d)) (q (w 0x2a241d083191976 0x29b409681730f22 0xddc04d86e7084e 0x1e44544882d14d6) (w 0x289c02c81730c2a 0x1aec29f8261048e 0x24a409682b1142a 0xaa40ed820f040a))) (q (q (w 0x237419b80190da6 0x29a45018033028a 0x75451b403384f2 0x28da019c2790066) (w 0x1f414240598512 0x3554129808c80fb 0x55c0ec408d8c2a 0x7c645409b82be)) (q (w 0x57e4d48a69028b 0x1620ffcc8b14d1 0xce13c803302be 0x16651682611435) (w 0xc408a415f8e6e 0x45637581571806 0x55e2b0856511ed 0x28ea129c00103f5))))) (q (q (q (q (w 0x6c47c42858026 0x2bcc4af428991ee 0x8ea154c0130002 0x484505423b8e8a) (w 0x15a40e780648243 0x1722032c6250cb2 0x62020c5790082 0x4d468f41cf8606)) (q (w 0x1304705828c8563 0x1d4c14242b3898a 0xade39e8c0a856b 0x2fc05d82950131) (w 0x3400581f08133 0x17743e7869e8177 0x7c6005828c817f 0xa362b985830175))) (q (q (w 0x172214ac32f1519 0x85c02a8081047e 0x66610281988103 0xa0a15cc739144d) (w 0xafe19781730f8e 0x2ad407b42c183ba 0x1ce448540f78026 0xb4639c80128593)) (q (w 0xb4e49185a9143d 0x2bcc4fa801b13ed 0x3de55a80f70162 0x4a16cc56f0931) (w 0x1a9437b42b7856e 0xb6e1ff863709fa 0xb7600d8be50311 0x62172c7390509)))) (q (q (q (w 0x136c0ac42e786ea 0x1ce415442e98dc6 0x332a154c96b12e2 0x89c68242ed8c2e) (w 0x15cc0ca42ef87ee 0xaa61548d5885e7 0x104217acca50031 0x4b410842f98da6)) (q (w 0x10844e742118da6 0x1a642eb8ba685ff 0x2b5443d87770d36 0xaf2181c0ed10e6) (w 0x1dc44b742bd87fe 0x2ba188c95f0002 0x41c00c40af8552 0xaa664a8018820f))) (q (q (w 0x62171c2e30031 0xc1400c43018602 0xc561b98018860b 0x62087c10f0031) (w 0xbac08c43098612 0x3ee07d80188233 0x62081c1030031 0x45c00c410b8216)) (q (w 0x8c61188018822f 0x6216fc2df0031 0x8cc00c42e185c2 0x35617580d48467) (w 0x6218cc36f0031 0x313400c431b8f4e 0xc965ca8018863b 0x62193c48d0031)))))) (q (q (q (q (q (w 0x2bf400c432997c2 0xcce6f68018865b 0x6219acb570031 0x1e3400c41238246) (w 0xcee30880188673 0x21a19ec2eb1bed 0xbac729408785d6 0xd0e7568018867f)) (q (w 0x3b7a12fc25f0031 0x1e7400c434585d6 0xd2e1a88018868f 0x621a6cc490031) (w 0x24d400c43518a9a 0xd5658f801886a7 0x6213dc27b0031 0xefc00c40b38166))) (q (q (w 0x68e0d1801886af 0x62071c2eb01c5 0xbac04840c7818e 0x33606680188123) (w 0x62055c2eb0155 0x7a400c42018402 0x6d617581b483d3 0x6207fc0ff0031)) (q (w 0x3bc00c42398472 0x3c6078801881df 0x620f0c1e10031 0x54c00c408d811a) (w 0x6603e801882a7 0x2e9a03ec2eb0579 0x5c00a84ef0d3a 0x5e08f8a16802b)))) (q (q (q (w 0xee514803b14e1 0x356a08fc2d51b19 0x17c11a42bd867a 0xdf40dc82f685d7) (w 0x1ce417e433d86b2 0x2b458e8bd086b7 0x1c8439186570aaa 0x104c0b285dc86bb)) (q (w 0x21543e78817007e 0x252c3e587cd0fa6 0xbbc1ae8359067a 0x5ac51183ef0b96) (w 0x187c19782d50dba 0x287a01fc53d0d92 0x2884505803f0bc2 0xfe35089f7110a))) (q (q (w 0xfa0b2c35b144d 0x23e40588a27156a 0x257c0b582490372 0x80a01fc1651456) (w 0x1ce4515416583f6 0x2ea101c8f90492 0x247a177c8e7043a 0x288219ec91d0036)) (q (w 0x82a1b0c0170036 0x3dc057420b8982 0xd7a1b3c43706c7 0x2f0a1b4c32f1a1e) (w 0x136c570436b821a 0xdce39f803286df 0x10dc0198d3f035d 0x4520d7c4db19f6))))) (q (q (q (q (w 0x6be0d7811586de 0x170426482190b85 0x39d400385a30433 0x1bac0ac81470086) (w 0x7641b781af09b6 0x1e08a84db19f6 0xcc021cc8b1c3d 0x10e02181fe822b)) (q (w 0x148c28e81550019 0x1a8469f80910232 0x29ba08cc36f09b6 0x1d1c4e280110e72) (w 0x4720a3ca6914e2 0xc60e481610062 0x10a429181ad0015 0x86421b81148017))) (q (q (w 0xa041a78db10e4a 0x32ac05d4115832e 0x2c28c81150aa6 0x1b8c69f84f907c2) (w 0x2b1c26d80310d42 0x2c0a003c36f000e 0x148c00685a30232 0xdbc00480cd0192)) (q (w 0x136c69f81d8801b 0x1e006800715c6 0x2a006c1c903b1 0x3f427c83e1029e) (w 0xc61b784db1cea 0x35c40a382ad0765 0xdbc00585190202 0x76401880070dc6)))) (q (q (q (w 0xc400381011ae2 0x1c6b88101001a 0x13ec1b784db0062 0xba4021400789b6) (w 0x3601989c28017 0x15bc2bc800b0175 0x13aa003c0070aee 0x2e48e82210a7e)) (q (w 0x212018c253002d 0x3c024852309c6 0x21600d81888087 0x5ca064c6a70609) (w 0x97413841018fa2 0x17844af411584ee 0x4760fd8a290233 0x289a0a3c0c90de9))) (q (q (w 0x3d41f78a2b074a 0x287c2e5895f01ee 0x18544428a210232 0x78447c8a0b0df2) (w 0x6145d28105021a 0x26dc5938165109a 0x1bda001c0030b62 0xa082c63914be)) (q (w 0xe5e48a27041a 0x28aa0aac20d144d 0xa3a0b0c27b0572 0x13c417d826b044e) (w 0x204c3e4884b02f2 0x22c3cf87a110a6 0x33c2aa8245092a 0xf541ac8c71054e)))))))) (q (q (q (q (q (q (q (w 0x3a1403c826d114e 0x247c1f7883701e6 0x282c15e82030d42 0x25c37a824901ea) (w 0x289c39c866b1456 0x1b1c16a895f01ee 0x28844e98a2302c2 0x2c9c50f8003110a)) (q (w 0x1be430a8165133a 0x28a42d88155136e 0x28a408c8a2903da 0x28743a28a2c8007) (w 0x7ec03cca270006 0x119c2618098812f 0x76147801c8133 0xc42067c1091b31))) (q (q (w 0x3a208cc4db038e 0x61474882070002 0x374426d8119023a 0x115c212822b07c6) (w 0x4661ff8d7300ea 0x10d4027810f0301 0x117c31684db0232 0x35cc03a83ff08ae)) (q (w 0x55627a8180823b 0x5520b0c3bd0411 0x18b426d8435009e 0x1d41ff845708be) (w 0x28ea0aacd730232 0x1d5c104874b1cbe 0x5844b68437001a 0x4740aa81b50cc2)))) (q (q (q (w 0x117c31b811903e2 0x137435783ff038e 0x162208ccd7300ea 0x18dc4b6411d8906) (w 0xacc08e807d02ab 0x1f66b984dd0232 0x2b6411784850cd1 0x46435783ff03a6)) (q (w 0x42416d896c82c3 0x358a03ec16100fa 0x4646b984dd0566 0x127c0f8407d80fa) (w 0x18ec56c845b090a 0x1d426e86af07fe 0x84a03ac1191ae6 0x1f603a807d09b6))) (q (q (w 0xb6c4b6809303f5 0x136c03a807d021e 0x382c65e80ba80eb 0x360c1ff80610aee) (w 0x2546b981d900da 0x153c08e406180ea 0xbfc28e8457051a 0x1f6036814f0852)) (q (w 0x1f40fd80011ac5 0x60c05b82748127 0x120c0278051099a 0x1ec0e3845b01d2) (w 0x1f403680930c76 0x2546b981d900c2 0xffc03a80cf1b06 0x64457d8df280a3))))) (q (q (q (q (w 0x120c02784cd0796 0x1ec0e3845b01d2 0x18403e806d0c76 0x360c04a8d7303b2) (w 0x1441ff8075019e 0x30447158a38809f 0x112c24f828d0796 0x120c02883ff00c2)) (q (w 0x116a030c0751b06 0x144036806102aa 0x1d404a8d7303b2 0x117a030c04f07fe) (w 0x144027806102aa 0xffc6b981d900da 0x2672027c075012a 0x7c2028c39f0562))) (q (q (w 0xafa030c4df09ba 0x40c182406d826a 0x1ee0008a2880eb 0x1f60b982410731) (w 0x762049c2010641 0xa4401340958206 0x9e355851b0b82 0x69205bc73d0109)) (q (w 0x13aa067cad505e2 0x125405d40e98e2a 0x15542be85710266 0x74458082ae8233) (w 0x7743ed827c823b 0x47417c89cd10f6 0xb54096833703a2 0x34cc6148cc28267)))) (q (q (q (w 0x187417c41558276 0x58619b853f0d76 0x10dc0b0836314e1 0x286c10781c103b6) (w 0x2f520b0c16b000e 0x15f417c86150936 0x2ec19b853f0d76 0x295c442804314e2)) (q (w 0x76c10781c102c2 0x63c4978a1b02aa 0x1c09d800d0416 0x5ac21b83bd0616) (w 0xbcc661404382ee 0x286c2bc804f043e 0x8545168c290036 0x10e02188e3001e))) (q (q (w 0x13c10f82f30175 0x13e10a8c290af2 0xe00d83870005 0x13e001804f0365) (w 0x23420aac36311bd 0x552027c04f0002 0x13c00780430e7e 0x13e1de8437001a)) (q (w 0x1ab459b82f50021 0x34ec28c851706a2 0x146a0aac2590b7a 0x1c9c35086ab0b7a) (w 0x3ae405741618e42 0x59624484c5084e 0x6c20bbcaf30c81 0x4941c5816f1516)))))) (q (q (q (q (q (w 0xcbc38d804d079a 0x138c28c80d282f3 0x35c1b6819a81a7 0x34c29086a70e46) (w 0x5ac0438e5d02f2 0x13419640d389c6 0x9b400880d302aa 0x115c029817700ee)) (q (w 0x1c02786d91bea 0x170424481990276 0x83c0ed84c50afa 0x5942e880431852) (w 0x1cfc63c404d8cc2 0x96c03140d38e6a 0x5bc096891d1256 0x294c3628c6a80c7))) (q (q (w 0x18c19b8a17148e 0x224c44587991092 0xf34111838b01a6 0x35c06c80870602) (w 0x1b6402980770022 0x1c027816b0086 0x34a031c43701ee 0x291c1d08cc117f2)) (q (w 0x185439f86d91576 0x66c573806308be 0x1ab437d87070e36 0x195c09d80430b62) (w 0x76c24486610332 0xef40068c29041e 0x145428b81650b16 0x13142be85c1009a)))) (q (q (q (w 0x3302031c43701ee 0xe8466486171a12 0x1cfc55d8a4714a6 0x18c196832f05aa) (w 0x10c36c85b101ee 0x343308c29009e 0x5942be83bd086e 0xa2026c0af009a)) (q (w 0xeec1e640298276 0x115c03f826d0cce 0x154008840d0012 0x37d4655871d031e) (w 0x1c01484c10842 0x16002805a80c7 0x2a241af800b1255 0x5bc3c9879115aa))) (q (q (w 0x115422e83e900a6 0x68c31d832f1cba 0x179c22e400b82d6 0x564005807f08ae) (w 0x18c00484e31d1a 0x83c2aa80050022 0x1540c7812503b6 0x13042918d331956)) (q (w 0xc2c02680290842 0x1c027816b0086 0xe845658cc8800b 0x1b6450b8abb1506) (w 0x1cfc004c2d5065e 0xd6412c8af3001a 0x16c42108d3302c2 0x13c0218437077a))))) (q (q (q (q (w 0x22005c005000e 0xd6412c86f506e6 0x15f46148727154e 0x1c002800b0052) (w 0x10c21b83bd0b62 0xfc37a4005809e 0x1407b82a0800f 0x28a2002c0af086e)) (q (w 0x2c40fa84bf09ce 0x76c197800506b2 0x26102830b00a2 0xb0c005c2c7015d) (w 0xe2c54483170482 0xa1c0b982950f22 0x198c3838e2f03ea 0x465ee872300ce))) (q (q (w 0x12bc25680510012 0x14185858b0b4e 0x8140ed832f05aa 0x42004c579043a) (w 0x15e416a80050616 0x7d403e4011865e 0x31c405882c31c5e 0x14400883c50792)) (q (w 0xcbc16a80050616 0x1472008c20503b6 0x4475280298122 0x170425284a3093e) (w 0x874107821f0012 0x24e2004c0d90af2 0x1400480b90d56 0x2aea004c57908ce)))) (q (q (q (w 0x29c451489070326 0x460ed832f097e 0x7d400880010371 0x1c8c02883590162) (w 0x13ec35584cf09b6 0x87410782050012 0x141de85b10616 0xa2004c579043e)) (q (w 0xab42e084fb093e 0x23442d38ea509b6 0x15e410f80090002 0xe9c00782528013) (w 0xd140d3811e8023 0x237a014c3ef1176 0x24088803f95e6 0x178405740438022))) (q (q (w 0x13e0008078809b 0x460088043001e 0x241c45a8581033d 0x2ea40ed81dd03c6) (w 0x16e0548c708087 0x24ac031c0f5015d 0x6dc2d38a710086 0x240028229142e)) (q (w 0x2bcc00340438022 0x141c50d40678036 0xa2429b80110012 0x19c57982491416) (w 0x1de00880430012 0x247203ec0f712b5 0x1f4033807700c6 0x4400480050086))))))) (q (q (q (q (q (q (w 0x19e004813f0087 0x46441782eb115d 0x4c409580ed0b62 0xd643cc8ad517da) (w 0x8c4e6887b10e6 0x1b4c19782d50c52 0x3b402185470d7a 0x86a03bc01100ce)) (q (w 0x7ac1c6861500ba 0x128c24f88b300be 0x151c2e289050986 0xe3c583405d8b4e) (w 0x2c544b5821b07d2 0x7ac3c9838d0156 0x2414459805f046a 0x1af4369832f000a))) (q (q (w 0x19c07680430a8e 0x16c5f6407f8022 0x1dc02e807f0986 0xcbc23380050492) (w 0x4407686bd0da6 0x106c0218067070e 0xf4494405b8086 0x85c102803d913a)) (q (w 0x1b4c197805b03b6 0x19c07680430d7a 0x338c00e405b8022 0xc0c11380cf19da) (w 0x21cc4248ad507de 0x292c39f8a44803b 0x1e64098801d00bb 0x8c4e6811d10f6)))) (q (q (q (w 0x1af4369832f05aa 0x4402d80ed0a8e 0x30e40218067092a 0x76021800500b6) (w 0x183c139824f03ed 0x1b9c21685cf03ba 0x30e4536821b1752 0x1430a862912d6)) (q (w 0x19c1c380110a8e 0x171202dc01d0086 0x76c0ee84c3105e 0x4cc10882f9115e) (w 0x3b42d3801d00b6 0x16c42a38067070e 0x4419783bd0e16 0x7602186bd0da6))) (q (q (w 0x1400e824911e9 0x7ac5f688a480b7 0x246c16a89cd06b2 0x1b4c4ff853f0266) (w 0xef400880ed0d7a 0x10c00489f50e16 0x19e02d801d000a 0x32c45488e9f07b1)) (q (w 0x8dc01b80150252 0x2b5402d8067071a 0x21ec439828b0eee 0xf5c01189cd023a) (w 0xcbc24a82d50616 0x14fc4ff86bd0da6 0x744fa80ed0086 0x560088009000a))))) (q (q (q (q (w 0x8e37680f501b9 0x83c0f183c30b89 0x246c19f8ba90b02 0x169c00a8a090046) (w 0x744fa83870a7e 0xc2c00480110086 0x140414009800a 0x5630a8c968023)) (q (w 0x281200ec73f0019 0x6c4fb80150022 0x30c61c4011800a 0x44fb84db0276) (w 0x540588a04802b 0x5400889f4802b 0x792008c009000a 0x99200acb2f01aa))) (q (q (w 0x88c07a827302c6 0x2ec3308b65146a 0x86c2e786e7002a 0x24002830b1872) (w 0x23742a380af0c2a 0x8e0088629001e 0x188401183870061 0x451340238022)) (q (w 0x4ec0718c388063 0x18a40118031001e 0x8e0088009000a 0x325c09d80e3076d) (w 0x24aa018c00f0c2a 0x28d407a89071ca2 0x29c400a887d0cc2 0x187c52986e70b9e)))) (q (q (q (w 0x237c53480dd1cae 0xc4007830b142e 0x1400480110046 0x543128a46802b) (w 0x8c0088af314d2 0x185437c83b6802b 0x28a008c0230022 0x4400288850bc2)) (q (w 0x46011801500f6 0x56376853b0319 0x5600a844313e9 0x248c1f783030bb9) (w 0x8e43988491236 0x27342a3801d1411 0x2ec0e18359074e 0x136c636813b01b2))) (q (q (w 0xb5400283bd1d46 0x94c36980110012 0x40588a28803b 0x4b41b44031803a) (w 0x29c449588df0966 0x76c10280b101b2 0x38c040804112b2 0x139400e80310276)) (q (w 0x2ea200ec009000a 0x281450b8a711cae 0x2bcc0ed8abb0063 0xde00283bd0b62) (w 0x10e15180c10ccd 0x16e39187050175 0x14c1dd80430cc2 0x28d41be817507a2)))))) (q (q (q (q (q (w 0x22d44838797059e 0x78c0ee80af0fb2 0x4b4538803106be 0x285c4958e5701da) (w 0x141858a05155a 0x7401b832f0012 0xc601f806315e6 0xd641be811f1175)) (q (w 0x300406c83dc806f 0xa42ee8699041e 0x195c33088d507de 0x212456a857d0e4e) (w 0x233c01b88cd10e6 0x54377887b0eee 0x443698005003a 0x2ea014c6bd0662))) (q (q (w 0xdc014803f896a 0x21ec3bb8009119e 0x1400e80150dde 0x4435e86d30662) (w 0x1774330805c8053 0x13ac2aa87270cae 0x21ec3bb8a8306b2 0x2b5407684ef0d32)) (q (w 0xcc437788731092 0x16c00886bd0da6 0x2b5400484eb0aaa 0x1ddc541835910e6) (w 0x1bbc43d802901da 0xcc4002801d002a 0xc400886bd0da6 0xd64004803e806f)))) (q (q (q (w 0x21ec3bb80291506 0x1400e80150dde 0x4435e86d30662 0x8142e2403f8062) (w 0x292c1af82d31246 0x15f43938661090a 0xd643ed8503007e 0x21ec3bb80291506)) (q (w 0x1400e80150dde 0x4435e86d30662 0x125c393403f8062 0x15c40ca40438afa) (w 0x8142d480430176 0xfbc4ff81328087 0x21cc42485dd0046 0x1bbc18185d301da))) (q (q (w 0x8e35e83310da6 0x10c01185db006d 0x2a0c1ac803f0ba6 0x241de870b160e) (w 0x54377887b0eee 0x1b4c1988005003a 0xc401480110d7a 0x4600e8031027e)) (q (w 0x6c1c380071451 0x6cc00e80110222 0x4aa003c01d0022 0x3c001823f042a) (w 0x6ca008c009000e 0x56003800f0006 0xb3463680fd0149 0x132c05e80bb00c2))))) (q (q (q (q (w 0x1042e4836b1266 0xdb41be8c71002a 0x854001823f0022 0x140048007001e) (w 0xd3408781b2800f 0x1c00782150006 0x260be81b28007 0x22008c00703d1)) (q (w 0x7241f040158706 0x3a8c75281c3019a 0xcb435086ab002a 0x1c12c80090af2) (w 0x169c02480268013 0x237a00ac6ab0d42 0xa7a011c443036e 0x32c1f7812d076e))) (q (q (w 0x281453488b50966 0x8c52388df1256 0xbe401e891a804f 0x91a014c3370da6) (w 0x1aec01481c10e7e 0x9c61c8029874e 0x85c10280bb0cc2 0x8c17781db041e)) (q (w 0x1c9c00280030012 0xcb400a800704b2 0x4ec0038af3000a 0xc612c81ce802b) (w 0xc0460b840f01a1 0x12f405982330c2a 0x12cc0658027025a 0x24ac5028a69116a)))) (q (q (q (w 0x9e01184e511be 0xa430a80b31871 0x2bc1a581db004e 0x2ec2d380550022) (w 0x4ec00a85810afa 0x2bcc01184e504b2 0x140018009000e 0x141aa80ae8023)) (q (w 0x139400383870452 0x308200ac0110012 0x85c11188a700be 0x2bc356834b0602) (w 0x9a41f7861b06ba 0xcf40288289002a 0x221451081e90492 0xe1c4fb82290a7a))) (q (q (w 0x139400d80110222 0x1c12c80030012 0x262002c30b000a 0xd1c0574007814e) (w 0x4630d80ac8013 0x5650d801b1459 0x8e4cd82611339 0x2672013c2150fc9)) (q (w 0x2874014c005003e 0x289c3a38745136e 0x48c0574037945a 0x2bcc39b8a38807b) (w 0x42c184825901e2 0x10611880ae807f 0x2ba01fca3d007e 0xfc04b404384ee))))))))) (q (q (q (q (q (q (q (q (w 0xfc01380ae807f 0x1cdc07840278216 0x2bcc4f5800f007f 0xce440682150672) (w 0x38c4078400f842a 0x211407d82e30062 0xc604b8027001e 0x3c0188af31471)) (q (w 0x2ba007c097004e 0x2ba013c18300d6 0x38dc51c40318c72 0x12604b8a3d15e6) (w 0x2ba028c74b01e1 0x85401340558466 0x25c007814f0092 0x25c57981d4801f))) (q (q (w 0xb84589400f801e 0x2ba013c3d5079e 0x4007404984de 0x29b202ec0f100b7) (w 0x2dbc05740618532 0x18439c81f280c7 0x140c0af405d80ba 0x19c01d8a1680cf)) (q (w 0x9c0e740678a06 0x9e184805d042a 0x17610a8bcf015d 0xee28182610075) (w 0x3a03bc1bf142d 0x2d40a3403b8076 0x1da03fc2150df2 0x99c0b381690676)))) (q (q (q (w 0x22203bc3150a06 0xcec0334081929e 0x3c4007850302d2 0x9b41e983ab04b2) (w 0x6140bf80770102 0x3c418a800f1ab6 0x1fc01d821504b2 0x176013805d015e)) (q (w 0x3c402e87391479 0x3c43a8802704b2 0x3c2033c02704b2 0x174013825900c2) (w 0x297406d405d80ce 0x36c05740618072 0x1de12f80ae80cf 0x392c37283251101))) (q (q (w 0x9c04480af1c66 0x6fa03fc05d05be 0x3c199808d0072 0x174013825901e2) (w 0xf601e807f015e 0x5340ec81531c39 0x17601e805d0286 0x964040c73901e1)) (q (w 0x1740bf4027804e 0x286a01ec03d042a 0x98401e8a15004e 0xfa013c00f00fe) (w 0x9840a2899b0006 0x164013810f001e 0x3c013810f0a06 0x1be430a80668007))))) (q (q (q (q (w 0x2bac5388a65001e 0x19a01ec0270006 0x1be430a8a1514b2 0x29a4013810f001e) (w 0x8a4040403f8006 0xc087800f0a06 0xe013803f007a 0xf4001827b05a1)) (q (w 0x10dc0194003807e 0xf630e80388067 0xfe0078ab500c1 0xfc30b8ab5148d) (w 0x2bc00c800f007a 0x49c50640198066 0x9c08780330032 0x3c200cc003001e))) (q (q (w 0xc506805b0e76 0x43c50d8027021e 0x7cc0424033804e 0x1ce4001800f0066) (w 0xf60078033010a 0x214360815716b5 0x43c08380d9146e 0x10540018033004e)) (q (w 0x29b4007803d04f2 0x86c01c403d807a 0x642fb800f140a 0x38b200cc03d0066) (w 0x21400c803d0c42 0x21459e800f0066 0xe601e800f0066 0x6401c816d1471)))) (q (q (q (w 0x3c0018033007a 0x5c00080508007 0x43c01d8003001e 0x9c01d8aef004e) (w 0xd841c880f0802f 0x22143768503021e 0x3c0018027002e 0x3dc55a89f88007)) (q (w 0x5e0d080ae801f 0x663a8817b14d9 0x178453680651495 0x8b40a8804b1412) (w 0xc54982d509a2 0x292c32c80ac804f 0x20742f0884914da 0x5c4978aa1015e))) (q (q (w 0x14a420a80271216 0x295c37c861506c6 0x645498885147a 0x2fa019c739004f) (w 0x172c06f83ef0e22 0x1b240198a4518b6 0xc16a830b09a2 0x9c37e8a930dbe)) (q (w 0x342a019c6f90c2a 0x291407982dd0b96 0x1ce426886c9120a 0xc16a80330342) (w 0x2a4c01386fd0dbe 0x221434386f90c72 0x2bc00c800f004e 0x665798078801f)))))) (q (q (q (q (q (w 0x62007c6ed001e 0x3e00786ed010a 0x13a013c1c50509 0xce01386ed15e6) (w 0x286a01cc00f1429 0x3c01980390e72 0xee39c80328073 0x2ba01ec73b0065)) (q (w 0x9201fc03b0fea 0x13468140258212 0x31f413c84370d4a 0xf451b86f5042a) (w 0x2ce2025c03b0072 0x75c433404f811e 0x3b6461a87c507e6 0x209a028c5cb05f6))) (q (q (w 0xd040ef8c130aba 0x9bc1678ae71166 0x19cc0288223044a 0x1f3c42c865f0576) (w 0x1b5437e86c31b3a 0x9e421b8c4714b2 0xd944d482d50c2a 0xc0198025120a)) (q (w 0x854023803501b2 0x167c57b8c5b00d6 0x12c0d587851252 0x1bb401c8af300f2) (w 0x2bc31c8a450b96 0xec01e8a370df2 0xb3c4594035807e 0x89c112826f013a)))) (q (q (q (w 0x1ea43e582fb0446 0x29142cf83a1006a 0x18e4035892918b6 0x6ac02380af0f0a) (w 0x24141b2804b01b2 0x1e44d482d5004a 0x2bcc10a86f915ee 0xec01e8a59146e)) (q (w 0xcc36186ed1b3a 0x29b4012c0390006 0xee0128ab8806b 0x19a413f82cb0229) (w 0x41435184050be2 0xc2c057863916de 0xcc38588850076 0x3c01c8025005a))) (q (q (w 0xe7404f81e6807b 0x22e4045866f0486 0x9bc24a8007058a 0x1e140238cc3125e) (w 0x28f410a82d90aee 0x20341b2806b0ea2 0x42408685551216 0x386c27e84f901b2)) (q (w 0x3c01680031b3a 0x172c3d186db14ca 0xf452586170066 0xe4442802514ae) (w 0x1722003c6a5006a 0x31f4681847509ee 0xfe3528039042a 0xfc51e852f0399))))) (q (q (q (q (w 0x172c019800707d2 0xd401e8a4b0c2e 0x9452b8415086e 0x944f386f5110a) (w 0x209a003c0af0076 0xd040ef8af10dfe 0x9bc1678ae71172 0x242c406836500d6)) (q (w 0x364084810d0aaa 0x89470d84fd09f2 0xcac2ef83e90482 0xbb459c80f90cbe) (w 0x1a9452585cb0cb2 0x1b0c6ce86f50bc2 0x3c01680030066 0x1c42c87cf14ca))) (q (q (w 0x295c01a861f015e 0x24bc01c8885004a 0x2bc01289e7004a 0x2abc0868140800f) (w 0x7f40128039030a 0x50407e8d92801f 0x3c0358073101a 0xe4057803b000e)) (q (w 0x1e3768019004a 0x1b7471788851441 0x24ec057400f8616 0xbb452b401985be) (w 0x965398a6d1496 0xda007c6df001d 0x1ce404240338002 0xe620a804e806b)))) (q (q (q (w 0x95a01dc6c502b5 0x14a40dd403d81da 0x214360861b09a2 0xb2c057403f87de) (w 0x12e16780ae808f 0x2ba027c63b015d 0x1a4057405180e2 0x16e03780ae80b3)) (q (w 0x2ba02ec24b015d 0x3a41b84061849a 0x2b5407683ef0022 0x1c4de40119092) (w 0x2b6a032c88511ae 0x451d40678062 0x1ae02a833480d3 0x38fa02bcce900ad))) (q (q (w 0x7c4cd406f896e 0x282038c9b5000a 0x1bc1d98005003e 0x16ac05d406f9916) (w 0xa740214073833a 0x574024407f852e 0x9840fd4081863e 0xf4c00581388107)) (q (w 0xc740174087841e 0xb9c07f8238805f 0x16402881d88117 0x1400f89aa80a3) (w 0x286a046ce1f00b3 0x11c1ef408f8292 0x23409e40919856 0x23659a89c514d2))))))) (q (q (q (q (q (q (w 0x2e1c0fc80470351 0x25e11d82a4808f 0x18a04ccaf30119 0x189451f409d8dc6) (w 0x244043409f8c3e 0x98c0434091841e 0x3941604047808e 0x4dc17b40a186ca)) (q (w 0x1e4c3c88b15150e 0x62c16b40a382ea 0x1644e240a58b32 0x264019405994de) (w 0x28dc1728a3c814f 0x25e04680a7012e 0x2a64e4800711c5 0x2a2000c0010389))) (q (q (w 0xd6c37a40ab8e72 0x23404c80371456 0x2be17e8062815b 0x2b604c80ad144d) (w 0x25c2d880a70509 0x1ce445c40a7811a 0x4040ed83d30096 0xb543aa853705d6)) (q (w 0x52c1c58135065e 0xa0c3e687970d86 0x1682059c36501ca 0x142c41a84d70cda) (w 0x20cc12a80a10e72 0x14dc20a80a300ae 0xcbc4d980eb137a 0x2a1c361814b026a)))) (q (q (q (w 0xd9407282830f8a 0x2c142d888850166 0x12c459405787ae 0xe2c0ed81eb07a6) (w 0x270c29b814b00da 0xd9402b800d1352 0x39404680a70d86 0x1c2025c097015a)) (q (w 0x2bdc02540578162 0x6c02b404b811a 0x16c404c8285006e 0x2ac046401b811a) (w 0x6e04b804b0036 0x15e4e1800711b9 0x6e046804b0036 0x23404c80370569))) (q (q (w 0x1d4c053404b8b62 0x214058812080db 0x16c404c80a1850a 0x1d4c02580a3811a) (w 0x2342d880a08097 0x299c0258099144e 0x29b200dc01b012e 0xd9c00d404b8e7a)) (q (w 0x23b200dc097011a 0x76144801d003e 0x61a050c2c91211 0x10543618d070e26) (w 0x1c00e80a08157 0x23ba003c08d0132 0x241404b800700da 0xdc51540078036))))) (q (q (q (q (w 0x6f469f84748037 0x83c2e486f50d4a 0x29a00ec04d0af6 0x1c04b801d1146) (w 0xde0538753011a 0x2864d780671495 0xdc0468367012d 0x2b600e89c2806f)) (q (w 0x1c04b803714ce 0x32059c0a7011a 0xdc05984370096 0x23c0534037814e) (w 0x4450f404b806e 0x1ce466480af0fa6 0x247c16a800f065e 0x244023838b133a))) (q (q (w 0x27dc4db853d010e 0x26403c8a2111a2 0x29c003808d110a 0xea007c04b012e) (w 0x39ec01e87d30c4a 0x2441c58c591346 0x26f4076852d010e 0x277c526806513fa)) (q (w 0x3b40554011910a 0x1ce401f80a08077 0xec4c98017073e 0x23400380970022) (w 0x46053804b001e 0x12c00780350151 0x244451400f811a 0x29c04b800f0022)))) (q (q (q (w 0x25c046807d000e 0x1b4046809706ce 0x24a419780e0801f 0x14b404880471352) (w 0x285439e8a6d1386 0x29c04c8a27006e 0x29b404b8007001e 0x2dc02b4007801e)) (q (w 0x289c50a800714da 0x23404c8037001e 0xa44db400780de 0x460388a18801f) (w 0x26a2007c00f1455 0x283200bc005003e 0x2c14340118022 0x1ac0778094803f))) (q (q (w 0x6600382df0032 0xa6037809d14dd 0x278a01bc09d03a9 0x26ac01b8a39000a) (w 0xa40378019013a 0x1bc537807b0033 0x640194027804e 0xc742f84019804e)) (q (w 0x135c2ae80a4804f 0xce17180748053 0x6201bc06f14d1 0xca00cc06f18a2) (w 0x13400c4033800e 0xa4c03f80268033 0x7c00380550086 0xc0402d82e10086)))))) (q (q (q (q (q (w 0x13c02a82e70116 0x1340ea401f800e 0x640178308804f 0x1c02a8031000e) (w 0xee042801a805f 0xc1201ec0070601 0x1c18a4043800e 0x12e0038308808f)) (q (w 0x45a026c0070205 0x1c171405b800e 0x1b600382de80cb 0xaa2038c00704b1) (w 0x1c0444075800e 0x1ee003831880f3 0xc7203ec0070635 0x1c193407f800e))) (q (q (w 0x2260038328810f 0xd4a045c0070685 0x1c1ab408d800e 0x24600380c6811f) (w 0x322049c0070125 0x1c02a4095800e 0xe003800280ab 0x22020c0070081)) (q (w 0x1c0354009800e 0x1e003807680d7 0x1de045845914bd 0x29a204bc08d00c5) (w 0x285204cc06f15e6 0x23204ec019016e 0x10dc03180550062 0x28541308a69001a)))) (q (q (q (w 0x274536408d8032 0x23604c8a27011a 0xc4dc80998e8e 0xe01388d3004e) (w 0x7c027808f0235 0xbc189401f8032 0x12c01e8065003e 0x2644dc807100fe)) (q (w 0x5ac013808d00aa 0x1ce40138a3b0006 0x141da4003811a 0x234037873914de) (w 0x29ba001c00315e6 0xac4fa4005850a 0x1a8c03b401f8032 0x9e027805500c6))) (q (q (w 0x1bc00f87390075 0x25a00fc003011a 0x1ce414d402b804e 0x23400c806f0452) (w 0xc404b40038006 0x6402a8003005f 0x29c2001c01f086e 0xf6001801f80de)) (q (w 0xc457980150055 0xc00c8055007a 0xc57980c48007 0x154013802e802b) (w 0x5401189ab0226 0x202001c0030032 0xc8c60280158042 0x29bc03d805d00fa))))) (q (q (q (q (w 0x2402a806d00de 0x1d4c00186eb00d6 0x860018067011a 0x646f880190366) (w 0xea011c3bd011a 0x232010c0230042 0x26a010c0210ea6 0x17403e8323002a)) (q (w 0x82200ac6eb00da 0x1c00a807b00ce 0x2403580550dd6 0x11404940078006) (w 0x1e4005805d0092 0x2402a8019136a 0x26010800300d6 0x20c514803514e1))) (q (q (w 0x19c0048007011a 0x16c0ec40038006 0x1040214007809a 0x1bc09e400980b6) (w 0xaac00d401595e6 0x1cec0008015802a 0x403480148003 0x1ce40008a36802b)) (q (w 0xc5224001802a 0x29a45798a26802b 0x28c000401980de 0x6e00c806f0e7a) (w 0xadc00080b1006d 0x861de80370002 0x8e2cf81dd060d 0x17c2e384b10a55)))) (q (q (q (w 0x2240e5807303d6 0x14dc0118929040a 0x294420a80150c36 0x15c57b89a9026a) (w 0x36400c80ad120a 0x10dc00486a51a06 0x1bd43538885001a 0xdc01089c30002)) (q (w 0x7bc40240238006 0xa43ee81710cbe 0x20741868791108e 0x2e6c01c81dd061e) (w 0x8c04889290b3e 0x241288d0301b2 0x1a9c37e86bf120a 0x4c05681350d4a))) (q (q (w 0x186c20a89a90dea 0x2bdc00b84370a6e 0x844e1800d00ae 0x279400c86d70002) (w 0x221452885cb14b2 0x260018015006e 0x26a449483af00e9 0xfc0928135025e)) (q (w 0x6c4e1800d00ae 0x22145288009142a 0x2600a8019006e 0x1ce4004400d8e8e) (w 0x403780588027 0x340078af3001a 0x42007c0130002 0x21400280590162)))))))) (q (q (q (q (w 0x1bc00780010b62 0x6004800d0e72 0x2c40734005803e 0x400283bd14e6) (w 0x260008a1b14ce 0x240028af30075 0x360008a6c8013 0x2724004ca670011)) (q (w 0x21c37a400f8002 0x3c0028a7300e2 0x29b43a880010006 0x460008a3d0002) (w 0x1400883671411 0x2405440138002 0x22e2004c001000a 0x14c02881dd0692))) (q (q (w 0x1840b38049125e 0x1c03c80470016 0x254045813501b2 0x1bd401989af1216) (w 0x105429b8af7003a 0x295c5168a1b005a 0x3c008836715e6 0x4c006809f0012)) (q (w 0xc0008005110a 0x4d411e8846800f 0x105401f8025183e 0x28b44f786590b96) (w 0xd9c4f88a4b14ae 0x1c2c004853d0d82 0x4457980070076 0x2214009800d013e)))) (w 0x8003000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h20 h64 h81 h92 h108 h120 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722853 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3661,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z811,Z4109,Z811,Z811⟩,Z1753,Z2618⟩,⟨⟨Z189,Z3875,Z189,Z189⟩,(R u85 Z1062 85),(R u101 Z1932 101),(R u64 Z2867 64)⟩,⟨⟨Z492,Z3955,Z492,Z492⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2169 u108 108) u122 122),(R u57 Z3117 57)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4041,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1544,Z2371,Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4126,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1796,Z2655⟩,⟨⟨Z309,Z3901,Z309,Z309⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R u121 Z2935 121)⟩,⟨⟨Z510,Z3972,Z510,Z510⟩,(R Z1388 u92 92),(R Z2220 u108 108),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z671,Z4057,Z671,Z671⟩,Z1572,Z2406,Z3454⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z936,Z4142,Z936,Z936⟩,Z1841,(R Z2695 u120 120)⟩,⟨⟨Z405,(R Z3922 u20 20),Z405,Z405⟩,(R u85 Z1170 85),Z2042,(R u57 Z2952 57)⟩,⟨⟨Z539,Z3999,Z539,Z539⟩,Z1447,Z2240,(R u64 Z3270 64)⟩,⟨⟨Z722,Z4074,Z722,Z722⟩,(R u64 Z1622 64),(R (R Z2482 u108 108) u128 128),Z3525⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3829,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1018,Z4158,Z1018,Z1018⟩,(R u37 Z1873 37),Z2796⟩,⟨⟨Z466,Z3938,Z466,Z466⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R u121 Z3027 121)⟩,⟨⟨Z559,(R Z4025 u20 20),Z559,Z559⟩,Z1513,Z2341,Z3317⟩,⟨⟨Z781,Z4090,Z781,Z781⟩,(R u101 (R u65 Z1692 65) 101),Z2564,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z816,(R Z4113 u127 127),Z816,Z816⟩,Z1760,Z2641⟩,⟨⟨Z258,Z3881,Z258,Z258⟩,Z1076,(R u101 Z1937 101),(R u57 Z2915 57)⟩,⟨⟨Z498,Z3959,Z498,Z498⟩,(R (R Z1340 u92 92) u122 122),Z2191,(R Z3155 u127 127)⟩,⟨⟨Z621,Z4045,Z621,Z621⟩,Z1551,Z2379,Z3408⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z906 u20 20),Z4130,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1800,Z2664⟩,⟨⟨Z334,Z3909,Z334,Z334⟩,(R u21 Z1140 21),(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨⟨Z515,(R Z3977 u120 120),Z515,Z515⟩,(R Z1392 u92 92),Z2225,(R u64 Z3214 64)⟩,⟨⟨Z691,(R Z4061 u120 120),Z691,Z691⟩,Z1580,Z2415,Z3464⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3776,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z959 u20 20),Z4146,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1845,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z434 65),Z3926,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1216,Z2055,(R u57 Z2956 57)⟩,⟨⟨Z544,(R Z4009 u120 120),Z544,Z544⟩,(R u21 Z1461 21),(R u37 Z2278 37),(R u64 Z3274 64)⟩,⟨⟨Z746,(R Z4078 u127 127),Z746,Z746⟩,Z1646,(R (R Z2487 u108 108) u128 128),Z3566⟩⟩,⟨⟨⟨Z173,Z3835,Z173,Z173⟩,⟨Z1028,(R Z4162 u120 120),Z1028,Z1028⟩,(R u101 Z1890 101),(R Z2803 u120 120)⟩,⟨⟨Z473,(R Z3943 u20 20),Z473,Z473⟩,(R Z1282 u81 81),Z2138,(R u121 Z3040 121)⟩,⟨⟨Z564,(R Z4029 u20 20),Z564,Z564⟩,Z1527,Z2348,Z3322⟩,⟨⟨Z786,Z4097,Z786,Z786⟩,Z1712,Z2580,Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z820,Z4117,Z820,Z820⟩,Z1770,Z2645⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,(R u85 Z1103 85),(R u101 Z1941 101),(R u57 Z2922 57)⟩,⟨⟨Z502,Z3964,Z502,Z502⟩,Z1358,Z2195,(R u64 Z3172 64)⟩,⟨⟨Z647,(R Z4049 u127 127),Z647,Z647⟩,Z1559,Z2388,Z3432⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3749,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z923,Z4134,Z923,Z923⟩,Z1811,Z2681⟩,⟨⟨(R Z352 u69 69),Z3913,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1154,Z2011,(R u121 Z2943 121)⟩,⟨⟨Z520,(R Z3981 u20 20),Z520,Z520⟩,Z1398,Z2229,(R u64 Z3221 64)⟩,⟨⟨Z698,Z4065,Z698,Z698⟩,Z1587,Z2435,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3783,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z970,(R Z4150 u120 120),Z970,Z970⟩,Z1860,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3930,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1231 u120 120),(R u57 Z2067 57),(R u57 Z3002 57)⟩,⟨⟨Z548,(R Z4017 u20 20),Z548,Z548⟩,(R u85 Z1487 85),(R u101 Z2311 101),(R u64 Z3278 64)⟩,⟨⟨Z754,Z4082,Z754,Z754⟩,(R Z1656 u128 128),(R Z2537 u81 81),Z3572⟩⟩,⟨⟨⟨Z179,Z3858,Z179,Z179⟩,⟨(R Z1037 u92 92),(R Z4166 u127 127),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u101 Z1898 101),Z2814⟩,⟨⟨Z477,Z3947,Z477,Z477⟩,Z1305,Z2142,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z587,(R (R Z4033 u20 20) u127 127),Z587,Z587⟩,Z1536,Z2358,Z3329⟩,⟨⟨Z792,(R Z4101 u127 127),Z792,Z792⟩,Z1727,(R Z2589 u122 122),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z824,Z4122,Z824,Z824⟩,Z1775,Z2649⟩,⟨⟨(R Z298 u69 69),Z3895,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1107 85),(R u37 Z1960 37),(R u57 Z2926 57)⟩,⟨⟨Z506,Z3968,Z506,Z506⟩,Z1366,Z2215,Z3192⟩,⟨⟨(R Z666 u69 69),Z4053,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1566,Z2395,Z3439⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3757,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z929,Z4138,Z929,Z929⟩,Z1822,Z2688⟩,⟨⟨Z400,(R Z3917 u127 127),Z400,Z400⟩,(R u85 Z1166 85),Z2028,(R u57 Z2948 57)⟩,⟨⟨Z529,Z3990,Z529,Z529⟩,Z1406,Z2233,(R u64 Z3266 64)⟩,⟨⟨Z716,Z4070,Z716,Z716⟩,(R Z1604 u127 127),(R u64 Z2451 64),Z3505⟩⟩,⟨⟨⟨Z152,Z3789,Z152,Z152⟩,⟨(R Z983 u81 81),(R Z4154 u120 120),(R Z983 u81 81),(R Z983 u81 81)⟩,Z1867,Z2764⟩,⟨⟨Z459,Z3934,Z459,Z459⟩,(R u57 Z1245 57),(R u57 Z2080 57),(R u57 Z3012 57)⟩,⟨⟨Z555,(R Z4021 u20 20),Z555,Z555⟩,Z1500,Z2335,(R u64 Z3282 64)⟩,⟨⟨Z775,Z4086,Z775,Z775⟩,(R u37 (R u1 Z1666 1) 37),Z2557,Z3578⟩⟩,⟨⟨⟨Z184,Z3863,Z184,Z184⟩,(R u21 Z1044 21),(R u37 Z1907 37),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z486,Z3951,Z486,Z486⟩,Z1312,(R (R Z2164 u108 108) u122 122),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z591,Z4037,Z591,Z591⟩,Z1540,Z2367,Z3341⟩,⟨⟨Z806,Z4105,Z806,Z806⟩,Z1735,Z2598,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z812,(R Z4110 u120 120),Z812,Z812⟩,Z1754,Z2619⟩,⟨⟨Z190,Z3876,Z190,Z190⟩,(R u85 Z1066 85),(R u101 Z1933 101),(R u64 Z2873 64)⟩,⟨⟨Z495,Z3956,Z495,Z495⟩,(R (R Z1337 u92 92) u122 122),Z2170,(R u57 Z3118 57)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4042,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1545,Z2372,Z3390⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,Z4127,Z883,Z883⟩,Z1797,Z2658⟩,⟨⟨(R Z323 u5 5),Z3905,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R u121 Z2936 121)⟩,⟨⟨Z511,Z3973,Z511,Z511⟩,(R Z1389 u92 92),(R Z2221 u108 108),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z678,Z4058,Z678,Z678⟩,Z1573,Z2409,Z3455⟩⟩,⟨⟨⟨Z113,Z3773,Z113,Z113⟩,⟨Z954,Z4143,Z954,Z954⟩,Z1842,(R Z2696 u120 120)⟩,⟨⟨Z406,Z3923,Z406,Z406⟩,Z1180,Z2046,(R u57 Z2953 57)⟩,⟨⟨Z541,Z4001,Z541,Z541⟩,(R u21 Z1449 21),Z2241,(R u64 Z3271 64)⟩,⟨⟨Z723,(R Z4075 u120 120),Z723,Z723⟩,Z1627,(R (R Z2484 u108 108) u128 128),Z3539⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3830,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1019,Z4159,Z1019,Z1019⟩,(R u37 Z1879 37),Z2797⟩,⟨⟨Z469,(R Z3939 u127 127),Z469,Z469⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u121 Z3028 121)⟩,⟨⟨Z560,(R Z4026 u20 20),Z560,Z560⟩,Z1517,Z2342,Z3318⟩,⟨⟨Z782,Z4092,Z782,Z782⟩,(R u101 (R u65 Z1698 65) 101),Z2565,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z817,Z4114,Z817,Z817⟩,Z1761,Z2642⟩,⟨⟨Z261,Z3882,Z261,Z261⟩,(R u21 Z1081 21),(R u101 Z1938 101),(R u57 Z2917 57)⟩,⟨⟨Z499,(R Z3960 u127 127),Z499,Z499⟩,Z1341,Z2192,Z3158⟩,⟨⟨Z622,(R Z4046 u120 120),Z622,Z622⟩,Z1553,Z2382,Z3410⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3742,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z920,Z4131,Z920,Z920⟩,Z1801,Z2675⟩,⟨⟨Z346,Z3910,Z346,Z346⟩,(R u21 Z1141 21),(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨⟨Z516,Z3978,Z516,Z516⟩,Z1393,Z2226,(R u64 Z3215 64)⟩,⟨⟨Z692,Z4062,Z692,Z692⟩,Z1582,Z2417,Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3778,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z967,(R Z4147 u127 127),Z967,Z967⟩,Z1850,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z437 65),Z3927,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1219,(R Z2060 u120 120),Z2999⟩,⟨⟨Z545,Z4011,Z545,Z545⟩,Z1470,(R u37 Z2287 37),(R u64 Z3275 64)⟩,⟨⟨Z747,Z4079,Z747,Z747⟩,(R Z1653 u92 92),(R u57 Z2490 57),Z3568⟩⟩,⟨⟨⟨Z175,Z3839,Z175,Z175⟩,⟨Z1031,(R Z4163 u120 120),Z1031,Z1031⟩,(R u101 Z1891 101),Z2811⟩,⟨⟨Z474,Z3944,Z474,Z474⟩,Z1288,Z2139,(R u121 Z3041 121)⟩,⟨⟨Z565,(R (R Z4030 u20 20) u120 120),Z565,Z565⟩,Z1529,Z2353,Z3325⟩,⟨⟨Z788,Z4098,Z788,Z788⟩,Z1723,Z2583,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3710,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z821,Z4119,Z821,Z821⟩,Z1771,Z2646⟩,⟨⟨(R Z270 u5 5),Z3886,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1104 85),Z1957,(R u57 Z2923 57)⟩,⟨⟨Z503,Z3965,Z503,Z503⟩,Z1363,Z2196,(R u64 Z3174 64)⟩,⟨⟨Z657,Z4050,Z657,Z657⟩,Z1560,Z2389,Z3433⟩⟩,⟨⟨⟨Z87,Z3752,Z87,Z87⟩,⟨Z924,Z4135,Z924,Z924⟩,Z1814,Z2682⟩,⟨⟨Z365,(R Z3914 u120 120),Z365,Z365⟩,(R u85 Z1156 85),Z2022,(R u121 Z2944 121)⟩,⟨⟨Z521,Z3983,Z521,Z521⟩,Z1400,Z2230,Z3227⟩,⟨⟨Z700,Z4067,Z700,Z700⟩,Z1591,(R u64 Z2438 64),Z3496⟩⟩,⟨⟨⟨Z141,Z3784,Z141,Z141⟩,⟨Z971,Z4151,Z971,Z971⟩,Z1863,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z446 65),Z3931,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,(R u57 Z2070 57),(R u57 Z3003 57)⟩,⟨⟨Z550,(R Z4018 u20 20),Z550,Z550⟩,(R u85 Z1488 85),Z2325,(R u64 Z3279 64)⟩,⟨⟨Z772,Z4083,Z772,Z772⟩,(R (R Z1657 u92 92) u128 128),Z2541,Z3574⟩⟩,⟨⟨⟨Z181,Z3859,Z181,Z181⟩,⟨(R Z1039 u92 92),(R Z4167 u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u101 Z1901 101),Z2823⟩,⟨⟨Z478,Z3948,Z478,Z478⟩,Z1309,Z2143,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z588,Z4034,Z588,Z588⟩,Z1537,Z2361,Z3330⟩,⟨⟨Z795,(R Z4102 u127 127),Z795,Z795⟩,Z1728,(R Z2591 u122 122),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4123 u127 127),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1782,Z2650⟩,⟨⟨Z300,Z3896,Z300,Z300⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨⟨Z507,Z3969,Z507,Z507⟩,Z1367,(R Z2217 u108 108),Z3193⟩,⟨⟨(R Z668 u69 69),Z4054,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1569,Z2399,Z3445⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z930 u81 81),Z4139,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1828,Z2689⟩,⟨⟨Z401,Z3918,Z401,Z401⟩,(R u85 Z1167 85),Z2029,(R u57 Z2949 57)⟩,⟨⟨Z531,Z3993,Z531,Z531⟩,Z1407,Z2237,(R u64 Z3267 64)⟩,⟨⟨Z718,Z4071,Z718,Z718⟩,(R Z1605 u127 127),Z2457,Z3521⟩⟩,⟨⟨⟨Z154,Z3791,Z154,Z154⟩,⟨(R Z985 u81 81),(R Z4155 u120 120),(R Z985 u81 81),(R Z985 u81 81)⟩,(R Z1868 u108 108),Z2765⟩,⟨⟨Z460,Z3935,Z460,Z460⟩,(R u57 Z1248 57),(R u121 Z2093 121),(R u57 Z3013 57)⟩,⟨⟨Z556,(R Z4022 u20 20),Z556,Z556⟩,Z1506,Z2336,(R u64 Z3284 64)⟩,⟨⟨Z777,Z4087,Z777,Z777⟩,(R u37 (R u1 Z1672 1) 37),Z2560,Z3579⟩⟩,⟨⟨⟨Z185,Z3864,Z185,Z185⟩,(R u21 Z1046 21),(R u37 Z1910 37),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z488,Z3952,Z488,Z488⟩,Z1313,(R (R Z2166 u108 108) u122 122),Z3105⟩,⟨⟨Z596,Z4038,Z596,Z596⟩,Z1541,Z2368,Z3347⟩,⟨⟨Z807,Z4106,Z807,Z807⟩,Z1749,Z2607,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z813,Z4111,Z813,Z813⟩,Z1755,Z2623⟩,⟨⟨Z192,Z3877,Z192,Z192⟩,(R u85 Z1068 85),(R u101 Z1934 101),Z2882⟩,⟨⟨Z496,(R Z3957 u120 120),Z496,Z496⟩,(R (R Z1338 u92 92) u122 122),Z2181,(R u121 Z3137 121)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4043,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1546,Z2374,Z3399⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z901,Z4128,Z901,Z901⟩,Z1798,Z2659⟩,⟨⟨Z332,Z3906,Z332,Z332⟩,Z1128,(R u101 Z1988 101),(R u121 Z2937 121)⟩,⟨⟨Z512,Z3974,Z512,Z512⟩,(R Z1390 u92 92),Z2222,(R Z3209 u122 122)⟩,⟨⟨Z681,Z4059,Z681,Z681⟩,Z1574,Z2412,Z3458⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z956,(R Z4144 u120 120),Z956,Z956⟩,Z1843,(R Z2698 u120 120)⟩,⟨⟨(R u1 Z408 1),Z3924,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,Z2048,(R u57 Z2954 57)⟩,⟨⟨Z542,Z4003,Z542,Z542⟩,(R u21 Z1452 21),Z2242,(R u64 Z3272 64)⟩,⟨⟨Z724,Z4076,Z724,Z724⟩,Z1635,(R Z2485 u128 128),Z3563⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3832,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1022,(R Z4160 u127 127),Z1022,Z1022⟩,(R u37 (R Z1888 u5 5) 37),Z2799⟩,⟨⟨Z471,Z3940,Z471,Z471⟩,(R u121 Z1274 121),Z2117,(R u121 Z3029 121)⟩,⟨⟨Z561,(R Z4027 u20 20),Z561,Z561⟩,Z1519,Z2345,Z3319⟩,⟨⟨Z783,(R Z4095 u120 120),Z783,Z783⟩,(R u101 (R u65 Z1703 65) 101),Z2567,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z818,Z4115,Z818,Z818⟩,Z1763,Z2643⟩,⟨⟨Z262,Z3883,Z262,Z262⟩,(R u21 Z1082 21),(R u101 Z1939 101),(R u57 Z2918 57)⟩,⟨⟨Z500,Z3961,Z500,Z500⟩,Z1343,Z2193,Z3166⟩,⟨⟨(R Z642 u5 5),Z4047,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1554,Z2383,Z3412⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3745,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z921,(R Z4132 u127 127),Z921,Z921⟩,Z1808,Z2676⟩,⟨⟨(R Z348 u69 69),Z3911,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨⟨Z518,Z3979,Z518,Z518⟩,Z1395,Z2227,(R u64 Z3219 64)⟩,⟨⟨Z694,Z4063,Z694,Z694⟩,Z1584,(R Z2432 u127 127),Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3780,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z968,Z4148,Z968,Z968⟩,Z1851,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z440 65),Z3928,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1222,(R Z2061 u120 120),(R u57 Z3000 57)⟩,⟨⟨Z546,Z4013,Z546,Z546⟩,(R u85 Z1475 85),Z2299,(R u64 Z3276 64)⟩,⟨⟨Z749,Z4080,Z749,Z749⟩,(R (R Z1654 u92 92) u128 128),Z2511,Z3569⟩⟩,⟨⟨⟨Z176,Z3841,Z176,Z176⟩,⟨Z1034,(R (R Z4164 u120 120) u127 127),Z1034,Z1034⟩,(R u101 Z1894 101),Z2812⟩,⟨⟨Z475,Z3945,Z475,Z475⟩,Z1296,Z2140,Z3052⟩,⟨⟨Z573,(R Z4031 u20 20),Z573,Z573⟩,Z1530,Z2354,Z3327⟩,⟨⟨Z789,Z4099,Z789,Z789⟩,Z1724,Z2586,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3712,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z822,(R Z4120 u120 120),Z822,Z822⟩,Z1773,Z2647⟩,⟨⟨(R Z296 u69 69),Z3889,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1105 85),Z1958,(R u57 Z2924 57)⟩,⟨⟨Z504,Z3966,Z504,Z504⟩,Z1364,Z2207,Z3178⟩,⟨⟨Z660,Z4051,Z660,Z660⟩,Z1563,Z2392,Z3436⟩⟩,⟨⟨⟨Z88,Z3753,Z88,Z88⟩,⟨Z925,Z4136,Z925,Z925⟩,Z1817,Z2683⟩,⟨⟨Z375,Z3915,Z375,Z375⟩,(R u85 Z1157 85),Z2024,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z522,Z3985,Z522,Z522⟩,Z1401,Z2231,Z3237⟩,⟨⟨Z709,Z4068,Z709,Z709⟩,Z1596,Z2439,Z3500⟩⟩,⟨⟨⟨Z146,Z3786,Z146,Z146⟩,⟨Z972,Z4152,Z972,Z972⟩,(R Z1865 u108 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z449 65),Z3932,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1239 57),(R u57 Z2074 57),(R u57 Z3010 57)⟩,⟨⟨Z551,(R Z4019 u20 20),Z551,Z551⟩,(R u85 Z1490 85),Z2329,(R u64 Z3280 64)⟩,⟨⟨Z773,Z4084,Z773,Z773⟩,(R (R Z1658 u92 92) u128 128),Z2545,Z3575⟩⟩,⟨⟨⟨Z182,Z3861,Z182,Z182⟩,(R Z1040 u92 92),(R u101 (R Z1904 u69 69) 101),Z2824⟩,⟨⟨Z479,Z3949,Z479,Z479⟩,Z1310,Z2150,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z589,Z4035,Z589,Z589⟩,Z1538,Z2365,Z3331⟩,⟨⟨Z796,Z4103,Z796,Z796⟩,Z1729,(R Z2592 u122 122),Z3651⟩⟩⟩,⟨⟨⟨⟨Z61,Z3718,Z61,Z61⟩,⟨(R u21 (R u1 Z842 1) 21),Z4124,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1785,Z2652⟩,⟨⟨Z305,Z3897,Z305,Z305⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R u57 Z2928 57)⟩,⟨⟨Z508,Z3970,Z508,Z508⟩,Z1379,(R Z2218 u108 108),Z3204⟩,⟨⟨(R Z669 u69 69),Z4055,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1570,Z2400,Z3449⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z932 u81 81),(R Z4140 u127 127),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1834,Z2693⟩,⟨⟨Z403,Z3919,Z403,Z403⟩,(R u85 Z1168 85),Z2030,(R u57 Z2950 57)⟩,⟨⟨Z532,Z3995,Z532,Z532⟩,Z1410,Z2238,(R u64 Z3268 64)⟩,⟨⟨Z720,Z4072,Z720,Z720⟩,Z1606,Z2465,Z3522⟩⟩,⟨⟨⟨Z156,Z3792,Z156,Z156⟩,⟨(R Z988 u81 81),Z4156,(R Z988 u81 81),(R Z988 u81 81)⟩,(R Z1869 u108 108),Z2766⟩,⟨⟨Z463,(R Z3936 u120 120),Z463,Z463⟩,(R u57 Z1251 57),(R u121 Z2096 121),(R u57 Z3014 57)⟩,⟨⟨Z557,(R Z4023 u20 20),Z557,Z557⟩,Z1511,Z2339,(R u64 Z3288 64)⟩,⟨⟨Z778,Z4088,Z778,Z778⟩,(R u37 (R u1 Z1677 1) 37),Z2562,Z3594⟩⟩,⟨⟨⟨Z187,Z3866,Z187,Z187⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),(R u64 Z2861 64)⟩,⟨⟨Z489,Z3953,Z489,Z489⟩,Z1314,(R (R Z2167 u108 108) u122 122),(R u57 Z3106 57)⟩,⟨⟨(R Z612 u92 92),Z4039,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1542,Z2369,Z3351⟩,⟨⟨Z809,Z4107,Z809,Z809⟩,Z1750,Z2615,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z815,Z4112,Z815,Z815⟩,Z1758,Z2636⟩,⟨⟨Z193,Z3880,Z193,Z193⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1936 101),(R u57 Z2914 57)⟩,⟨⟨Z497,Z3958,Z497,Z497⟩,(R Z1339 u122 122),Z2188,(R u121 Z3138 121)⟩,⟨⟨Z619,Z4044,Z619,Z619⟩,Z1547,Z2375,Z3405⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z903,(R Z4129 u120 120),Z903,Z903⟩,Z1799,Z2661⟩,⟨⟨Z333,Z3908,Z333,Z333⟩,Z1129,(R u101 Z1995 101),(R u121 Z2938 121)⟩,⟨⟨Z513,Z3975,Z513,Z513⟩,(R Z1391 u92 92),Z2224,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z687,Z4060,Z687,Z687⟩,Z1577,Z2413,Z3463⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3775,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z957 u20 20),Z4145,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1844,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z429,Z3925,Z429,Z429⟩,Z1213,Z2052,(R u57 Z2955 57)⟩,⟨⟨Z543,Z4006,Z543,Z543⟩,(R u21 Z1456 21),Z2243,(R u64 Z3273 64)⟩,⟨⟨Z734,Z4077,Z734,Z734⟩,Z1640,(R (R Z2486 u108 108) u128 128),Z3564⟩⟩,⟨⟨⟨Z172,Z3833,Z172,Z172⟩,⟨Z1027,(R Z4161 u127 127),Z1027,Z1027⟩,(R u101 Z1889 101),(R Z2802 u120 120)⟩,⟨⟨Z472,Z3941,Z472,Z472⟩,(R u121 Z1277 121),Z2135,(R u121 Z3039 121)⟩,⟨⟨Z563,(R Z4028 u20 20),Z563,Z563⟩,Z1524,Z2347,Z3321⟩,⟨⟨Z784,(R Z4096 u120 120),Z784,Z784⟩,(R u101 (R u65 Z1704 65) 101),Z2579,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3707,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z819,Z4116,Z819,Z819⟩,Z1765,Z2644⟩,⟨⟨Z264,Z3884,Z264,Z264⟩,(R u21 Z1085 21),(R u101 Z1940 101),(R u57 Z2921 57)⟩,⟨⟨Z501,(R Z3963 u20 20),Z501,Z501⟩,Z1349,Z2194,Z3168⟩,⟨⟨(R Z644 u5 5),Z4048,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1558,Z2387,Z3424⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3746,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,Z4133,Z922,Z922⟩,Z1809,Z2677⟩,⟨⟨(R Z349 u69 69),Z3912,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1143 21),(R u101 Z1999 101),(R u121 Z2942 121)⟩,⟨⟨Z519,(R Z3980 u127 127),Z519,Z519⟩,Z1397,Z2228,(R u64 Z3220 64)⟩,⟨⟨Z697,(R Z4064 u127 127),Z697,Z697⟩,Z1585,(R Z2434 u127 127),Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3782,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z969,Z4149,Z969,Z969⟩,Z1854,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z441 65),Z3929,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1225,Z2064,(R u57 Z3001 57)⟩,⟨⟨Z547,(R Z4015 u127 127),Z547,Z547⟩,(R u85 Z1481 85),(R u101 Z2304 101),(R u64 Z3277 64)⟩,⟨⟨Z751,Z4081,Z751,Z751⟩,(R (R Z1655 u92 92) u128 128),(R u121 Z2516 121),Z3570⟩⟩,⟨⟨⟨Z177,Z3854,Z177,Z177⟩,⟨(R Z1036 u92 92),Z4165,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 Z1895 101),Z2813⟩,⟨⟨Z476,Z3946,Z476,Z476⟩,Z1302,Z2141,Z3076⟩,⟨⟨Z586,(R Z4032 u20 20),Z586,Z586⟩,Z1533,Z2356,Z3328⟩,⟨⟨Z790,Z4100,Z790,Z790⟩,Z1726,(R Z2588 u122 122),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3713,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z823,Z4121,Z823,Z823⟩,Z1774,Z2648⟩,⟨⟨(R Z297 u69 69),Z3892,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1106 85),(R u37 Z1959 37),(R u57 Z2925 57)⟩,⟨⟨Z505,Z3967,Z505,Z505⟩,Z1365,Z2214,Z3183⟩,⟨⟨(R Z665 u69 69),Z4052,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1565,Z2394,Z3437⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,(R Z4137 u120 120),Z927,Z927⟩,Z1818,Z2687⟩,⟨⟨Z399,Z3916,Z399,Z399⟩,(R u85 Z1159 85),Z2027,(R u57 Z2947 57)⟩,⟨⟨Z528,Z3987,Z528,Z528⟩,Z1404,Z2232,(R u64 Z3265 64)⟩,⟨⟨Z715,Z4069,Z715,Z715⟩,(R Z1602 u127 127),(R u64 Z2445 64),Z3501⟩⟩,⟨⟨⟨Z150,Z3787,Z150,Z150⟩,⟨Z980,(R Z4153 u127 127),Z980,Z980⟩,(R Z1866 u108 108),Z2753⟩,⟨⟨Z455,Z3933,Z455,Z455⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R u57 Z3011 57)⟩,⟨⟨Z554,(R Z4020 u20 20),Z554,Z554⟩,Z1496,Z2330,(R u64 Z3281 64)⟩,⟨⟨Z774,Z4085,Z774,Z774⟩,Z1659,Z2551,Z3577⟩⟩,⟨⟨⟨Z183,Z3862,Z183,Z183⟩,(R Z1041 u92 92),Z1905,Z2851⟩,⟨⟨Z480,Z3950,Z480,Z480⟩,Z1311,Z2161,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z590,Z4036,Z590,Z590⟩,Z1539,Z2366,Z3339⟩,⟨⟨Z804,Z4104,Z804,Z804⟩,Z1732,Z2594,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4125,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1788,Z2653⟩,⟨⟨Z308,(R Z3900 u20 20),Z308,Z308⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R u57 Z2929 57)⟩,⟨⟨Z509,Z3971,Z509,Z509⟩,Z1384,(R Z2219 u108 108),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z670 u69 69),Z4056,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1571,Z2401,Z3451⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z934 u81 81),Z4141,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1839,(R Z2694 u120 120)⟩,⟨⟨Z404,Z3920,Z404,Z404⟩,(R u85 Z1169 85),Z2031,(R u57 Z2951 57)⟩,⟨⟨Z533,Z3997,Z533,Z533⟩,Z1413,Z2239,(R u64 Z3269 64)⟩,⟨⟨Z721,Z4073,Z721,Z721⟩,Z1609,Z2470,Z3524⟩⟩,⟨⟨⟨Z159,Z3823,Z159,Z159⟩,⟨Z1016,Z4157,Z1016,Z1016⟩,(R Z1870 u108 108),Z2770⟩,⟨⟨Z465,Z3937,Z465,Z465⟩,(R u121 Z1265 121),(R u121 Z2100 121),(R u57 Z3015 57)⟩,⟨⟨Z558,(R Z4024 u20 20),Z558,Z558⟩,Z1512,Z2340,(R u64 Z3290 64)⟩,⟨⟨Z779,Z4089,Z779,Z779⟩,(R u37 (R u1 Z1678 1) 37),Z2563,Z3602⟩⟩,⟨⟨⟨Z188,Z3868,Z188,Z188⟩,(R u85 Z1060 85),Z1931,Z2862⟩,⟨⟨Z491,Z3954,Z491,Z491⟩,Z1331,(R Z2168 u122 122),(R u57 Z3111 57)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4040,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1543,Z2370,Z3359⟩,⟨⟨Z810,Z4108,Z810,Z810⟩,Z1752,Z2616,Z3660⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
