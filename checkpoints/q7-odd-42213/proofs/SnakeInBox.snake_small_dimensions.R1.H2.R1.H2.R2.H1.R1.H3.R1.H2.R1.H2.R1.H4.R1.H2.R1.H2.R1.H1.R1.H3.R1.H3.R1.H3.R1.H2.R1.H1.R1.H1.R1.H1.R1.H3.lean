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
private def s2722623 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3539303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 40136939708425) (lf 62129454227529)) (node (node (lf 17043571204103) (lf 100066027552796) (lf 17043571204103) (lf 17043571204103)) (lf 106114751783057) (lf 62128917192721) (lf 2056419)) (node (node (lf 47830836387863) (lf 105565196386356) (lf 47830836387863) (lf 47830836387863)) (lf 8254890043) (lf 66526426882073) (lf 137454927200446)) (node (node (lf 8117414157133615939732) (lf 13422559304) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691421857) (lf 53332690001999) (lf 3506487))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (lf 128104984289447) (lf 647245) (lf 876643)) (node (node (lf 10134659219) (lf 11275583518) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 14698569875) (lf 2023543)) (node (node (lf 118209782161559) (lf 13087719478) (lf 118209782161559) (lf 118209782161559)) (lf 33538661785629) (lf 136903762043033) (lf 3227907)) (node (node (lf 18144022470681) (lf 138552693194836) (lf 18144022470681) (lf 18144022470681)) (lf 1728707) (lf 6510338129) (lf 3490121))) (node (node (node (lf 13355786375) (lf 13087408144) (lf 13355786375) (lf 13355786375)) (lf 128655344124076) (lf 100344827939109294114897932) (lf 1067481769849749676)) (node (node (lf 46730922074117) (lf 1376291) (lf 46730922074117) (lf 46730922074117)) (lf 103366241173652) (lf 972894631594852500) (lf 16577650871)) (node (node (lf 84628054252200188107210760) (lf 117660629778496) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103915996946589) (lf 14832853147) (lf 3178773)) (node (node (lf 53330676293649) (lf 126459138850916) (lf 53330676293649) (lf 53330676293649)) (lf 117111478853765) (lf 130307766132963) (lf 3408215))) (node (node (node (lf 92918464454789) (lf 13087473688) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 16040730831) (lf 1007733)) (node (node (lf 99516071190661) (lf 12215189558) (lf 99516071190661) (lf 99516071190661)) (lf 1107989974220161190) (lf 9076798002144061571270) (lf 2072701)) (node (node (lf 50029859659795) (lf 1597536) (lf 50029859659795) (lf 50029859659795)) (lf 106115691372719) (lf 68725718491165) (lf 3309863)) (node (node (lf 55528894341157) (lf 16913358972) (lf 55528894341157) (lf 55528894341157)) (lf 56630687883271) (lf 131407277777063) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 99135754527523827993837576) (lf 128108608659625)) (node (node (lf 96217938927759) (lf 109961632350236) (lf 96217938927759) (lf 96217938927759)) (lf 106114751733905) (lf 114912791199888) (lf 1859763)) (node (node (lf 47830836371475) (lf 116560312827956) (lf 47830836371475) (lf 47830836371475)) (lf 12685107379) (lf 66526426865737) (lf 8389599329)) (node (node (lf 18144022454295) (lf 15772221512) (lf 18144022454295) (lf 18144022454295)) (lf 106115624304816) (lf 52232641437727) (lf 3277119))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (lf 792726454291169416) (lf 1679555) (lf 1925347)) (node (node (lf 12013723795) (lf 10603749406) (lf 12013723795) (lf 12013723795)) (lf 29140480991253) (lf 102762089264516544363790356) (lf 7986798679)) (node (node (lf 118208171532423) (lf 12214599734) (lf 118208171532423) (lf 118208171532423)) (lf 106115557187765) (lf 136903761928345) (lf 3350935)) (node (node (lf 35736342749209) (lf 14362173526) (lf 35736342749209) (lf 35736342749209)) (lf 55530505183301) (lf 106389051217826615441096736) (lf 3244363))) (node (node (node (lf 13356032135) (lf 9664462864) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 14832738501) (lf 13503521126143666798638)) (node (node (lf 46732801187861) (lf 1597475) (lf 46732801187861) (lf 46732801187861)) (lf 31339772698647) (lf 52232775721031) (lf 16712122600)) (node (node (lf 119307817394327) (lf 12885778496) (lf 119307817394327) (lf 119307817394327)) (lf 7084401006900703232156) (lf 1810525) (lf 3473689)) (node (node (lf 106113677910169) (lf 136354743648356) (lf 106113677910169) (lf 106113677910169)) (lf 7822338331541218279556) (lf 130307497435301) (lf 3539287))) (node (node (node (lf 110512261111941) (lf 10201333784) (lf 110512261111941) (lf 110512261111941)) (lf 91277957943850287122137102) (lf 14966972559) (lf 974931)) (node (node (lf 117108525670533) (lf 13423149128) (lf 117108525670533) (lf 117108525670533)) (lf 9076653868811560468630) (lf 9076798002144061472918) (lf 68726792364093)) (node (node (lf 102815008776339) (lf 15436636262) (lf 102815008776339) (lf 102815008776339)) (lf 12953575599) (lf 139103053766813) (lf 3309867)) (node (lf 95119098552453) (lf 127007486189767) (lf 8781695141208057757862) (lf 3309923)))) (node (node (node (node (lf 1089541) (lf 3473779) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 110514274869385) (lf 136904835899593)) (node (node (lf 1187857) (lf 125354795368476) (lf 1187857) (lf 1187857)) (lf 3959857203) (lf 5704933395) (lf 8121131093)) (node (node (lf 47832447049751) (lf 126455917625396) (lf 47832447049751) (lf 47832447049751)) (lf 16845889723) (lf 53332287234073) (lf 8389402689)) (node (node (lf 86441664369572614550798358) (lf 117661971955796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115489988768) (lf 14967070879) (lf 3178821))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 1044931881915957384) (lf 1794255) (lf 62129722662989)) (node (node (lf 29138736029715) (lf 117658348077086) (lf 29138736029715) (lf 29138736029715)) (lf 93091568025198314593337380) (lf 102762974726248130400518164) (lf 16712130791)) (node (node (lf 7895918115861830975622) (lf 15772074038) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139100906021045) (lf 1117012018828214424) (lf 3383707)) (node (node (lf 18143888220177) (lf 138552827412566) (lf 18143888220177) (lf 18143888220177)) (lf 55531042086981) (lf 1053968771944571074) (lf 3391821))) (node (node (node (lf 40133852209157) (lf 85772107743256) (lf 40133852209157) (lf 40133852209157)) (lf 12685025453) (lf 15906480269) (lf 1076488969238724782)) (node (node (lf 99516071190675) (lf 786467) (lf 99516071190675) (lf 99516071190675)) (lf 93696104703966975552176150) (lf 103367511405016791359471638) (lf 2056315)) (node (node (lf 720660063086346376) (lf 138551351017536) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738356211759) (lf 68725718605853) (lf 3391773)) (node (node (lf 106113677861009) (lf 15435956326) (lf 106113677861009) (lf 106113677861009)) (lf 1630279) (lf 1892455) (lf 3277149))) (node (node (node (lf 7379454313395251101828) (lf 15771828248) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226791) (lf 53331750395977) (lf 811091)) (node (node (lf 7822122132367603810436) (lf 15302197348) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737953558553) (lf 48934106603593) (lf 139104999932092)) (node (node (lf 1286173) (lf 917571) (lf 1286173) (lf 1286173)) (lf 12819292335) (lf 139103053652125) (lf 3375413)) (node (lf 125905424130181) (lf 127008023109831) (lf 1908841) (lf 3457381)))) (node (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (lf 1035923583082487942) (lf 8560226109437932765320) (lf 1117020816129425608)) (node (node (lf 7674638256168252850312) (lf 10469900316) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282405043) (lf 14698586323) (lf 8389566517)) (node (node (lf 100615985504407) (lf 136351522422836) (lf 100615985504407) (lf 100615985504407)) (lf 33539064504349) (lf 136903762043093) (lf 7584096321)) (node (node (lf 122606218076311) (lf 14227955796) (lf 122606218076311) (lf 122606218076311)) (lf 680003) (lf 1004422578034032798) (lf 3342663))) (node (node (node (lf 4764917767) (lf 11275468816) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 1053962173398220994) (lf 110016824881924623630434348)) (node (node (lf 15944596496389) (lf 10604077086) (lf 15944596496389) (lf 15944596496389)) (lf 93091568025198314593222676) (lf 121510599237781) (lf 2023639)) (node (node (lf 31338296188937) (lf 12885450816) (lf 31338296188937) (lf 31338296188937)) (lf 139101174472885) (lf 8255168603) (lf 3178765)) (node (node (lf 53330676293661) (lf 1925216) (lf 53330676293661) (lf 53330676293661)) (lf 117111747322053) (lf 107598678076773038304280644) (lf 3473749))) (node (node (node (lf 92918464454791) (lf 98966247473176) (lf 92918464454791) (lf 92918464454791)) (lf 15906218149) (lf 7449747535) (lf 7584210993)) (node (node (lf 117110136283283) (lf 917539) (lf 117110136283283) (lf 117110136283283)) (lf 105015642841239) (lf 122610110881943) (lf 16980599003)) (node (node (lf 972865490711117960) (lf 14228676692) (lf 972865490711117960) (lf 972865490711117960)) (lf 11732417495893935505438) (lf 68725987057693) (lf 3490079)) (node (node (lf 319523) (lf 1925232) (lf 319523) (lf 319523)) (lf 47833655336967) (lf 108203214755541699262988326) (lf 3342687))) (node (node (node (lf 112709673787525) (lf 86871887822876) (lf 112709673787525) (lf 112709673787525)) (lf 16040452239) (lf 53331750395921) (lf 2056439)) (node (node (lf 30238247673875) (lf 1376368) (lf 30238247673875) (lf 30238247673875)) (lf 66524279119897) (lf 66526963769431) (lf 16040845503)) (node (node (lf 85837127663781805736230924) (lf 16912449603) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1581121) (lf 1135028616360984732) (lf 3522869)) (node (lf 810742502202318980) (lf 7896134315035445444742) (lf 66528037642343) (lf 3408231))))) (node (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (lf 56628540137479) (lf 57729259986953) (lf 66527500738633)) (node (node (lf 25840603766799) (lf 105563585773596) (lf 25840603766799) (lf 25840603766799)) (lf 106114751766697) (lf 114912858284177) (lf 2056403)) (node (node (lf 30238247673863) (lf 12080144436) (lf 30238247673863) (lf 30238247673863)) (lf 4228341787) (lf 53332287332425) (lf 135255903944894)) (node (node (lf 8117414155484147122316) (lf 125357748158536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115691323553) (lf 53332690001951) (lf 3522871))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (lf 97318121808009) (lf 745551) (lf 1007723)) (node (node (lf 12013707411) (lf 98966650126366) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 1744981) (lf 8121147495)) (node (node (lf 100615985488019) (lf 109963377180726) (lf 100615985488019) (lf 100615985488019)) (lf 68723570810925) (lf 136903762026697) (lf 3252619)) (node (node (lf 18144022470673) (lf 14362083414) (lf 18144022470673) (lf 18144022470673)) (lf 1859779) (lf 6510338081) (lf 3539273))) (node (node (node (lf 10134610055) (lf 109960827043856) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 14027432133) (lf 1957999)) (node (node (lf 46732801155093) (lf 12080021539) (lf 46732801155093) (lf 46732801155093)) (lf 99517749035156) (lf 990909030104334484) (lf 2039929)) (node (node (lf 84628054252200188107194376) (lf 12885688384) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 139100905971885) (lf 16846151899) (lf 3375385)) (node (node (lf 88521357631641) (lf 15301697636) (lf 88521357631641) (lf 88521357631641)) (lf 125907571875973) (lf 130307766132933) (lf 3424599))) (node (node (node (lf 110510650499205) (lf 109961363914776) (lf 110510650499205) (lf 110510650499205)) (lf 4228243495) (lf 14966972615) (lf 958547)) (node (node (lf 117108257235077) (lf 12886278208) (lf 117108257235077) (lf 117108257235077)) (lf 1107989974220161174) (lf 8191327264458147414166) (lf 68727732019293)) (node (node (lf 10404369013426501156891) (lf 15301640259) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115691372703) (lf 105181121531399715726917660) (lf 3162411)) (node (node (lf 55528894275589) (lf 16643981424) (lf 55528894275589) (lf 55528894275589)) (lf 98531217785703672605851654) (lf 128108608413863) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 99135754527527676485877768) (lf 136904835915977)) (node (node (lf 113810124972175) (lf 116558702215196) (lf 113810124972175) (lf 113810124972175)) (lf 797232803100295312) (lf 1728595) (lf 1728691)) (node (node (lf 47832446984211) (lf 117659824472116) (lf 47832446984211) (lf 47832446984211)) (lf 16845873339) (lf 48933972287513) (lf 8389599297)) (node (node (lf 34636831121435) (lf 13422690376) (lf 34636831121435) (lf 34636831121435)) (lf 106115624304800) (lf 12913153249393756454942) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957412) (lf 1794253) (lf 2056427)) (node (node (lf 7748434236364146507923) (lf 13087522846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538930286629) (lf 102762974726248130400632852) (lf 7986798647)) (node (node (lf 118209782210711) (lf 125356540198966) (lf 118209782210711) (lf 118209782210711)) (lf 106115557187741) (lf 1117012018962530504) (lf 3416479)) (node (node (lf 53328528793625) (lf 15772336214) (lf 53328528793625) (lf 53328528793625)) (lf 55531042054213) (lf 6913040483) (lf 3260747))) (node (node (node (lf 7305658333200028598407) (lf 9664593936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234829) (lf 15906480325) (lf 16040911055)) (node (node (lf 46732801122309) (lf 13422362659) (lf 46732801122309) (lf 46732801122309)) (lf 93694038668630720082395158) (lf 103367511432038939215151174) (lf 16712122584)) (node (node (lf 88520954912905) (lf 15772155968) (lf 88520954912905) (lf 88520954912905)) (lf 9298010295745849426076) (lf 53332555817045) (lf 3490073)) (node (node (lf 106113677910161) (lf 138553766936676) (lf 106113677910161) (lf 106113677910161)) (lf 8412634141899923931268) (lf 1062977070778040516) (lf 3391835))) (node (node (node (lf 110511187435657) (lf 125354526933016) (lf 110511187435657) (lf 110511187435657)) (lf 11879702695) (lf 16040714383) (lf 974899)) (node (node (lf 117110136348821) (lf 14228455508) (lf 117110136348821) (lf 117110136348821)) (lf 35737953558581) (lf 9076798001593970114710) (lf 114852565098911132447113276)) (node (node (lf 981871590655615122) (lf 876611) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953575583) (lf 139103053717709) (lf 3326251)) (node (lf 125905692598437) (lf 127008023060679) (lf 9076843046387410583718) (lf 3375461)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (lf 127005875364007) (lf 128107668971721) (lf 136904835899561)) (node (node (lf 26939175837705) (lf 126454307012636) (lf 26939175837705) (lf 26939175837705)) (lf 3557187603) (lf 6107619411) (lf 8121131061)) (node (node (lf 47832446984199) (lf 12080472116) (lf 47832446984199) (lf 47832446984199)) (lf 16845856923) (lf 66526963769369) (lf 8121098337)) (node (node (lf 86441664369572614550765582) (lf 14227865684) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1597507) (lf 14967038159) (lf 3227973))) (node (node (node (lf 2617319431) (lf 83572547584016) (lf 2617319431) (lf 2617319431)) (lf 1044931881915941000) (lf 1925327) (lf 62129722662957)) (node (node (lf 46730922074131) (lf 10603986974) (lf 46730922074131) (lf 46730922074131)) (lf 93091568025198314593337364) (lf 121510599237843) (lf 16712130775)) (node (node (lf 7896026205551422750854) (lf 12214730806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139100906021021) (lf 6376104027) (lf 3178761)) (node (node (lf 35736342732825) (lf 15301640288) (lf 35736342732825) (lf 35736342732825)) (lf 46734412128261) (lf 1876069) (lf 3490125))) (node (node (node (lf 40133852274697) (lf 86871619387416) (lf 40133852274697) (lf 40133852274697)) (lf 15906250925) (lf 1695823) (lf 7584211053)) (node (node (lf 117108257235091) (lf 15301640227) (lf 117108257235091) (lf 117108257235091)) (lf 93696104730989123407757334) (lf 103367511432038939215052822) (lf 8389615707)) (node (node (lf 972865490711134356) (lf 13422362691) (lf 972865490711134356) (lf 972865490711134356)) (lf 35738356211743) (lf 53332555767885) (lf 3490077)) (node (node (lf 725166411895472272) (lf 136354877866086) (lf 725166411895472272) (lf 725166411895472272)) (lf 47834058006599) (lf 57731273252903) (lf 3342685))) (node (node (node (lf 24740957921293) (lf 10201464856) (lf 24740957921293) (lf 24740957921293)) (lf 16040452263) (lf 62127843418185) (lf 811059)) (node (node (lf 7822230220957683957892) (lf 15436415078) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524816023607) (lf 66526426882133) (lf 1139548160517701820)) (node (node (lf 51129237069845) (lf 1597552) (lf 51129237069845) (lf 51129237069845)) (lf 12819292319) (lf 995415378645057692) (lf 3391797)) (node (lf 99517413499013) (lf 118211393151111) (lf 62129454243941) (lf 3506533)))) (node (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (lf 1035927981531652230) (lf 8560262138234951729288) (lf 1049465172316979368)) (node (node (lf 1204243) (lf 136349911810076) (lf 1204243) (lf 1204243)) (lf 12550840499) (lf 14295916691) (lf 7852564565)) (node (node (lf 118208171548823) (lf 138550545711156) (lf 118208171548823) (lf 118208171548823)) (lf 68723570860085) (lf 119311441764505) (lf 3162371)) (node (node (lf 8191210140627843104910) (lf 15772319828) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 811075) (lf 6510338141) (lf 3375433))) (node (node (node (lf 4765048839) (lf 98965710602256) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 1679437) (lf 139104127590605)) (node (node (lf 29139004497941) (lf 10604118046) (lf 29139004497941) (lf 29139004497941)) (lf 103915996995749) (lf 119311307415701) (lf 2023607)) (node (node (lf 84628054144109948558278664) (lf 13087801408) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106115557073053) (lf 104576584825608357357961242) (lf 3358995)) (node (node (lf 35736342700049) (lf 917600) (lf 35736342700049) (lf 35736342700049)) (lf 125907840344261) (lf 107598678076773038304280612) (lf 3490133))) (node (node (node (lf 92919001325703) (lf 100065759117336) (lf 92919001325703) (lf 92919001325703)) (lf 15906349229) (lf 6375989319) (lf 7584194609)) (node (node (lf 86321931657349) (lf 16643981347) (lf 86321931657349) (lf 86321931657349)) (lf 100617327796375) (lf 122609976631495) (lf 16980598971)) (node (node (lf 17044376608787) (lf 14362001475) (lf 17044376608787) (lf 17044376608787)) (lf 106115691405495) (lf 68725718556749) (lf 3522847)) (node (node (lf 417827) (lf 16643981419) (lf 417827) (lf 417827)) (lf 56629748359175) (lf 108203214782563847118569510) (lf 3375457))) (node (node (node (lf 95118293082253) (lf 10469269532) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715618958) (lf 62128917192777) (lf 2023651)) (node (node (lf 47830433718291) (lf 16644374648) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023577) (lf 53332287348761) (lf 137455464202462)) (node (node (lf 88521223397525) (lf 16913031292) (lf 88521223397525) (lf 88521223397525)) (lf 35738356260897) (lf 1826911) (lf 3359031)) (node (lf 1026915284316102788) (lf 8486430125394151096454) (lf 62129454243913) (lf 3424615))))) (node (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 10846928735012479320070) (lf 57729259970569) (lf 66528037642313)) (node (node (lf 43432789811215) (lf 10469531676) (lf 43432789811215) (lf 43432789811215)) (lf 97318390276241) (lf 114912724066449) (lf 2056371)) (node (node (lf 47830433718279) (lf 13087703092) (lf 47830433718279) (lf 47830433718279)) (lf 8254906427) (lf 66526963769429) (lf 1126035162746568894)) (node (node (lf 8117414157133615890572) (lf 126457259802696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557105825) (lf 53332689936415) (lf 3211577))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 128104984289445) (lf 12175328519692063703106) (lf 1941739)) (node (node (lf 14161191059) (lf 100066161770526) (lf 14161191059) (lf 14161191059)) (lf 837769598330101906) (lf 48933972369477) (lf 8121147479)) (node (node (lf 118209782145171) (lf 116560447045686) (lf 118209782145171) (lf 118209782145171)) (lf 68723570810909) (lf 119311307448473) (lf 3293443)) (node (node (lf 53328528793629) (lf 125358687682646) (lf 53328528793629) (lf 53328528793629)) (lf 1613893) (lf 6510321753) (lf 3162443))) (node (node (node (lf 11208417415) (lf 116557896908816) (lf 11208417415) (lf 11208417415)) (lf 4094009381) (lf 14832771277) (lf 62129856897103)) (node (node (lf 29139004465157) (lf 12214255651) (lf 29139004465157) (lf 29139004465157)) (lf 103366241058964) (lf 990910679573102740) (lf 113643491687329514818043960)) (node (node (lf 88520954929301) (lf 125357211287616) (lf 88520954929301) (lf 88520954929301)) (lf 139100905971869) (lf 16846119067) (lf 3408153)) (node (node (lf 88521357631633) (lf 15772450916) (lf 88521357631633) (lf 88521357631633)) (lf 125908377247941) (lf 130307766132901) (lf 3473751))) (node (node (node (lf 92919001325701) (lf 116558433779736) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 16040714439) (lf 958515)) (node (node (lf 117110136316053) (lf 1376323) (lf 117110136316053) (lf 117110136316053)) (lf 1107986125593821334) (lf 9076798002144061571222) (lf 68727731888189)) (node (node (lf 102815008792731) (lf 15302418532) (lf 102815008792731) (lf 102815008792731)) (lf 12953575607) (lf 139103053766869) (lf 3244331)) (node (node (lf 10773132750418740527108) (lf 16912449648) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 98531217821735768159698950) (lf 9076870068535266394310) (lf 3539297)))) (node (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (lf 100616656707719) (lf 99135754527527676485861384) (lf 136904835915945)) (node (node (lf 927837191354318991) (lf 117658213859356) (lf 927837191354318991) (lf 927837191354318991)) (lf 1466419) (lf 5839167571) (lf 1126035161941164210)) (node (node (lf 30238650327047) (lf 12080382004) (lf 30238650327047) (lf 30238650327047)) (lf 12819325107) (lf 66526426865689) (lf 8389533793)) (node (node (lf 52229017165851) (lf 136352864600136) (lf 52229017165851) (lf 52229017165851)) (lf 869299194305052832) (lf 12913148743045081579550) (lf 3522881))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 1925325) (lf 1941613)) (node (node (lf 1220629) (lf 109961766567966) (lf 1220629) (lf 1220629)) (lf 31339638464533) (lf 102762974708232082422267924) (lf 7986667575)) (node (node (lf 118209782145159) (lf 126456051843126) (lf 118209782145159) (lf 118209782145159)) (lf 139101174472891) (lf 977398781112287384) (lf 3514795)) (node (node (lf 53328528793617) (lf 14362214486) (lf 53328528793617) (lf 53328528793617)) (lf 46734143692805) (lf 106993846205060452603936802) (lf 3293515))) (node (node (node (lf 1122313) (lf 136349106503696) (lf 1122313) (lf 1122313)) (lf 90673421238059478307602444) (lf 15906611405) (lf 16040911023)) (node (node (lf 83417800140907063963435012) (lf 14227767331) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 93696104730989123407855654) (lf 103366625961301253300994070) (lf 136905708339416)) (node (node (lf 119307817394325) (lf 12885819456) (lf 119307817394325) (lf 119307817394325)) (lf 1564735) (lf 68725718605909) (lf 3522841)) (node (node (lf 106113677893785) (lf 15435915366) (lf 106113677893785) (lf 106113677893785)) (lf 8412670170696942895236) (lf 1062977070778040484) (lf 3178845))) (node (node (node (lf 110512261177481) (lf 126454038577176) (lf 110512261177481) (lf 110512261177481)) (lf 12819243183) (lf 53331750412361) (lf 1007715)) (node (node (lf 117110136283269) (lf 14362673238) (lf 117110136283269) (lf 117110136283269)) (lf 31339772813337) (lf 1777753) (lf 139105000063196)) (node (node (lf 981886983952629915) (lf 1925187) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819325111) (lf 121510330736797) (lf 3522861)) (node (lf 99517145063557) (lf 118210990497927) (lf 9076870068535266164902) (lf 3391845)))) (node (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (lf 127005338427527) (lf 8560262142083443769540) (lf 128108474212521)) (node (node (lf 7674638247921714299016) (lf 10469859356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959873587) (lf 5839151123) (lf 8389566565)) (node (node (lf 100615582834835) (lf 15772057652) (lf 100615582834835) (lf 100615582834835)) (lf 9224227824150620029082) (lf 66526426767385) (lf 8121098305)) (node (node (lf 88521357615255) (lf 125358553464916) (lf 88521357615255) (lf 88521357615255)) (lf 565315) (lf 14967038111) (lf 3260741))) (node (node (node (lf 4764803079) (lf 85771570872336) (lf 4764803079) (lf 4764803079)) (lf 876591) (lf 1794243) (lf 68726792429645)) (node (node (lf 29139004465171) (lf 125354929586206) (lf 29139004465171) (lf 29139004465171)) (lf 93091568007182266614972436) (lf 119311307530389) (lf 16712130743)) (node (node (lf 1253401) (lf 136351656640566) (lf 1253401) (lf 1253401)) (lf 106115557138605) (lf 8255152219) (lf 3227913)) (node (node (lf 53328528777241) (lf 15435874400) (lf 53328528777241) (lf 53328528777241)) (lf 55531042021381) (lf 55531981545509) (lf 3375445))) (node (node (node (lf 9740205138888510980100) (lf 10200834072) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12684992677) (lf 5436465223) (lf 62129856946257)) (node (node (lf 99516339626131) (lf 15435874339) (lf 99516339626131) (lf 99516339626131)) (lf 93696104730988573316399126) (lf 122610110882003) (lf 13946297033705294348346)) (node (node (lf 972861642219094152) (lf 13423370312) (lf 972861642219094152) (lf 972861642219094152)) (lf 34638576148511) (lf 68725987057749) (lf 3522845)) (node (node (lf 864779649745649816) (lf 138553901154406) (lf 864779649745649816) (lf 864779649745649816)) (lf 56630151028807) (lf 108203214782563847118798918) (lf 3211615))) (node (node (node (lf 42333143965709) (lf 136349643374616) (lf 42333143965709) (lf 42333143965709)) (lf 12819226767) (lf 44535388905489) (lf 679987)) (node (node (lf 1237015) (lf 1376363) (lf 1237015) (lf 1237015)) (lf 66524279136281) (lf 48934106603545) (lf 139104060407996)) (node (node (lf 51131384569883) (lf 16643981379) (lf 51131384569883) (lf 51131384569883)) (lf 12819226783) (lf 1135028616763703452) (lf 3473717)) (node (lf 125906229502117) (lf 127007486173319) (lf 66527500755045) (lf 3539301)))) (node (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (lf 92919941079177) (lf 8560262142083443769480) (lf 893035)) (node (node (lf 1543675923) (lf 138548935098396) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 14698602707) (lf 7852564533)) (node (node (lf 100615582834823) (lf 105565330604086) (lf 100615582834823) (lf 100615582834823)) (lf 35738221977645) (lf 136903762043081) (lf 3187075)) (node (node (lf 8191210140627843072142) (lf 14227996756) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1614019) (lf 53332690051105) (lf 3408201))) (node (node (node (lf 10134560903) (lf 100065222246416) (lf 10134560903) (lf 10134560903)) (lf 1532079) (lf 6241755205) (lf 139104127590573)) (node (node (lf 46731190542357) (lf 136350046027806) (lf 46731190542357) (lf 46731190542357)) (lf 103915996881045) (lf 990910679573217476) (lf 16577781975)) (node (node (lf 84628054252200188107210772) (lf 109964048269376) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 139101174472877) (lf 14967087323) (lf 3490067)) (node (node (lf 53328528744465) (lf 16643981408) (lf 53328528744465) (lf 53328528744465)) (lf 112713432342661) (lf 107598678058756990325784612) (lf 3539285))) (node (node (node (lf 110511187370119) (lf 105563317338136) (lf 110511187370119) (lf 110511187370119)) (lf 15906218125) (lf 7449862223) (lf 111225344864161882050265136)) (node (node (lf 99516339658901) (lf 16912449571) (lf 99516339658901) (lf 99516339658901)) (lf 105015642742935) (lf 122609976631447) (lf 2056411)) (node (node (lf 32437673631771) (lf 14362894422) (lf 32437673631771) (lf 32437673631771)) (lf 106115691405471) (lf 51132995575837) (lf 3178789)) (node (node (lf 811043) (lf 16644923512) (lf 811043) (lf 811043)) (lf 56630687948871) (lf 108203214782563297027211302) (lf 3408225))) (node (node (node (lf 918828892453732493) (lf 11275567132) (lf 918828892453732493) (lf 918828892453732493)) (lf 62126769446959) (lf 53331750363153) (lf 2023635)) (node (node (lf 17044108140551) (lf 16912810108) (lf 17044108140551) (lf 17044108140551)) (lf 11511056563710617616408) (lf 66526426882121) (lf 137455464202430)) (node (node (lf 121506840682645) (lf 116561655005256) (lf 121506840682645) (lf 121506840682645)) (lf 96716463925156082222497824) (lf 53332690034775) (lf 3408183)) (node (lf 1026919682631049348) (lf 8486466157489704943750) (lf 66527500755017) (lf 3457383))))) (node (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 99135754527527676485877828) (lf 136904835916005)) (node (node (lf 113809185431687) (lf 13087506460) (lf 113809185431687) (lf 113809185431687)) (lf 106114751766673) (lf 114912791199944) (lf 1859795)) (node (node (lf 47832447000599) (lf 109963242962996) (lf 47832447000599) (lf 47832447000599)) (lf 12819341499) (lf 53332287332377) (lf 8389599345)) (node (node (lf 1302559) (lf 13422649416) (lf 1302559) (lf 1302559)) (lf 869299194305052832) (lf 52232909938719) (lf 3277117))) (node (node (node (lf 13221568645) (lf 3342715) (lf 13221568645) (lf 13221568645)) (lf 128104447385737) (lf 1695949) (lf 1958123)) (node (node (lf 10403111059) (lf 105563719991326) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 102762974726248130400632900) (lf 8121147447)) (node (node (lf 100615985488007) (lf 117659958689846) (lf 100615985488007) (lf 100615985488007)) (lf 95509714830349899919622172) (lf 136903762026649) (lf 3326211)) (node (node (lf 18144022437905) (lf 126458199326806) (lf 18144022437905) (lf 18144022437905)) (lf 46734412161093) (lf 6510288929) (lf 3195211))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (lf 7315234853) (lf 15906513101) (lf 62129856897071)) (node (node (lf 46731190509573) (lf 12885426211) (lf 46731190509573) (lf 46731190509573)) (lf 1499191) (lf 1761367) (lf 136905708339416)) (node (node (lf 119307280507029) (lf 126456722931776) (lf 119307280507029) (lf 119307280507029)) (lf 139100905906333) (lf 9224371956933029675162) (lf 3424537)) (node (node (lf 106113677910173) (lf 15301738596) (lf 106113677910173) (lf 106113677910173)) (lf 125908377182341) (lf 128108474179749) (lf 3490135))) (node (node (node (lf 110511187370117) (lf 117657945423896) (lf 110511187370117) (lf 110511187370117)) (lf 7449600047) (lf 16040845519) (lf 1007735)) (node (node (lf 99516339626117) (lf 1597608) (lf 99516339626117) (lf 99516339626117)) (lf 1107989974220062870) (lf 9076770979996205891734) (lf 8389500989)) (node (node (lf 120407060603027) (lf 15435874371) (lf 120407060603027) (lf 120407060603027)) (lf 106115691307167) (lf 121510733455517) (lf 3260715)) (node (node (lf 99517413531813) (lf 138555109113976) (lf 99517413531813) (lf 99517413531813)) (lf 118211393167559) (lf 9076870068535266394278) (lf 3162467)))) (node (node (node (node (lf 106662426886276) (lf 3391859) (lf 106662426886276) (lf 106662426886276)) (lf 127005875314855) (lf 119310502125765) (lf 128108608430249)) (node (node (lf 927837191354310790) (lf 10469769244) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691421747) (lf 6107603027) (lf 8121131109)) (node (node (lf 47830836371463) (lf 125356405981236) (lf 47830836371463) (lf 47830836371463)) (lf 12819325083) (lf 66526963769417) (lf 8389533761)) (node (node (lf 52231030448159) (lf 138551887888456) (lf 52231030448159) (lf 52231030448159)) (lf 106115624206496) (lf 14967070935) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044928033423917192) (lf 1695939) (lf 68727060930661)) (node (node (lf 15944596496403) (lf 116558836432926) (lf 15944596496403) (lf 15944596496403)) (lf 93089501971846011145191444) (lf 102762974726246480931749908) (lf 2040055)) (node (node (lf 6715326495144419672198) (lf 12214689846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103916399665309) (lf 1117012018962432152) (lf 3547567)) (node (node (lf 53330676293663) (lf 136353804124246) (lf 53330676293663) (lf 53330676293663)) (lf 55530236715013) (lf 15504023779) (lf 3342667))) (node (node (node (lf 40133852209159) (lf 138548129792016) (lf 40133852209159) (lf 40133852209159)) (lf 11879686309) (lf 14832738445) (lf 16040714415)) (node (node (lf 86321931657363) (lf 14362001443) (lf 86321931657363) (lf 86321931657363)) (lf 93696104730989123407855638) (lf 103367511432038939215151126) (lf 16712007896)) (node (node (lf 119307817394313) (lf 136352327729216) (lf 119307817394313) (lf 119307817394313)) (lf 35738356244535) (lf 51133398294557) (lf 3326235)) (node (node (lf 106113677893777) (lf 15772467302) (lf 106113677893777) (lf 106113677893777)) (lf 8412670172895966150788) (lf 1044961022799544484) (lf 3244381))) (node (node (node (lf 110512261243017) (lf 10201423896) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 62128917192783) (lf 1007699)) (node (node (lf 6641530511650192507012) (lf 1376352) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524279136309) (lf 53332287348821) (lf 139105000063164)) (node (node (lf 981886983952621714) (lf 1597547) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819325087) (lf 139103053717661) (lf 3440943)) (node (lf 125906229469349) (lf 127007083520135) (lf 9076870067985174806694) (lf 3424613)))) (node (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (lf 819750800968704134) (lf 7969930299079227113608) (lf 136904835670185)) (node (node (lf 7674638256168252850316) (lf 15771861020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691405331) (lf 14430150867) (lf 8389566549)) (node (node (lf 118207768879251) (lf 12080513076) (lf 118207768879251) (lf 118207768879251)) (lf 1548349) (lf 119311441764553) (lf 8120967233)) (node (node (lf 122606352326807) (lf 126458065109076) (lf 122606352326807) (lf 122606352326807)) (lf 581699) (lf 14966972575) (lf 3211591))) (node (node (node (lf 2617434119) (lf 86871082516496) (lf 2617434119) (lf 2617434119)) (lf 10994736881380318609442) (lf 1925339) (lf 68726792429613)) (node (node (lf 46732801122323) (lf 126454441230366) (lf 46732801122323) (lf 46732801122323)) (lf 93091568025196665124454420) (lf 121510599237829) (lf 2023655)) (node (node (lf 31337759301641) (lf 138550679928886) (lf 31337759301641) (lf 31337759301641)) (lf 106115557138589) (lf 6376087635) (lf 3326217)) (node (node (lf 53328528777233) (lf 876640) (lf 53328528777233) (lf 53328528777233)) (lf 97926681079912863791333380) (lf 57731139018789) (lf 3391829))) (node (node (node (lf 84122371432583) (lf 11275534360) (lf 84122371432583) (lf 84122371432583)) (lf 11611185293) (lf 6376005711) (lf 7584211025)) (node (node (lf 117108525670547) (lf 1925155) (lf 117108525670547) (lf 117108525670547)) (lf 105015642841255) (lf 122610110881991) (lf 2072827)) (node (node (lf 972865490711134344) (lf 14227767363) (lf 972865490711134344) (lf 972865490711134344)) (lf 34638307647519) (lf 53332555767837) (lf 3440927)) (node (node (lf 303139) (lf 917611) (lf 303139) (lf 303139)) (lf 56630687899719) (lf 108203214782563847118798886) (lf 3318163))) (node (node (node (lf 9887797121270329483268) (lf 138548666662936) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 62128917192781) (lf 111830139851395718072385586)) (node (node (lf 17044108140563) (lf 1925288) (lf 17044108140563) (lf 17044108140563)) (lf 35737953542169) (lf 53332287348809) (lf 16577847487)) (node (node (lf 85837127663781805736280084) (lf 16644595832) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7084410014100092207262) (lf 1135028616763637916) (lf 3506485)) (node (lf 125906229436549) (lf 127008023044231) (lf 57731273498697) (lf 3359079)))) (node (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (lf 128104447402149) (lf 8560262142083443753096) (lf 909419)) (node (node (lf 82814444134824463330082835) (lf 10603487262) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550856883) (lf 14430134419) (lf 7852433461)) (node (node (lf 118207768879239) (lf 12214362166) (lf 118207768879239) (lf 118207768879239)) (lf 35738221977629) (lf 119311441666201) (lf 3195139)) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (lf 1630403) (lf 6510338137) (lf 3457353))) (node (node (node (lf 11208302727) (lf 105562780467216) (lf 11208302727) (lf 11208302727)) (lf 1925295) (lf 7315496973) (lf 139104127393965)) (node (node (lf 29138736029701) (lf 138549069316126) (lf 29138736029701) (lf 29138736029701)) (lf 103366241173668) (lf 990910679573217428) (lf 16577781943)) (node (node (lf 84628054252196339615170568) (lf 116561118134336) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 139101174472861) (lf 16846135515) (lf 3522835)) (node (node (lf 53330676293657) (lf 16912449632) (lf 53330676293657) (lf 53330676293657)) (lf 125908377215173) (lf 107598678076773038304034852) (lf 3359063))) (node (node (node (lf 110512261111943) (lf 10201096216) (lf 110512261111943) (lf 110512261111943)) (lf 8707709976289488437388) (lf 14966989007) (lf 974965)) (node (node (lf 117108525703317) (lf 12080971828) (lf 117108525703317) (lf 117108525703317)) (lf 855784546461073558) (lf 122609976533143) (lf 2056379)) (node (node (lf 50029859676187) (lf 786499) (lf 50029859676187) (lf 50029859676187)) (lf 12953575611) (lf 68725718556701) (lf 3227943)) (node (node (lf 1351717) (lf 16912449643) (lf 1351717) (lf 1351717)) (lf 56630151012359) (lf 131407277777095) (lf 3440993))) (node (node (node (lf 918828892453707908) (lf 98966515908636) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783081) (lf 62127843385361) (lf 2023603)) (node (node (lf 30238650343447) (lf 100067638165556) (lf 30238650343447) (lf 30238650343447)) (lf 4228358203) (lf 48934106505241) (lf 137455464071358)) (node (node (lf 8117288054694580748428) (lf 117661166649416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115691421873) (lf 53332690034719) (lf 3473719)) (node (lf 1368103) (lf 1646665) (lf 66528037642341) (lf 3506535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b52209c413090d 0x13dc26546d58c46 0x160426549e987ae 0x17e449949eb87ba) (w 0x13e44c949ed925a 0x13cc4d149ef9322 0xb9a4f7c9ef0a0a 0x1f7a16fc2df0cfe)) (q (w 0xb8a173c7471036 0x7b416247478532 0x123426749f181ce 0xd7c1b4824093e7) (w 0x27de41587ec93eb 0x133626986690999 0x134e3a187310f7e 0x27e62c184fb0282))) (q (q (w 0x27ee2c184fb0999 0xa3c34f80c30565 0x27fe19b82c093fb 0x280635c859309c1) (w 0x1e6c501c8310f7d 0x281e418877a940b 0x4f41678a098e86 0x28360618a0b851e)) (q (w 0x4f2414c82b1051 0x1bea507c10709ea 0x1d0a508c67d0d06 0x28562678a139406) (w 0x285e3358675099d 0x44450cc28f059d 0x287636b86ec9437 0x287e24684f10955)))) (q (q (q (w 0x1342510c6b909c9 0x19f42744a238222 0xf0426044e389c6 0x2ec15944e981da) (w 0x198c17b831f144b 0x4044fd4a278cea 0xd741b3824093f7 0x28a60e4815686bb)) (q (w 0x2422515c5ab0ba9 0x28b648c89070a46 0x253c49e8523127d 0x149c294897c945f) (w 0x2634292899e9463 0x148c4324a319462 0x28ce518887510c6 0x21a44de85291301))) (q (q (w 0x1d464158750946b 0x1b3a51bc6d70de1 0x20c43da4a398c2e 0x20943d34a3b8f7e) (w 0x28fe0e488b2947b 0x1f6a520c339146d 0x28ec2564a439062 0x1a4427984cb148b)) (q (w 0x203433b4a47891a 0xd0c378480d8e62 0x182c3634a498dae 0x260428f89a29497) (w 0x23bc51c89bc949b 0xdac37f4a4f9302 0x1f12529c59514a3 0x1dc252ac7fd1016))))) (q (q (q (q (w 0xdcc16f4a57940e 0x1aec1b982e294b3 0x297641587b694b7 0x184c4a24a5f8fba) (w 0x16a2530c8e3129e 0x290c3df4a638fb6 0xad2532c5a91487 0x1f8c3f04a6785de)) (q (w 0x29a636082e28fc3 0x139a535ca5b1239 0x297c2d44a6d87d6 0x29be1dc84bc94bf) (w 0x291a538c6d70ddd 0x73443c4a478d4a 0x29d633f82c094e7 0x246253bc2830481))) (q (q (w 0x131253cc9070a52 0xa3c5334a7b8772 0xae433282ae94cf 0x23ac07288de855f) (w 0x199635a86cc8573 0x29f648c80e5133d 0x1d4a53fc0e502a9 0x3944ce472d8e5a)) (q (w 0x1f5c3d64753922e 0x2a0611b84250ed2 0x1b2a541c20d05c9 0xa741604a858d6a) (w 0x1b32544c0d9150f 0xfb400746cd8c2e 0x2a3619c86f09517 0x12a625486630961)))) (q (q (q (w 0x12c60e4836b071d 0x1daa547c3170de1 0x24023b5c2370e52 0x205a548c1cd01ba) (w 0x12fa549c7731056 0x290444e4a95892e 0x2a46548888310fe 0xb7a54bc6bb05c5)) (q (w 0x2a6e1b18a99841a 0x79c54ec9f50711 0xa841714a9f8672 0x2a8e1a286f09543) (w 0x12fa552c6db0481 0x110c20e4aa78ade 0x93c1204aa98836 0x2ab641587729557))) (q (q (w 0x1dda4bbc977001d 0x2ac63dd8aaf8fc6 0x2ad62568ab3856a 0x2ade28f8529135d) (w 0x2adc4c6852112fd 0x1fc440587b8956f 0x2aee2de84ad1573 0xb7a55ec3450581)) (q (w 0xdb41204abf840e 0x2b0635786c686db 0x2ad23ddc7e30f75 0x1abc3644ab58d3e) (w 0x2b162aa88769587 0x250a545c39f1515 0x70c4594ac7839a 0x2b2631686f48387)))))) (q (q (q (q (q (w 0x205a40cc81b1031 0x20c43fb4acb94ba 0x2b3635d82e48fef 0x8da567c6750959) (w 0x1abc36547698ed2 0x183c108823095a3 0x12840b3854695a7 0xa0c0f3823282cf)) (q (w 0xb3c395877c8a8f 0x299c177828f0ee6 0x8c256ac6a70d26 0x4cc120804504fe) (w 0x2b5e2a380a90536 0x2b660e680dd02b1 0x2af2455c8ab001d 0x13e42664abd8532))) (q (q (w 0x73419f839095b7 0x14fe29f868c95bb 0x55a53dc56d14f5 0x140c432406b80d6) (w 0x19d41594adf90c6 0x2b8e29186c695c3 0x1cac0ef8773055d 0x6be0d7885295cb)) (q (w 0x1c82573c6d70df5 0x43b28ae99026 0x2bb612c823295d7 0x2bbe19883430481) (w 0x10940008ae90f51 0x2bc6342870495d3 0x1ea2579c28f0561 0xa641614af59026)))) (q (q (q (w 0x2be635886c895ef 0x20ac3ce45e38bc6 0x2bf62038afb8f6e 0x172a57fc0610465) (w 0xa3c1664b018c76 0xccc1a38240859b 0x1c9e39487269607 0x1e92055c29d0155)) (q (w 0x1ca621287391046 0x129c39cc6710b71 0x1fb639587b70fda 0x1f1a582c29f0d19) (w 0x2c1e3c087c78fc6 0x902543c0d5150d 0x1b643464b09853e 0x155c06484aa9617))) (q (q (w 0x1c344394b0d8d3e 0x245a588c877161f 0xeac49e4b138e1a 0x1ab42654b15928a) (w 0x2c66386894c962f 0x2c6e495862f1265 0x23e258bc48d162d 0x14643634b1d8e1a)) (q (w 0x2c8658384cc963f 0xbb450dc6ad1435 0x2c9636f82409647 0x27e2593cb0705a1) (w 0x1f8c3d049f98202 0x1d36397874c8f43 0xe441c7833b06b9 0xeac2534b29838e))))) (q (q (q (q (w 0x2cb605e887e9657 0x2597c1c70715 0x243a390c7230e42 0xb8a391c9070756) (w 0xf32598c2131612 0xa6415f4b33805a 0x2cde188868c966b 0x9023c1c72f0f05)) (q (w 0xa3c15a4b398416 0x1de259dc0c305da 0x2bac11b472f8e5e 0x2bae23d84068ef3) (w 0x10923b2c765046d 0xca412047a98f52 0xd041978240967b 0x2cfe4a58883065f))) (q (q (w 0x2d061d58601080d 0x1dce3b9882b0e89 0xb025a1c9f70f39 0x9541604b458052) (w 0xbdc17888fe968f 0x247417689009693 0x30c15a4b499692 0x202c3cf4b4b8d3e)) (q (w 0x2cb23a4c7490f3f 0x12044214b2d8186 0x18f42e64b4d88f6 0x6fc0da8882969f) (w 0x2826504814096a3 0x25a9ca5d0e89 0x12aa38dc71d0e36 0x134238ec72b0f6e)))) (q (q (q (w 0x1ab40838a0f1426 0x2c9c268472b891a 0x2c963158b248f6f 0x2c9e2558b530279) (w 0x2d2a5aacb530955 0x27e25abc1d703b6 0xd4c16949f98356 0x1b5c37e4b598d5a)) (q (w 0xb4c33582ca96b7 0xb4e38c89328597 0x238a5aec1011149 0x2ec44c4b5f8e32) (w 0x2d8e38c893e96c3 0x107a5b2c7191281 0x19d42684b678772 0x2dae05f814296d3))) (q (q (w 0x1cc6398877b05a1 0xaca03dc07b012d 0x197c3bdc74b155e 0x2db63a48140955f) (w 0x1a325b7c3c70989 0x245a5b8c49b0542 0x149c3634b738e32 0x2dde29486c696eb)) (q (w 0x23b23dbc6ad0f6d 0x28f43ea4b798a42 0x2cf22c6c58d084a 0x1c3c4a14a3d866a) (w 0x295e52b82b2967b 0x1faa5bdc4970981 0x13d43954b7d9062 0x134433885d48e57))))))) (q (q (q (q (q (q (w 0xe2c1408a3c96ff 0x171415f4b81871e 0x1b2c33c867f0dde 0x18f44fa4b838d9e) (w 0x1b5c19c86ef0716 0xe4414389f4970b 0x93c15f4b878716 0x2e2612986ef0d0a)) (q (w 0x102a5c5ca130275 0x157c2554b8d88fe 0x5740af8a80971f 0x1400181309723) (w 0x9bc128828a9727 0x10325cac38f0716 0x2d1459a4b9795f6 0x28ec2554b458532))) (q (q (w 0x278451e4b9993e6 0xcec1204b9b8672 0x2d5409d432b8656 0x2e7634d84ac96ab) (w 0x13425cfca6b114d 0x2e7a2edc5db14aa 0xafa5cfc0f50202 0x2e8611d829b03f6)) (q (w 0x102c3a4c7490275 0x11c02482e49747 0x2e965a18408808f 0x10225d3c6710bb1) (w 0x9c410c4ba9940a 0x139c17282e3008e 0x28ec26840478242 0x1aa41eb84f1143e)))) (q (q (q (w 0xd841954a1f891a 0x1baa5d5c38f0722 0x206c3f74bad8ca6 0x2ebe55c85b88fdf) (w 0x1ff25d8c62d0ddd 0x20c5c847fd9016 0x20404187789767 0x6440c9815d02b6)) (q (w 0x178417040818346 0x1fc25dac3650dfa 0x8c0a947f19016 0x9ac1c7480b82ae) (w 0xcd451e835d176f 0xe44143835c9773 0x22413d4bbb8716 0x28f45dc835d0502))) (q (q (w 0xb02044cbbb066a 0x2b43788bb98d0a 0x2ef625384ad0a92 0x77c3428bb10b7d) (w 0x13422dfc2c50582 0x280c40a4ba7974e 0x9025dfc4cd1763 0xd941704bc186b6)) (q (w 0xe942de4bc38d76 0x8c01282c4978b 0x2f2656584aa978f 0x9c416e8045042d) (w 0x26b41eb898a842f 0x16f45be87be9797 0x16ac1eb83ab09a2 0x2f3605682c496fb))))) (q (q (q (q (w 0xa6c555c26d1555 0xe4416082c5179f 0x2f4e07284c097a3 0x1adc2f786810df9) (w 0x2f5e34482be97ab 0x10325ecc6b70bd5 0x1a241614bdb88fe 0x2f7e24b8bd297bb)) (q (w 0x25f0c26f0df9 0x1cc5c847278e4e 0x2e460d1817702f2 0x2ede1b08bb705c1) (w 0x2f8e49981111175 0x6421b6c37106d9 0x1d5c25684a702e6 0x1f0c418881b0f6a))) (q (q (w 0x13c41d584cf0f7e 0xb820b9c69b091a 0xdc437e875784e6 0xb923dfc6bb0dae) (w 0x1f0e14c874704e2 0xb0a5f2c5ab0bad 0xc0994b47968e 0x1e3c3c64133800a)) (q (w 0x2f9e1b687468f1b 0xf5c5f4c5ab0bb1 0x2f9e35d8be697d7 0x1d1a5f5c6a917d5) (w 0x2bba5f6c3650d76 0x1a325f7c2990f7e 0xd741c74bf1814a 0x2fd602282e097e7)))) (q (q (q (w 0x1fea5fbc4f113e5 0x11fc41947fb9036 0x2fe61378b249037 0x2fee19e832d0481) (w 0x2ff634f80c9171d 0xd2e11c823d0695 0x2ffe5fd826f16b5 0x2e62600c6850df9)) (q (w 0xf5c2654b99891a 0x30161b182de9807 0x105a3adc78f0eb5 0x2bd43c94c0787a2) (w 0x296a3c9c3b7084a 0x24da57ac2990232 0x1bfa604c8bf0222 0x302e592824106de))) (q (q (w 0x2f4434286250ddd 0x2f4619c838b0582 0x1c0638086790e05 0x1c0e45b81111259) (w 0x30364c783ab1395 0x19421fec39f07f9 0xe7c1fd46518c4e 0x16c61d185b087f7)) (q (w 0xf3a1fcc39f07f1 0xe741e443cf873a 0xf2e1ce83ca8793 0x19021e6c39d0799) (w 0x1ad43a346418c4a 0x2cce1ce8b32981f 0x1b2258fc6b3163d 0x146c5ef4c118d6a)))))) (q (q (q (q (q (w 0x27fe06e89fe97bf 0x81231cc61d0c71 0xe541db420583b2 0xf961cb83e4876f) (w 0x7921f1c39707c5 0x187c32441e583ae 0x16b631085ac8c93 0x299a4fec2ed13f9)) (q (w 0x49c54d4a678d26 0x2b4e02f8ad29537 0x2faa59dc69f1675 0x1aa44f44beb8bee) (w 0x27ae35489ea93d3 0x2e3a5acc11116b1 0xd0c5c44b8f8d2e 0x2cc635f8b309713))) (q (q (w 0x2eea5cfc107173d 0xbb45064bbb8396 0x176e35485da941b 0x2225dac6bb1769) (w 0x1aa45be40898396 0x1c96392800096fb 0x27a000c71f0001 0x1cf404f471f8e76)) (q (w 0x27e39f809e8e77 0x8da39ec763046d 0x1db412642378ece 0x9a63b78268849b) (w 0x109239fc7a50849 0x1eac21247638f4e 0x1db63d684248ecf 0x1102212c7af0849)))) (q (q (q (w 0x1ecc220476f8f62 0x14ee3e5853a8883 0x16b23d2c7e90b59 0x203c33b45ad8fce) (w 0x19de40886768f4f 0x1c7a36ac8270da9 0x20ac3b7471f9062 0x14ee415853a8edf)) (q (w 0x1d2a3d3c82b0f4d 0x1f8c3ac474b8fc6 0x1cee3f1873a8eb3 0x1d52220c7e30881) (w 0x1e3c04f47558f1e 0x9363c7824c813f 0x1cfa39ec8230e79 0x208c2d6473f9046))) (q (q (w 0x641280008b5b 0x1cd23b1c8250ec5 0x204c3af47359026 0x1e3e40387948ebf) (w 0x1d9a11bc807046d 0x1f5c3924767900e 0x1db63eb876c8e4b 0x1cda3a7c78b0e9d)) (q (w 0x10bc00747378f16 0xe861d0800e885f 0x3a1cec39d001d 0x25bc007478b9192) (w 0xe4e1c9800e8f2b 0x3a1cfc39f001d 0x10a400743a38746 0x10d621a800e8853))))) (q (q (q (q (w 0x3a3d5c8e7001d 0x255400747ad92ca 0x1ec64ac800e8f5f 0x3a3d9c93b001d) (w 0x25cc00747cb92f6 0x1f8e4ae800e8faf 0x3a3f3c921001d 0x218400747e992d2)) (q (w 0x203e4b0800e900f 0x3a408c905001d 0x221c00748139082 0x360068438801f) (w 0x10e2003c0070871 0x7743d2400b8016 0x16b60ee85ac8873 0x2ffa3d2cb3105bd))) (q (q (w 0x1b04023437f86fe 0x208e14c8ad6808f 0x1eca412c5f716f9 0x1de2413c11d022a) (w 0x7ea148c2930522 0x1de61618b47004a 0x1c005800d12ed 0x4541ce482b93ba)) (q (w 0x4544bb4831823a 0x4441674841823a 0x1afc2f5486186a6 0x1e0c1674887841e) (w 0x239e12d86f09193 0x2a4c15949058c82 0x7bc14e82c29243 0x25561b68a969277)))) (q (q (q (w 0x2566348868f1329 0x257648383d71221 0x2b9c37f827706ed 0x11d43b749618dae) (w 0x18d42b083a900ea 0x15860f682c288eb 0x17fc487476f8532 0x17fc4994965922e)) (q (w 0x18144c149699256 0x13cc4f9496f8bfe 0x17fc4e849738d4a 0x2414376497b8bea) (w 0x260e25e844b120b 0xa4e149815b0e3d 0x2140c88bb30325 0x9445fc40858326))) (q (q (w 0xe2c37f87010323 0x16541b5838f0327 0xda41c7471f8d72 0x2b5e5fd837f1527) (w 0xe2c14082871781 0xd841c74b318722 0x2ece283899e96fb 0xb3a5fccad70715)) (q (w 0xa415f4bff851a 0x9045d0829b1827 0xe441c58b8904da 0x123c5744ba197a2) (w 0x2f42544c158922 0x306623d840c982f 0x50c5a9cb530951 0xb140ef85bc9837)))))))) (q (q (q (q (q (q (q (w 0x12a425380ad0ce2 0x9643204c1d8d36 0x29744fb8c1c983f 0x30862268c1e983b) (w 0x19fc37786f1057e 0x2b3c1594c238cf2 0x2a92567caad14ba 0x2a9637a86f104a6)) (q (w 0x309635985190d95 0x2e82613c6d70dfd 0x3fc5ff4ba18672 0xa412c81fa97ff) (w 0x1bc434282bf0582 0xa041204c298dea 0x3e43904c2b850e 0x11bc23b8424985b))) (q (q (w 0x11de34184e688df 0x30be321857b0df5 0x3e4618c297059d 0x1ae42ca8c269867) (w 0x30de35c8c26986b 0x30e61b2836b1149 0x30ee05980f70279 0x20aa61ec44d0c81)) (q (w 0x30dc2338c3f8b1e 0xb3a620c6b916b6 0x281c25586750cd2 0x4f43a2874314ba) (w 0xdac61b4c4381fe 0x7144414c458b2a 0x113437841c5907e 0x1b5c5388c41188f)))) (q (q (q (w 0x312e1f38a009893 0x1bc422685651055 0x29ba626c6d714e2 0x343d94a6f8ad6) (w 0x234a627c0070016 0x31460eb81dd0b76 0x20da616c1031859 0xb3a629c1cf038e)) (q (w 0x18bc2dc4c5581fe 0xe6c4b1897918af 0x8dc3c44c59872a 0x12fa1acc2ff06b2) (w 0x1ae438247898a2e 0xe641ca84a698b7 0x317e14c82c098bb 0x318624b851709c9))) (q (q (w 0x229a631c373184d 0xe42ec4c658b2a 0x16ec3f8881c8073 0x1a3c35185ab0d8a) (w 0x31a619c8c5e98cf 0x208201bc0370071 0x1b140a080398e9a 0x1bfa636c0ff18d7)) (q (w 0x1b5c1b986b90b2a 0x2544453891d18df 0x31ce2ca88be98e3 0x29c263ac5ab0b71) (w 0xce459a4c778672 0x31ee1b2838898f3 0xda3c4c4970f11 0x22fa63ec6a30b56))))) (q (q (q (q (w 0x165445d4c7f86e6 0x2fa63518be89903 0xe72641c62d0dd9 0x11f42064c85805a) (w 0x3400587ac990f 0x1b043a347ad800e 0x5be0e3816e9913 0xb42627c94b189d)) (q (w 0x11242bb4c8b81fe 0x1ff440e4c8d8982 0x29c2647c6c5103b 0xa341604c91889a) (w 0x3256006839e9927 0x34003800b0fc5 0xd841c44c979356 0x326e04780949933))) (q (q (w 0x1b041f6812d09cd 0x130422483ca993b 0x327e00280d9097e 0x7ee59a8b4503f5) (w 0x2f92650c7831001 0x16544574be58d56 0x125c28c84be9947 0x329e12c8b34994b)) (q (w 0x1bc431685490fd9 0x310a654c6d714e2 0x9dc51e4cab817a 0x72c5dd80891702) (w 0x189c31586fa8113 0x32be34282c2995b 0x1c02658c17d01e1 0xcd451e89f50c9a)))) (q (q (q (w 0x32ae2ab8caa9967 0x16a265ac555126d 0x1a6c6544cb78fba 0x2764044884a9953) (w 0xf9c1f68c949973 0x3400587d6992b 0x3641cf4cbb93b2 0x32fe24b84e8997b)) (q (w 0xf3e55483cf0835 0x330620e8aa90911 0x16c2661c45f0839 0x36426045b18c52) (w 0x304e60982c0998b 0x1c64663c71113c9 0x2c6658c89509993 0x9dc3284ccb9992))) (q (q (w 0x333e61b8ae7199b 0x105a623cc4714e1 0x18e03183bd090a 0x7ea242c49f0741) (w 0x329c37741fb97de 0x7ee36b8bef03f6 0x321a653c0ff1161 0x2f45c74c8780a6)) (q (w 0xea431a85b899a3 0xd4c16746358d2a 0x112c1e54cd381fe 0x101c02783e499ab) (w 0x1eec25343e5881a 0x80c1684cd78fe6 0x1d943928c2d19b3 0x11542ea47658ed2)))))) (q (q (q (q (q (w 0x2014324445588b2 0x81c1b882e088b3 0xe5420389528c93 0x81c1704805872e) (w 0xf7c10185d899b7 0x33762c784e087bf 0xf7a0f2c24703c9 0x30425442478d56)) (q (w 0x1aac3b243df876a 0x337e3488b988ecb 0x178e2f285e30bcd 0x11941fd4ce18d5e) (w 0x14843654ce38bbe 0x15d2673c6b319cb 0x22822bac5790856 0x1f8440f45798b06))) (q (q (w 0x264010807e99d3 0x3d416f4021812e 0x29463578a508133 0x1abc675c6510df9) (w 0x33be13986fc99db 0x132a678c6bb16b5 0x2fe2679ca030af6 0x1baa5fcc3650d76)) (q (w 0x1eec41784af0cde 0x12be2dc87f30fe2 0x23e2417c6b10d95 0xb242ec4cf58c0a) (w 0x132c266867119ef 0x23e267cca030fee 0x33f64788cfb8bfe 0x23ec67fc71311f1)))) (q (q (q (w 0x340e67f88ee9a03 0x1942682cb1d11f9 0x1741d045df8bbe 0x139423183fa9a0f) (w 0x19141ea85d49a13 0x34365688d009a17 0x120c04a4d0f91de 0x54c01e81588907)) (q (w 0x27a461785d49a23 0x1e441db4d1387ae 0x340c47d4d158e36 0x23e268bcd0f0a52) (w 0xcfc43e4d198bf2 0x7341b2838a9a37 0x149c6804d1d867e 0x16a40cf8bf89a03))) (q (q (w 0x51c3a34d1f91ee 0x15ec6134d2198d2 0x2c3452e87dd1a3e 0x23b42468d2111be) (w 0x340c47d85210d6a 0xd9468088eb0aae 0x343c2768d1d10fa 0x23bc68b88e908f6)) (q (w 0x347e38688fc9a03 0xe1a680c8ef1a02 0x340447c4d218676 0x348e38988fa9a03) (w 0x12c2692c8ef0d5e 0x7241b58d250326 0x23bc47685831142 0x348a0c9c8f90af6))))) (q (q (q (q (w 0x23bc47c81930a42 0xce468241939a1e 0x4445cc4d2391de 0x2c7456b88fc9a4b) (w 0xbbc47d88f70d5e 0x23844778d2311be 0x3245cc4ad79a02 0x23ac088869f0aae)) (q (w 0x23ec290852711da 0x343c27688ef05de 0x21f40c98d0111c2 0x348e0e488a1039a) (w 0x23b4475811117ed 0x33fc47d85210a4e 0x1ab45bc88fa97ef 0x280c5fb4b798d4e))) (q (q (w 0x23f42ac85a90fb6 0x11f469188df0672 0x72443e88391142 0x2b5c0cf81cd03a2) (w 0x345c47484ed11de 0x34044708b790326 0x53416241939a1e 0x1b5c3778b850b8a)) (q (w 0x129c55c85be9073 0x2e8434d83ab029a 0x12342f8883911e2 0x1abc47688eb0d92) (w 0x340c47d85210a4e 0x23bc47b8b1d11fa 0x345c4748d0f09da 0x172466a45bf8326)))) (q (q (q (w 0x1a2c37984c3005a 0xae416282c10d0a 0x21f241cc2a711d6 0x20e4342855713fe) (w 0xe4241cc5490de2 0xb14160838b179e 0x155443e82b9039a 0x16fc41c88fd0ab2)) (q (w 0x345c47788f7054e 0x2c7447742b98326 0x20e61298a708b7f 0x9b41af88f70482) (w 0x16fc47e838b0722 0x64c15c88df1a46 0x343c68088e116f2 0xae638c88f88327))) (q (q (w 0x64e0c988e311de 0x2caa4ffc2ad0b79 0x27a451d8ad78d36 0x181c2d785ca9657) (w 0x1d5e13b875696f3 0x27ca5e7c49709cd 0x14744744bf78d52 0x1ad45fa8c0e9a03)) (q (w 0x2fbc3784bf58532 0x119c3284d0f8dae 0x309c3df85e11a2f 0x2f0c35d836516b6) (w 0x23ec6088d051a47 0x74a693ccff0532 0xdfc03f8d29812a 0x104c51b833d067e))))))) (q (q (q (q (q (q (w 0x10c01e842b0a7a 0x13640988b930b32 0x17843284043832e 0x10c16f837f84e6) (w 0x119c3648d230542 0x2d6c5fc86cb184e 0x237c17c88fb1a0a 0x23dc1b286bb1a4e)) (q (w 0xae4471819310ae 0x94c615828a8087 0x23dc5ad838904de 0x2f1c2098c9a9a47) (w 0x74c07884310006 0x2e8425c817d0ae6 0x18f45c4825d058a 0xda41b589f504b2))) (q (q (w 0x23dc14d829d1a46 0x3c652083390326 0xafc209c5c5183d 0xce45388c4701e2) (w 0x23e438688fd0dae 0x3c635786c91a1a 0x237a5c4c3ab182d 0xbd417688fb01e2)) (q (w 0x64c42b804311c2 0x2f0a021c2b911c6 0x3c6109864d1802 0x64e19f856f146d) (w 0xb8405080450f55 0x16bc2f1421385c6 0x1b222f1c6b10c0e 0x305e3588c018c0e)))) (q (q (q (w 0x175260fc2530711 0xe4264dc4cd14aa 0x315a686c1cf1856 0x133262bc5ab0d2a) (w 0x1e843e3840b026e 0x348e52a85d8826f 0x12f2693c4270ae5 0x9bc1954d2b892e)) (q (w 0x71c1b5838b0e02 0x1abc6134d2d9652 0xae615c88e29a5f 0x1c0437f87571649) (w 0x14745254d3186da 0x34ce1d58aba9497 0x2f6a69aca4111f9 0x1fdc5bf4bdb80a6))) (q (q (w 0x2ebc2564b7f9406 0x34e634286fe9a6f 0x23ba5c6c0531719 0x142c5c440438086) (w 0x140c1d584a89713 0x16ac2f985ba9a77 0x65c0cc817e9a7b 0x14cc29b84aa82ff)) (q (w 0x14de08384d08333 0x2f061c48c991781 0xe441c5830f1555 0x32665038814861f) (w 0x12fa69fc5af0d19 0x4f26a0c4bd0056 0x155c2838b5396a6 0x1b226a1c0bd036a))))) (q (q (q (q (w 0x1a5c62e4d458c1a 0xa746424d478aaa 0x4f2642c2c50582 0x6fc09e4d498176) (w 0x17c43644d4b85e2 0x2f42ab84a89a9b 0x2ac655882b29a9f 0x1a4c28280c9161a)) (q (w 0x354e38989709aa3 0x2a3e3978a8f13f9 0x355607483c10989 0x288a6abcd5312bd) (w 0x1792511c399072e 0x179635b864b07d2 0x31726acc1ef0589 0x1a9c2798a231476))) (q (q (w 0xc3c1624a238d22 0x356e06482b2861f 0x35760e681c902d5 0x1bd26afc6bd09cd) (w 0x1bc0aa4d61867e 0x29b635e8a6c9ac7 0x13026b2c33f0de1 0x15bc3794d67877e)) (q (w 0x1b5c19e86ee8de7 0x23243e44d698c7a 0x35ae03e802e9193 0x13026b6c72f0fe9) (w 0x118c2734d6f8cfa 0x11945734d7189ca 0x35d617682ce9ae7 0x1b2a6bbc28f01fe)))) (q (q (q (w 0x141c6a74d798a4e 0x12fc22484c09a9f 0x323664684be9af7 0x28026bec61711c9) (w 0x17ec4b84d7f87e2 0x258c34a8c589b03 0x36166be89529b07 0x2baa6c3c61311c9)) (q (w 0x36261ca83970a06 0x240c44283451779 0x142c25680c3017a 0x185c4a983950732) (w 0x1ee430989630d36 0x2214672885e910b 0x36244af48858d66 0x254c2f888850f3e))) (q (q (w 0x1b22442c9710c2e 0x36244b849038d66 0x339602284e6977b 0xe6434f80c30959) (w 0x2d0c62c4d8b872a 0xe5c4b18601080e 0x333437f4c59872a 0x363e3578d8d8df6)) (q (w 0x1b326c8c5f10d9d 0x16c11846cd8a52 0x125c28b8a6e9b27 0x365e1f984ea9b2b) (w 0x125c28d80df154d 0x366634186f0954f 0xfbc2d7821117b1 0x366e19f8a3697b3)))))) (q (q (q (q (q (w 0x1b126cec28f0565 0x359a6cfc69109e6 0x16bc2e74da18936 0x112c22486ec9b47) (w 0x117c23087009b4b 0x36a6037841c9b4f 0x111c25e86830dd9 0x34c1c944438886)) (q (w 0x360e6c189789b57 0x255c27b8c2512b5 0xffc23d8d89100a 0x36143cf85f112be) (w 0x1acc28e86ca9b0b 0x221461289569b5b 0x20143ce89f71b06 0x17c4673885f0a22))) (q (q (w 0x257c6be895308f6 0x344a442c8e50c26 0x27dc3fb8d830dae 0x20143ce879b0d5e) (w 0x1aac442895b09ee 0x2394306861312ce 0x1f146be895308f6 0xe6c1cc85f11b0a)) (q (w 0x2216561895f123e 0x27a42fd8a051009 0xe644a9847b09ee 0x29b624f8a6c923f) (w 0xb0a6bec0e31b55 0x25c225dc5cf0976 0x355c4ba4885910a 0x1382442c8851b07)))) (q (q (q (w 0x15dc218853d07f6 0x3740c04d859af6 0x146c54a4dab839a 0xefc6954a9581ca) (w 0x36be24e84e49a57 0x36826d8c20f045d 0x1740ab4da181a6 0x355c332897480bb)) (q (w 0x2a144424db3910a 0x360c6c38db29b6b 0x16bc0f885ce9b67 0x247c2f8896711ca) (w 0x255c2c189711b12 0x14a4293895f12a6 0x1f143cf8d5712ea 0x13b41cc839709a2))) (q (q (w 0x4844ad8db301ea 0x22a408e81150726 0x259a1c9c8850232 0x1aa44ba8db79802) (w 0x256c1c986a10d4a 0x36da1c9c8850242 0x36cc290895b0d52 0x30026dbcd830d42)) (q (w 0x30066c188850d7e 0x34e61b98d3914b5 0x1fdc52c81ff0bb1 0x36242c1879b1152) (w 0x255c6c08971123e 0x149c4af895b12a6 0x355c4ba85210a52 0xe4c6db8c0112ce))))) (q (q (q (q (w 0x22141cd83971b66 0x15243168a1c8727 0x29744fb8ad70b72 0x362423d879d18b2) (w 0xe6c1ca83990c02 0x247e27789630d36 0x254c4b1c5291b69 0x149c6da4c01923e)) (q (w 0xe4e1c98c0112ae 0xe4e1c9871312e9 0x30062dc85491905 0x28e2641c2a90f4d) (w 0xe4c4b84d578a52 0x36ce1b282de8727 0x22146dac6c10d95 0x256c6a989750a42))) (q (q (w 0xb921c9c95f0726 0xac0aa4d53841e 0x35f40aa4db7804e 0x125c2738c9d0822) (w 0x255c4a986c10242 0x13e4282850f12b6 0x13b41c9888512be 0x1ad427686ca9afb)) (q (w 0x35f64428d7d12ea 0x22146c186b51af1 0x36ee14682b29b73 0x29c26deca030995) (w 0x2ef44af4c1f983e 0x254c6dc89570f42 0x255c48f89709b7f 0x344a48fc9531b72)))) (q (q (q (w 0x181c4b38d138d52 0x351c4bc86d70d92 0x25c46c4879d14ba 0x35f41cd8399123e) (w 0x221435a8db912ae 0x257c6df87ff12a6 0x36e45de8956923f 0x247c3e2879f12be)) (q (w 0x361c363491f92a6 0x4842908db7079a 0x36e41c9891f12b6 0x247e4b188850d6a) (w 0x36c447249579b22 0xf34599802712c7 0x259c2f88393110a 0x255c29489531b02))) (q (q (w 0x258a1e6cdb9123e 0x17c44428027005a 0xa7c13b8240804f 0x83c0f582e505be) (w 0x1734472888512da 0x9c41883c90896 0x259c1e685e30b5e 0x255c29489531b02)) (q (w 0x221435a891f0be2 0x9e6c18db90726 0xe4e0f780d10585 0x2d6a1e6c06f02ad) (w 0x30c50745e38c86 0x254e50b82d0923f 0x2c003800d0f61 0xfdc24249579336))))))))) (q (q (q (q (q (q (q (q (w 0x121635e84e309ca 0x7bc4b1c29b057d 0x25e613f8a7692cf 0x2dda53bc6bf05c1) (w 0x1041fe4b338d62 0x2dde20a841f08ca 0x7e2582c6bf1609 0xd144414bbd805a)) (q (w 0x176413282049a8f 0x16bc4434d7d8baa 0x342e2fd8d0a9b03 0x1c9a0d7c1bf035d) (w 0x201a05bc0b70196 0x21c4003800b001a 0x126c06c80aa900f 0x17f430289d08157))) (q (q (w 0x33c61b68cf09b07 0x361e17c86930d89 0x41c3568a17059d 0x9026c4ca03140e) (w 0x1bc4376825b060e 0x2c0c5b089169b23 0x26725b0c9d915de 0x2ec06188990ade)) (q (w 0xb140be83909b63 0x27640038cba9b73 0x36fe0d08d489977 0x3372148c2910565) (w 0x56266ec6b9093a 0x36026e0c06f0a4a 0x11ac3284d818c12 0x1a145db4dc384f2)))) (q (q (q (w 0xb4401d84d09b8b 0x208440a87831406 0x184c4604dc78226 0xe43624dc991a6) (w 0x12344124039827a 0x2fac52a84cc904b 0x15245cc4dcb87ae 0x185c4604dcd815a)) (q (w 0xb04050878a9b9f 0xb841038aef168a 0xa6446b8c0f17ea 0x372c46a4dd18d6a) (w 0x76430b860d1196 0xdb40f381fa9ba7 0x235c1b88aef057e 0xc445f84dd58532))) (q (q (w 0x83c120878b0b62 0xa6446b81e7041a 0x7bc46043118d6a 0xdc457782bf1baa) (w 0x23025f8c29911ae 0xdb25f8cbf11ba2 0x2fd446b8dd183ce 0x237438788d89bab)) (q (w 0x1e2a6eccbf11baf 0xb0415f80a11baa 0x336a6eac299168a 0x375451e8ddb86c2) (w 0x235c6ec88c71182 0x231a6eac6b50532 0x1f0c46b8a3d1bae 0x2fc635a8dd517e2))))) (q (q (q (q (w 0xafc46081ef0621 0xb945f88b450582 0xa646ea8c0f0f86 0x48427343118d6a) (w 0x1586076856097e3 0x236a607c517197d 0x16f265fc3110e16 0x7740eb8dd58756)) (q (w 0x88451e83889baf 0xd945e188c1040e 0xa6446b8cbf118e 0x79c1128bc0997f) (w 0x237446b833918f2 0x2362112c8c1197e 0x231c18888db0e2a 0x3843b74225844a))) (q (q (w 0x47408a878a9783 0x376638588c6997f 0x237265fcbc1197d 0x2f9a6ecca3d1bb2) (w 0x32fc46b8af703ce 0x344070878a95ef 0x32fc172820d15ee 0x2cda57bc2990d76)) (q (w 0x79c0f782410b62 0xc1c15f4b3791ae 0xd0c6ec4cbf8532 0x2cdc65f8241057e) (w 0x1d1c3e188d7014a 0x236c14c82e5041e 0x9446094b378622 0x8c1198cbf0482)))) (q (q (q (w 0x83459b878b03da 0x235c17287c30e8e 0x8ba59bc2250532 0x8ba65fc1ed0046) (w 0x32fc3c5803d1ba2 0x28411288d705ba 0xb7638588dc844b 0x6cc01c85f911b1)) (q (w 0x236265fc6a305f6 0x231c63c88dd0e0e 0x21ec348850d197e 0x15840f680e7119a) (w 0x114107878b11aa 0x3d4050822505c2 0xc4446d8299166e 0x1aec0568af710aa))) (q (q (w 0x1e2e1b08abe844b 0x236c46b8aef05b9 0x29c09842dd8622 0xb741604311841a) (w 0x1aec32482250532 0x28f416042dd8532 0x231c112829911ae 0x81c5e1422585ba)) (q (w 0xa6416e88c7044a 0xb7629284e8844b 0x1bba112c2251181 0x17c456146498c82) (w 0x1e0c1a682d491af 0x15ec5f588011a5e 0x1b243068dd311aa 0x2bde0ed81d90d5e)))))) (q (q (q (q (q (w 0x19ec33f84bb0a59 0x184c0f786c90d9e 0x131c0838af711a6 0xffc09a8225118a) (w 0xb5225dc8d10a22 0x16541a6889f01fe 0x190c36b86fb0dfa 0x1fac3c187f70bae)) (q (w 0x235434d8dd70fea 0x2334309860d11a6 0x233c3598c250d92 0x7740ed81d90976) (w 0x2b0a25dc225118a 0x12ec465889f8c2e 0x183446a44bb91ae 0x235e35086ab0d92))) (q (q (w 0x2334026852714fd 0x1ffc3d08b410816 0x2fac1eb847b01ea 0x235446c84f715ee) (w 0x184c30688cb11a6 0x23440ec85f10c2e 0x12ec42a8ce7119e 0x2b0c11288c511ae)) (q (w 0x7d60fa8b4e844b 0x230225dc1c90715 0x1c4c46c4225844a 0x125c28b8d6691af) (w 0x2bde33184ce94ff 0x236a59bc6b716b5 0x23441128cbf91ae 0x359e0f3822a844b)))) (q (q (q (w 0x3746321857b0e01 0x23726e9c44b0791 0x236446882250e1a 0x376635b86fe844b) (w 0x50a6eec32912cd 0x149c5684ddf8362 0x378e29186ce9bc3 0x232a6f2c1e90465)) (q (w 0x1c344684dcf9b9e 0xbbc3624de791b2 0x23426f5c4f31bd3 0x97432048d791ae) (w 0x1bc2954ded88a2 0x236a6f7c15302a2 0x375c46948d791ae 0xcfc43d48db9196))) (q (q (w 0x12b42a480c90de2 0xeac3f987bb15ae 0x894461869f1bae 0x235c36b85f11b92) (w 0x373c6f388dd091a 0x372646b8ac311ae 0x13c44658a391181 0x23626e7c8d709da)) (q (w 0x373c6e488c70e32 0x1a0c2614dc991a2 0x21ec2b786f31b9f 0x37246bc88cc8de7) (w 0xe94379487b8d6a 0x2b405d83170c5a 0xad41588c510b7a 0x20043fc872f13ee))))) (q (q (q (q (w 0x234c46a869d17d6 0x185c309860d1196 0x7740eb81db03b2 0x372446682251186) (w 0x2b0c2f88de711ba 0x21ec42a88c10de7 0x15ec61c8d2e98a3 0x1ffc3e3813713f6)) (q (w 0x234423d83d717d6 0x232c46988d911aa 0x185c309860d09da 0xbdc46388c10d96) (w 0x1ad443d885518a2 0x89446181d9058e 0x2b0c2f88de711ba 0xbb46f08854826f))) (q (q (w 0x35e23ffc2251186 0x16f405683a51ade 0x1fe439789f7056a 0x1a745f585271002) (w 0x232c46988d510aa 0x185c309860d0de6 0x7740eb81db03b2 0x1ffc2f882251186)) (q (w 0x23345618137118a 0x234465f88c11b92 0x75e1b28b5a826f 0x175c32181db8d76) (w 0x19020ecc1dd03b2 0x309446741dd84a6 0x185c46d46f3826e 0x233434f85f10c26)))) (q (q (q (w 0x1ffe11288c30de6 0x21ee09b8903119d 0x23043ba87f10ffe 0x230c17b8b5691a3) (w 0x234437988cd044a 0x4dc67388ce91b3 0x233e46c8855026f 0x19a40ec8de711b9)) (q (w 0x1eec28583ab095a 0x234c46588d50fee 0x185c30687eb0fe6 0x230446287ff0c26) (w 0x21540618b5705da 0x17c446788c7026e 0x230c37988cd0d3e 0x4de43d88d1044a))) (q (q (w 0x235a0ecc11714d9 0x9c42f4137826e 0x8961cd8438804f 0x9a1cdc39b0b59) (w 0x145c69544399b16 0x1bce2928da08b5b 0x2fa20ecc51f03b1 0x17d463e47ff8bea)) (q (w 0x217e3528d9e90ab 0x110a43dc6b11495 0x1abc37f4443888a 0x230e3588d3e9183) (w 0x2cca462c3371b55 0x2d414948c78c16 0x218635688608527 0x334a465c5f518cd))))))) (q (q (q (q (q (q (w 0x144464348cd85e2 0x234636b8c46919f 0x247a29bc6ad0a6d 0x13c441248d385da) (w 0x235634f8ace904b 0x333a3f6c69b0fd9 0x1a9466f48d78d72 0x3c635f80f091b3)) (q (w 0x36e246dc6a916fd 0x1ab46e348dd866e 0x247e3558cf89207 0x254a525c6bb1a61) (w 0x19ec2f649538d5a 0xa741c945e98bd2 0x17b624d8c9e8727 0x2362412c69b1049))) (q (q (w 0xdc407848d989e6 0x106c01583ce81e3 0x23ec02f89768837 0x2b3e0f38c7894db) (w 0x2cce00180091961 0x2d5e2a585530849 0x3ac1a28bb91545 0x320c2564b7f8ade)) (q (w 0x1bd46f681849773 0x361c17c892097d3 0x78c15a49218d26 0x319e09b8d1498a3) (w 0x2a8a63ec6790d91 0x1bd2641c6d90ad2 0x280c4a94c878896 0x3ec2684953940e)))) (q (q (q (w 0x1aa41eb84ff092a 0xad46b685bc993f 0x1aec6314cb18d3a 0x4f450989f298c7) (w 0x209e07088269427 0x35ec01685c70795 0xe82016c0e517a6 0x1a2c012877900b6)) (q (w 0x1a9435489d28b8f 0x2f4e1eb85d48ef3 0x41c09f4cbf8b56 0x1b5c6ec4ccf85ea) (w 0x1eb64e287ac99a7 0x337e36b86bb0d19 0x21dc49b8af5117d 0x8341174cf99236))) (q (q (w 0x32641674d1580b6 0x3ca695c0ff0d8a 0x2ba2698c0090006 0x2fdc26580fb07ba) (w 0x1f542c54ae9826e 0xf5c26847d58ec6 0x18c42dc4d3f8d52 0x19c433183a91adb)) (q (w 0x32f60768cbc9adf 0x32f4261840f097d 0x1ae424e84ea881f 0x1c6c3a080cc9b17) (w 0x3440a940cd826e 0x2ec442f4741822e 0x36124b9c9731b3f 0x4cc1148a3d0416))))) (q (q (q (q (w 0x32340e48385086e 0xc0ac8d4102aa 0xce414c867f00ca 0x3940f682c5066e) (w 0x36162b0868b05ba 0x12dc017844f00f9 0x1f61058618805f 0x1f451e86270df9)) (q (w 0x8cc01784c3078e 0x7441c083850452 0xcd4342867f00ca 0x3940f682c5066e) (w 0x149c2b0868b05ba 0x25e41398228805f 0x1bf203ec627147a 0xa6c03e86850cfe))) (q (q (w 0x158414c813306d6 0xbc0a881ed058a 0x3940328d850a36 0x1f62bb84c2805f) (w 0xb762148435073a 0x27922b0c3cb0985 0x1c4c4ec4d858e26 0x1c344f34da193ba)) (q (w 0x262a6dcc9e31b57 0x25be4b789c70c06 0x36e46c2c7091b09 0x18626e3c3390a4e) (w 0xe1411482330422 0xa7416e805b02a2 0xbc07282c30d16 0xcdc19c85270a4a)))) (q (q (q (w 0x10ac29e85609b93 0x15042b04dd78b32 0x126c055816d0856 0x3942e382dc8157) (w 0x1f61e5807c82db 0x249a2a0c64d0bd1 0x26ba2b0c6a50d4e 0x15862b089350d5a)) (q (w 0x79c11f827f1539 0x9022e3c0e5058a 0xa6c29385c71b42 0x371c16281e70582) (w 0x10c403e45c781ca 0x290c266407d884e 0x27d22f4c3d70b52 0x79c4bc83891372))) (q (q (w 0x39416082c50536 0x16626d0c5c71372 0x1bf437f84990c9e 0x32cc30c4dc78d1a) (w 0x1f603e8dd69967 0x1f434186871b8d 0x28f419b83391966 0x1f435b861880fb)) (q (w 0xaec40782091b26 0xbc0728dc90156 0xcdc293851b0a4a 0x26e41948979147a) (w 0x5246d083810b8e 0x2ae104822880fb 0x1f41c981ef101e 0x25e451e802f029e)))))) (q (q (q (q (q (w 0x171c4dc8da10652 0x1f44fa838e80fb 0x36841948979066a 0xb7a03ec5c71372) (w 0xaee1b082070292 0x2fca3ffc81d0ffd 0x7241948979066a 0x171c4dc8da100fa)) (q (w 0x203c1c985ec80fb 0x171e0728d111b82 0x26f440ec7071375 0x17b419c8a39137e) (w 0x39414e83930582 0x20744df439380fa 0x2a72659c33917e7 0xa6c0f38a9d92f2))) (q (q (w 0x26e465982c1058a 0xb26d0c0e51967 0x8a46bc8a390cfa 0xb26e0c3850462) (w 0x19fc34588230d9a 0x26f46e082c1058a 0x55408f80451b42 0x7241c9880f00b6)) (q (w 0xbc07289b90b8e 0x277454e402d80fa 0x35ec26083cb0d9a 0x19fc345829b03ce) (w 0x3946ac82c1058a 0xf2e38689e28727 0x89c0ac8dc11b71 0xe4c19c80e5043e)))) (q (q (q (w 0x171e017807d005a 0xbc1188d9302d9 0x5b60f783370672 0x88e1c2822302b1) (w 0x8c40b6806f0bd9 0x39403e822303de 0x10c41fe8cc082db 0x17b408b820b191a)) (q (w 0x27744bb82410936 0x5540e880450d9e 0x171c0b6821d02b2 0xce419a80e503de) (w 0x1f41c983370652 0x2ac120416d805e 0xb7421b805b12f2 0x2ae345829d191a))) (q (q (w 0xca419b816d0586 0x3941c983350672 0x2aa0b6c07d005e 0xcd419c8329066e) (w 0xbc07282c50586 0x10dc54e40ab80fa 0x73414d81e7191a 0x1a2c260839d1a22)) (q (w 0xbc160829d00fa 0x190437780e50156 0xb04342868b1af6 0x79c0f7807d01ca) (w 0x3614016402f8156 0xb6017816d0672 0xbe41b81b710f1 0xbc0d281ad1069))))) (q (q (q (q (w 0x120423e898a805f 0xf402084e280fb 0x5b63cc83e28157 0x4f401a80c10e4e) (w 0x6de09b8c3b0282 0x406083b30959 0xec1f187970ec6 0x6dc0c782cb1866)) (q (w 0x1d3452e8a030a6e 0x205c40a85870f06 0x123442f89731042 0x4dc17a81010d22) (w 0x20609b8080836f 0x1c6a10ec1371721 0x4dc0004223826e 0xb7609b8c148003))) (q (q (w 0x1c821c9c1370e4d 0x4dc39243b3826e 0x171e09b876887c7 0x1daa042c1370109) (w 0x4dc39e45ed826e 0x8de09b82368e37 0xd62390c1371501 0x4dc6164359826e)) (q (w 0x1c9e09b87648e4b 0x2da148c1370521 0x14f42cc40b7826e 0x21d428d89ae826f) (w 0x146429388668e7b 0x1484432473d8e7a 0xf8c2e347659322 0xf8c3b082048ed3)))) (q (q (q (w 0x1d9204ec09d006e 0x179a3b2c6c30e7a 0x1dae2d7820f0c12 0x213a3cbc1ff0451) (w 0x1cca411c98f08fa 0x2b9a111c0550446 0x147433247338d5e 0x16ac69946658c2e)) (q (w 0x1ab40838a129503 0x1c005880e953b 0x10925c8c9b9001a 0xf4c2034c158726) (w 0x119c4034c2d88da 0x11345ad8c270a7a 0x330619c8a711482 0x21a4699c71310e5))) (q (q (w 0x1abc6d0c8751af7 0x1c4c4344cc19982 0x12e42b94dc190ea 0x14f46e3c8dd058a) (w 0x21d43578ae70d96 0x94c520844d1af6 0x21c466089f504b2 0x1b2a6bdc33914e2)) (q (w 0x36846e3c3391b8e 0x9641298a41089a 0x21c44fa833914e2 0x36866608d7b0dee) (w 0x13bc34d8bcd1731 0x159443488650b06 0x152435681111b42 0x9641b2885b1482)))))))) (q (q (q (q (q (q (q (w 0xdac429833914e2 0x33044fa8d6910d6 0x338c6c54bcd90e2 0xb1414e8b33025e) (w 0x30946d68391057e 0x29042268ac31b8e 0x219c6e0833914e2 0x35ec37b86f9179a)) (q (w 0xce4538825304b2 0x27d4439836506d6 0x321a097c8711982 0x1a9c6f446f78892) (w 0x8c4012822a8df3 0x321e34286ec979b 0x206e439881b10c5 0x330606180bb1115))) (q (q (w 0x27ca5d2cba50b71 0x8f41a44ce389ea 0x15f43d44d7b8472 0x81c5844da18b02) (w 0x1ad416f82e31613 0xb7c58489549b83 0x371e1b687049613 0x372634f831f1ab5)) (q (w 0x375e38a870712a1 0x354a6f3c3a71829 0x14942624d538d7e 0x23da262c3c101c6) (w 0x37a635886c90c1a 0x1ab41768107059d 0x18ac3774df1851e 0x1afc3b54df38c4a)))) (q (q (q (w 0xfe602083f88ed7 0x10cc656836b0b31 0x18bc2574cad886e 0x12be34f83250abe) (w 0x2b0a6fac7131721 0x1d3409f4df78c26 0x37ee35786fc9bf3 0x8fc4f08b9b1be5)) (q (w 0x2e6e3a58dbe847f 0x10dc219842d1be9 0x10b429185728867 0xf5c2034dfd886e) (w 0x5b61c9816c9bff 0x380616886750a6d 0x380e312862b0dd9 0x2ef62e68bbd0b95))) (q (q (w 0x552702c10b099d 0x1ea2703c11701a6 0xecc066854f0aba 0x153e3068af8819b) (w 0xb825e2cbc50985 0x9242dd4e098532 0x380c4f04249848a 0xf840898ba69c07)) (q (w 0x15242aa8e02974f 0x382e09082de9c07 0x3392706c67f057d 0x191c3904ce58092) (w 0x28165028b409c1f 0x35f4708c3e30ec1 0x266c6bc88709c27 0x15ca70ac0c90176))))) (q (q (q (q (w 0x385e21b842d1af2 0x13c02881071c25 0x1d2c64f8143027a 0x1dc43bb8a030fee) (w 0x1aa41eb828d0566 0x309425989ab0d1a 0x10b431581b50ae6 0x17c44b68629086e)) (q (w 0x13b444b8e151586 0x385c4388dfd1312 0x273c2d5869d0d96 0x245418b89b91bd2) (w 0x1bb46f9833f0672 0x23da314c62b0c4a 0x2b0c31489c50c26 0x1fdc68946298d5e))) (q (q (w 0x123456b87b51406 0x26ac4cd89891c06 0x18ac6738d790a52 0x13b42d58ac30be2) (w 0x32b46fd48978d96 0x2762313c6270c56 0x26e431489e10e1a 0x273c35788968c53)) (q (w 0x2b0c30989c51bd2 0x24c435a8626912f 0x24542b982ed184a 0x8fc6f986ed067e) (w 0x10dc216862b13c2 0x21c438686290c4a 0x23dc4dc89d9112e 0x252c38c89b8847f)))) (q (q (q (w 0x235211fc9d9047e 0x10b628582f70186 0x10de2dc8b43080d 0x1d0a312c0df02a5) (w 0x15c0ab462791b6 0x18a618b82b280af 0x16e207cc0f90279 0x23520f2c5bd03ca)) (q (w 0xe4a315c0c30756 0x1bf2438c0fb020a 0x10cc4ee48978d72 0x380211fc9d9047e) (w 0x10ce08380350066 0x58a46ac03b0725 0x80c5d341638606 0x98c13385d68607))) (q (q (w 0x23de28f8d6284cf 0xf3248ac1df0451 0x73431243cd8a3e 0x24c61d58c1c8c4b) (w 0x1a940d481010071 0xe4c1f084d09297 0x1f442b1487190e2 0x108c2b147678ece)) (q (w 0x25b638a89ba8847 0xec425349898e2e 0xce46a3499b884a 0x22045f688829357) (w 0x271619c8c289373 0x6c40d381630e75 0xe4c02a8c33052e 0x10cc212874f0e6e)))))) (q (q (q (q (q (w 0x66421e83ab076a 0x12ac2568a0f199e 0x123429b845b0d22 0x1a940838ce309e6) (w 0x273e1b58cd28e6f 0x24da4ecc1c71165 0x10043c949dd9482 0x134409f845b002e)) (q (w 0x12b421e8ce30332 0x1e1a00bc48d0956 0xaba11bc327046e 0x2f9a193c31d03c2) (w 0x8fc4a8891d1492 0x1e1e06e8abc8803 0x27861d683d31829 0x254444187871239))) (q (q (w 0x2926180880c8f0f 0x2d0e42c812f10ed 0x21725d3c36505c5 0x2fb449b47878f0e) (w 0xd6c1b082409853 0x2b32619c23f05c6 0x18844064c9f8532 0x1e1c4804cad8c46)) (q (w 0x333e35d8ba68f0f 0x1cfc3c783d3076d 0x10f42b187cd0fa2 0xf5c3b682248ac7) (w 0xf741cd422587a6 0x8941db87930f22 0x10f42b186e5101a 0x220419f891c844b)))) (q (q (q (w 0xede11f8cf08737 0x1ea21b6c23f06d9 0x24721e9c55b0a9a 0x108a2b1c901193e) (w 0x10f463344218842 0x1b52211c4ab095a 0x28da180c5350602 0x14d611f887717f6)) (q (w 0x1b564868a41137d 0x278239fc9b910fd 0x22ca1d3c3a707b2 0x309a3b6c92918c6) (w 0x25143c7c6bb06ca 0x42c39d47919256 0x1aec1b286fe8e77 0x1f3608e880e8f27))) (q (q (w 0x16042c4876d137d 0x1e3c48047d18af6 0x1a042e549b991fe 0x217457a88a693c3) (w 0x30c60858c3095eb 0x7600e83a702d9 0x27d20b6c63d03f1 0x8fc12041f9847e)) (q (w 0xd7611f835c8483 0x1e924fac23f153d 0x8fc59447a5847e 0x2c0e11f8b02953f) (w 0x28f2197c23f065d 0x8fc1954a3d847e 0x2ca611f8b848657 0x2aaa5c2c23f1755))))) (q (q (q (q (w 0x8fc5dd4aab847e 0x2eee11f8bfa9757 0x302a577c23f15dd 0x8fc5f74bfb847e) (w 0x2f9e11f8be697df 0x25525c0c23f1701 0x8fc0034955847e 0x2e8611f8ba0800f)) (q (w 0x2e1a598c23f1661 0x8fc5524b87847e 0x302e11f8c2a954b 0x32005c23f0015) (w 0x8fc044400d847e 0x7ee11f81fa8113 0x2fe2615c23f1a1d 0x8fc64a4bf9847e))) (q (q (w 0x292e11f8a4a992b 0x34b2187c23f061d 0x8fc6864c9f847e 0x33c611f8d9099a7) (w 0x37024bcc23f12f1 0x8fc6e34d0d847e 0x2ce611f8b389a1f 0x244211fc23f1611)) (q (w 0x273e4518901139e 0x277a14ac2951491 0xa645354a498e12 0x4543e64a6b914e) (w 0x344e51e82c49613 0x21a257acaf51239 0x7344474d2d947e 0x358e00388109a8f)))) (q (q (q (w 0x343a6c8c12705bd 0x3741614dc18eae 0x2434494888f0532 0x273c48d4dc790d2) (w 0x1b5636a89429bd3 0x1eca4dcc9b91235 0x343f34df381a2 0x1d5c5774dfd800e)) (q (w 0x1b5c5a382c11a1e 0x1bfa700c2990d76 0x28da701c6bb06da 0x2c3f44e13868a) (w 0x24123f4c007001a 0x21c42124e15888e 0x129c62e80b30762 0x1a4424683df0956))) (q (q (w 0x22621efc4f30d4a 0x20d2438c94d038e 0x7160e281cb038e 0x2fca62ec707137d) (w 0xca44bc4e179b0a 0xdac1c7838b1c33 0x34b642e88531a5a 0x6da70dc70710e5)) (q (w 0x29745018ad707be 0xbd442f8817102a 0x13cc352848d1446 0x288e6eb894c836f) (w 0x228a6ebc6df12f1 0x361a70ecb2d193e 0x21745e4c0c31792 0xcaa70fc6911202))))))) (q (q (q (q (q (q (w 0xe3c1c58e2184fe 0x30c4864e2386ca 0x389e38489e49c4b 0xdac2588e190975) (w 0xbbc48144bb9176 0x1aec5fd4e19851e 0x9fc14188bb1266 0x245c6f58c39071e)) (q (w 0x217c02186a50d22 0x116c22b840697f7 0x38a6383894c88af 0x7e2715ce19016d) (w 0xe3c1c88e2d866a 0x38c60fc838a9c5f 0x38bc13f8283147a 0x38ce19d81f89c5f))) (q (q (w 0x158a71aca3b1a7d 0x247408e891d041a 0x27664ec888e8ac7 0x358a71bc2071479) (w 0x7e26b1c00d0016 0x38e61c583910506 0x26ea71dca1b1141 0x3246a34e3d9b0a)) (q (w 0x286a720c90d1c7f 0x34e2721c8210f06 0x2cba69cc6bb0232 0x220461c88a50736) (w 0x240c19c8c928737 0x13441ef801d139e 0x205452e8a03094e 0x41c17a885f102e)))) (q (q (q (w 0x1a94348848d0736 0x1b5c3c9888509e6 0x2d0c05980bd015a 0x29744cd401d8dc2) (w 0x1be470c8817016e 0x123400e80c310b6 0x1e4c44284f30d22 0xbd4499401d8dae)) (q (w 0x1b5c3c986e11686 0xf7e6f5885a8737 0x217c1cd89039b0e 0x12ac52e8713102e) (w 0x16042be801d0737 0x1a94348848d0b06 0x385c36b879309e6 0x1e4c494401d8af6))) (q (q (w 0x2f4470e499b8dae 0x273e05e80ad13b2 0x273c2c48587036d 0x1b842bd8b431336) (w 0x266e0618868836f 0xbd449441b7836e 0x1b5c3c986e11686 0x12ac52e881710be)) (q (w 0x240c24684f30d22 0x6dc2558a5d102e 0x123436b8793003a 0x15ec27986a50d22) (w 0x25e41c3401d9c2e 0x22d464f8890836f 0x245a481c3391ab2 0x30c48189cf8e26))))) (q (q (q (q (w 0x15ec0568d33017a 0x12341cd85831a06 0x7427986a50d22 0x15ec70b86d70f26) (w 0xce46ac89b28737 0x240e05688691c4a 0x1a9434883df1685 0x7e47068c2687bf)) (q (w 0xce44eccd6903de 0x361c17a89b91256 0x297440b885f07be 0x1e4c1cd89030956) (w 0x1a94348848d0dae 0x385c370857b09e6 0x25e200ec01d1a06 0xb1416089f50536))) (q (q (w 0xcb44bc439b8672 0xf7e0e484b11c72 0x72445249039146 0x1eaa597cbfb1bd6) (w 0xe3a5e8c007001a 0xcf419681f912f2 0x324e7208bfb9c72 0x151c32885e10451)) (q (w 0x1bec11c828303ce 0x15cc2188c230c82 0x37471c844d0296 0xce4520839b14e2) (w 0x37ac494414b8dae 0x37ae38984ba8bc3 0x2fec539c1c914e5 0x1c4c40b8b2e9c3b)))) (q (q (q (w 0x240c70e8b0d14ba 0x12342c18cff1bd6 0x7427986a50d22 0x15ec70b86d70f26) (w 0x25e40fc8388965f 0xce40a58ddd1ad2 0x297440b85e08297 0x52c4868c930956)) (q (w 0x1b5c3c98b2f11de 0x1a94348848d0946 0x7470b857b09e6 0xe2c1ad8978803b) (w 0x25e45be45e18722 0x2cbe2f0832d1776 0x745bec7131299 0x37ae5f78c5e9927))) (q (q (w 0x385e33f829b12c1 0x7600e8c931285 0xc5417081950621 0x1aec11f8241053e) (w 0x13cc2468e2a832b 0x324e01b8d7c8623 0x2d6461888d509a1 0x1f5421283530222)) (q (w 0x18263048da291ab 0xdbe1ba836f0481 0x27c26bece2510d1 0x48c10387cb065e) (w 0xdcc52d82e1024e 0x72091c2990d76 0x18ec403401d9312 0xcbe1ec84d0824f)))))) (q (q (q (q (q (w 0xf662c4858711a9 0x309a46ac5ab0b79 0x8241174da386ea 0x1b5c35d8dc09c57) (w 0x21cc06189169b83 0x214406488589c8b 0x190c3804e47965a 0xcbe089832e9c93)) (q (w 0x220a0e1c1c3111d 0x72725ca411c26 0x48c44e4e4d8b36 0x37045774123917e) (w 0x14dc17a8d9e9b83 0x24a46cfc4f3091a 0x116c3858d031a5a 0x156c44285330faa))) (q (q (w 0x10cc1c94d2d803a 0x283c0a08c3b0182 0xbd408884f30d4a 0x30439b80168867) (w 0x30c4165803b0766 0x29745018433031e 0x205440f87830e9a 0xbd442f8821102e)) (q (w 0x13cc35286911b3e 0x1ea44948e1b0222 0x156c4428589084a 0x26fc696801d0a66) (w 0xb2e4b689428077 0x742a4803b1482 0x3934494403b9c9a 0x283e72589be8867)))) (q (q (q (w 0x156c4df8e13111d 0x7429985490faa 0xc3a696ce4d110a 0x38a406e88c5066e) (w 0x220a187c1c30a92 0x70c187887d1c5e 0x23166f788ee861f 0xc3a6cfc0670f55)) (q (w 0x374462430f8e16 0x3d436184c70946 0x1a9422d84f309a2 0x2054501888f091a) (w 0xc3c50782f310be 0x742a481c31a5a 0xc3e219803b1c9a 0x238a219c96d0da9))) (q (q (w 0x157c21948c59a6a 0x393400e8549061e 0x223c7098bf2861f 0x185411744338a92) (w 0x26044d9806f03de 0x31c25683a7076a 0xf6461884d103fe 0x1e0c52e8a0316b2)) (q (w 0x217c4108817102a 0x157436a82f306a6 0x24a408884330abe 0x1a94348848d11de) (w 0x74299854909e6 0xc3c01d88851c9a 0x31e0f786088077 0x7fc10785db1369))))) (q (q (q (q (w 0x116c22e82e101ea 0x22cc3ea837314b6 0x2072179c95f0d76 0x1574179430f9c9a) (w 0xbec056888f1296 0x26fc36a8e011c26 0x1a442468869061e 0x14cc2a4857b09e6)) (q (w 0x23bc01d8299003a 0x2c245f342f39c9a 0x370217dc1e703da 0x157c4df8b350686) (w 0xbcc09a82fb1b8e 0x393400e857b11de 0xee01d8299058e 0xd0459f836d19b5))) (q (q (w 0x1eca179c6bb0532 0xdb405382e1041a 0x604162825717ce 0x27c435d8299030a) (w 0x83456640a785e6 0x742cd890c8303 0xd402a403b8076 0x4fc0d383ab076a)) (q (w 0x40409e801709a2 0x14cc1e987d50e6a 0x1234256855b0aaa 0x61608e8a9880ab) (w 0x33e06780db101d 0xecc61881630e75 0xc4415a84ad003e 0x12341778e19051e)))) (q (q (q (w 0x207c27986a50d22 0x2974410872f0f06 0x5a06dc74f102e 0x1a943488737020e) (w 0x1f443b3416389e6 0x1234256843d0a66 0x205450181630d22 0x1e0c3a6881714ba)) (q (w 0x1a946c3881f1042 0x95e4af82f909e6 0xbce4df857b0ed9 0xbcc188c1011b7d) (w 0x2974501816304ae 0x205440f87830e9a 0x361c17c8821102e 0x39344af88691afa))) (q (q (w 0xa9c00e84f30d4a 0x2fe212bc30f0076 0xb2a179c943158e 0x26fc2bd89290f1e) (w 0x12b2165c30f1c9a 0x162c21e87d9016e 0x1f3a05bc5330faa 0x2dc21087d301b6)) (q (w 0x13cc70c85330d22 0x2de40b8a5d091a 0x21844a18ac717f5 0x4d4013888f016e) (w 0x1e0c14782ef137e 0x16243d440b79042 0x2fec39d8a3f0766 0x12b44a1801f02ea)))))))))) (q (q (q (q (q (w 0x15746e48a670566 0x1cbc52e80b70192 0xa3c4108817103e 0xb2c37c82ef1c32) (w 0x9c72688ef137e 0x12341878257026a 0x7429984f30d22 0x68401c401d8076)) (q (w 0xee35282f90202 0x24da05bc2831649 0x238a06dc91d17f6 0x5d647e88e10f1e) (w 0x6da12bc1ef1669 0x2bf4256416582ca 0x48e0918936836f 0xb2e1cd8c5f1239))) (q (q (w 0x3d4378817d0e7d 0x26ac16580ad11b2 0x2362091c1230dae 0x2d0c42e430f81ea) (w 0xe9e5f689328683 0x3d41d38a6b1239 0x48c05e88d90e26 0x48e38483411a06)) (q (w 0x8e41ecc20f0ca1 0x65c5ad823f180a 0x246c2cb86bb06ca 0x26e447f8e1f1146) (w 0x13cc352848d0246 0xb2a091c7091a06 0x245c210cd851356 0x1c4c05680bd0867)))) (q (q (q (w 0xd04091810111b2 0x48e38b87091a06 0x2b45fd8b9f11b1 0xa646c289ab0596) (w 0x2fb45cf42cb81b6 0x2f446c80f50a67 0xb2e06d82990596 0x387c2c5cbfb1235)) (q (w 0x1a9424683410596 0x1c240918d0309e6 0x28421041238e2e 0x71c5e1820d0262) (w 0x254444e829917da 0x340c2638e4b126e 0xb2e2ab85550a92 0x240448d8d9b10fd))) (q (q (w 0x15542ab85490596 0x392c6c242cb8246 0x2402210c5570a92 0x340c16584210b16) (w 0x7438b81230aaa 0x9fc14181948247 0x8fa0cac3650712 0xcfc19e8e47061e)) (q (w 0x21dc1b286d7032a 0x2f22165c4c710b6 0xb2c5fd430f8d22 0x387c384830f10ee) (w 0x340c27986a5091a 0xcfc0ca42cb854e 0x2144210c6d717f2 0x1cd642d885d10ee))))) (q (q (w 0x40438988711175 0x25e4690889c8e6f 0x2a5c14f8bfb047e 0x7c574473f9872) (w 0xa341078b4b128e 0x1cfc4538b9f14b2 0x10e4256873701b6 0x280c07a8101020a)) (q (w 0x20544b9872f14ba 0x361c17c8821102e 0x123426387350186 0x340c27986a50d22) (w 0x154c2ab85550a96 0x1c5c00e81230596 0x1b7 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(11,2096708343687157076980366556645598685327418915267044098068),(14,4464589504579193462869),(16,515044718053547161499015979150),(19,548888),(22,959372835650085017),(23,711654512695975969),(27,108203214755541699262603271),(28,20106967047813607907177487843408920596),(29,20106926453279003920802055338839973908),(33,1376313),(35,569517707998579924663146971289),(42,140707715084171921030380360436432140570551823881143735109332181012),(43,7969714099905612619911),(46,7969898751338826875015),(49,7969916788280344584325),(53,7969898751338826875025),(61,62870636653085369849487502),(62,109957673000977),(64,389300641935207681905832873525591345864708),(66,3189150858733424164177580376726053472253952017),(68,106115020087441),(76,104465886920727),(78,3991994021096221501338927721835645101815275524),(79,130869245464505973024653331),(83,36557664559869852133082993788994453532),(85,999917878961578119),(91,1130509621221769385),(99,1040457421158785193),(102,144295177574126863061208438789530416365572),(103,707149264137011296),(109,376370345859977117421693214774),(120,127006546518191),(124,693273020434127527614192189459),(147,76473302878760408888573976),(151,1139516820744765464),(153,963870386419851397),(155,1004424227301474462),(165,76472749399863258363797657),(177,321047155025504792638101754159215139189910351785435156),(178,477902286077325449020279333019),(179,9224371956933029240979),(182,76473302878739515617616004),(183,65893578449967793822720146),(185,160630060596891669320068071977207424327702),(186,999891484575006774),(191,67405731727066671241920652),(192,824256599686299783),(194,855784545856987271),(200,138004749852849),(201,139102516682909),(202,619034704295329509908898128024),(204,102762974739760578751537172),(215,711652310518341665),(219,19275915527383199544349388335835807764),(225,725163659088871452),(226,725166955476254736),(235,1139545961628442807),(236,1040449724912705683),(237,139104194404535),(238,130307430383793),(242,7221260810945623479514783197593604),(250,9335097462319832539309),(252,12953575596),(253,1139536062332706984),(258,1324087980348203014),(265,74355948493304303493226628),(267,105014636109975),(270,3166850113202627131669033295454382120826470417),(273,21763099804354644795244548),(274,169904271838609987593231077813380501655740694078097564099236036612),(283,307041168638452088749129302044),(287,855784546058444950),(288,12483674284),(291,108202698242201285713911815),(292,107598678058756990325727277),(294,130870204740245898366582796),(299,1031427681043259561),(307,108203214755541699262930991),(308,126941269622481847775969294),(328,3434472669205577010997255577311419462680887300),(329,124824616379946375282081811),(330,1022574140041488761575499587639),(343,11363464596172608667668),(348,12886278241),(349,65591346981561035033682073),(358,93696104730989123407880230),(361,100062068219958),(366,262468981064678267941168398340),(367,104465886920854),(371,2892057),(377,9334876746350773141568),(381,6752323575430056714336),(384,1837536825943236669),(385,7261949424761318277199185171636231),(391,2454463747326589378295916654927897),(392,693273021577830175329086578713),(403,93091014645394101443600404),(405,106115557081245),(407,846786653429897554816993255431),(416,684615317376630808),(421,1135011022027219100),(428,32038895686789422668677150),(430,106115691282591),(438,12819292332),(439,12819202207),(447,131407277572263),(457,1842008532686258180),(461,1139516820744904852),(462,108311694327940),(463,109411205955716),(464,116008275722372),(465,124804368744580),(467,869294243952066614),(473,1787965337157812228),(475,139104194322604),(484,954875284611965060),(485,136347831435361),(486,7933005268139679883414),(487,574473094970082794893887996036),(489,119688268305299409180672066),(492,8818471509373396263079),(495,1139516819939516569),(497,1823994134176776196),(498,446504633550722664533097488588155801600025),(508,963883583378350217),(509,1035941177416278150),(510,1035945575865442438),(512,66498004443762913324826678),(519,66498779337646440900370566),(521,130307765928101),(525,574473094970082794893888102536),(528,76472454166384187727388824),(529,3791284591385592259339281184908107224923029508),(530,15053020595190753755202),(532,112709740839044),(534,1032467685131204875410242707481),(535,113809252466820),(537,3428093689842899325107850933862428),(538,120406322233476),(539,19275996696640531701773554442528407620),(540,1531272257522393141),(544,129661279064764051601522700),(545,1139529467276435661),(554,108203214755541699263078479),(555,99135754559057272326660164),(556,1765472634030112814),(567,123314603042287727034376258),(570,126035128835749417312296977),(571,9261373529272213880982),(577,62569327548887949571621000),(578,8523395679932774531204),(596,12544200349672429617172),(599,20771479603946580317128939724305834004),(600,106114684543129),(605,7121258456903442104350),(610,990909029500002437),(614,12617996333166656798742),(617,10367493556174091501590),(625,999917878962077846),(628,7969952822025367494789),(665,453140764839503220600991850519),(666,8117436682827998396440),(667,103366404595866019574505497),(669,126035018123768025208995866),(671,9076816019291618558130),(672,1044962120431952038),(675,8560158544446727987336),(679,16711999657),(688,136353804632183),(689,58034675030124078532313140),(698,138553297895580),(700,756691605327175767),(709,7121253953304284594228),(710,262472003637517751443241058334),(726,1031445275377049801),(728,15436906723),(735,1376381),(739,1819512527466643500),(749,2231322579062941979623303044972566),(751,1076488417872240814),(752,869298094457823392),(753,139104731250799),(754,1044962122311262409),(756,17115778072222882002189081062364413974),(758,1842030525603495980),(772,1040457421158686884),(786,7969952812676565639318),(787,695755551375809803273168797718),(788,93094261502034655320621076),(789,8458014895210186520411667782082585),(794,107599010100150317097787465),(796,13429788193594314162220),(800,130307430383788),(804,9335178526561893056684),(808,131407076245678),(818,1121514518205620393),(827,128150638416193211930918962),(870,1121531560635736217),(874,990860094185406516),(889,1031441426146336915),(891,139101979844796),(892,113643491678315717419524149),(896,15973728446),(897,8486322015906839584791),(909,1751958533056086060),(910,126034796753829742013726740),(911,118210453307551),(912,262470492037476332793191841836),(913,8412616116498780954676),(914,14647012062339038109700),(915,28317776302989068642133190450579977017154502541316),(916,9924825742699498405954),(917,215427259092119380839597547540),(918,3514653),(919,3547445),(920,124825944559043676800860182),(921,139104932970718),(924,107598678076773038304157764),(925,1062178850868946647605405974547),(926,977398225181523992),(928,7969961813278951940243),(931,1107989974220185750),(932,99437395434389155948429320),(933,3514649),(934,3547417),(936,3416349),(937,689132664120836148),(938,3547421),(939,1108016912255041711),(940,3514655),(941,3547423),(943,3252519),(945,14499618272979467206722),(946,1121515609998917656),(947,2515281263158786803703400460992540),(948,262463237744553761983627837444),(949,1071983720276615337),(950,1139532757958311966),(951,824258248953725061),(953,2531609),(956,136354877857879),(957,84931318742799567664070676),(961,3547447),(963,58033014422292546810249240),(964,990910129817329812),(965,869295345141883030),(966,3547457),(967,139103120662711),(968,9335079444064575684662),(969,137453853221047),(970,80273342496875),(971,792726454156722215),(975,3481929),(976,3514697),(978,1040435979809554582),(979,126035018231867610875183154),(980,14610298737421724516418),(981,92368775725188),(982,1026940575633997924),(983,900800198816596040),(984,954843394345042004),(985,864771401797632064),(987,1785067471473744751977227037753366),(989,3514709),(991,139100503294127),(993,1107986125795221654),(995,3514711),(997,1134987379439861884),(998,6752197464743610450016),(1003,80273342496880),(1008,3514721),(1009,963850593599782998),(1011,819735405523927094),(1012,1035947774888738918),(1014,1032474637598514425730978979908),(1015,3449189),(1016,3481957),(1019,3383655),(1021,3449191),(1022,3481959),(1023,13909390023763541147686),(1026,12101964889459450839107),(1027,981897982155882520),(1029,972865490711134341),(1030,124826092412252981700476978),(1031,80273342496864),(1032,810728206269186100),(1033,657604719426961424),(1036,3449209),(1037,900803498022150168),(1038,8389599328),(1041,9298059812248247607377),(1042,31133566489239492302766102),(1043,58035191665068833410031680),(1044,3416445),(1045,1117012568181407864),(1047,16711999704),(1048,887309742174822532),(1052,139100838830253),(1056,9150409303414520447096),(1066,13208413748962577801223),(1071,13872496536164938457144),(1072,93694961046367352297766943),(1080,725166958697775132),(1085,136904701567177),(1090,1491011),(1091,8560329705973257527465),(1099,137454927143102),(1103,16711753897),(1109,711649014467035166),(1120,137455665397950),(1121,9224493560170953719986),(1122,990891435099127872),(1123,136904701452441),(1124,103669742742809814099181590),(1125,36573991003988746660413476),(1126,93696104744499372198453273),(1127,99135754568056224505602065),(1128,16980222140),(1129,84628017489329076144701465),(1130,107598678058758090038738980),(1131,1139537164461859022),(1132,36573474445607390108893204),(1133,1022571721747150195846537592854),(1134,8154330174825319137437),(1139,1139548160584810669),(1147,7933005268139210096788),(1153,76471679344578599114407966),(1154,1139548159980830924),(1162,792726454290939941),(1167,8376892688969619483514553105850423),(1168,2454463747326441678224943078383636),(1176,8458230324885248585012813404741705),(1181,1031423831812767891),(1193,1022566885453503851782761398294),(1194,100617260728470),(1195,981901280825409620),(1196,125358553636981),(1198,8486403092793753395252),(1200,76473634888614243275817118),(1201,103366643851428),(1202,1026919679208005684),(1203,1031427681311695017),(1204,1026920778719633462),(1206,8120959041),(1207,125357748330601),(1209,36573843389496063554945046),(1211,1116972980930379896),(1212,106115355779241),(1213,126451958227045),(1217,626473226486911966036520247506),(1220,991297),(1229,684599925623136277),(1237,1139514621720789020),(1244,8191165084833983938612),(1250,9335079442971306139816),(1255,98964167467060),(1260,76473007699316287041085609),(1262,8117436687227991064630),(1264,1130533264413204676),(1268,103366958043230825345597513),(1269,103366958043227526810714191),(1270,1035927977974374454),(1271,117661972242521),(1272,846776247090651269),(1273,103367511432038939215175702),(1274,9334921795542730481829),(1275,3416421),(1276,29319661174406345270697992),(1277,12618009843414641926169),(1278,11363577188362450542617),(1279,7220825052424906872822396629721109),(1280,972895731106570438),(1281,3383639),(1282,849261022830813648246136184902),(1283,3383607),(1284,93997229354213564211183624),(1285,19607897943394122334570776875350802452),(1286,2393542236369772647757286555721750),(1288,15973728467),(1289,19608019702233996569353263451172159508),(1290,84931392682915844300881942),(1291,12617996333166656643094),(1292,93696104730989123407880214),(1293,93694961032856553415680031),(1294,16980476124),(1295,287233222348656069942127542292),(1296,999917878962176150),(1297,138551350992960),(1298,762606125262424593148619759641),(1299,11363568183911840456729),(1300,7969862721992052097160),(1301,108203214782563847118823494),(1302,8006697641899207491636),(1303,8006751685094735937600),(1304,977365239832674376),(1305,977347095474798616),(1306,977347096280104984),(1307,16980345020),(1308,136903694819497),(1309,2810197),(1310,106115557138606),(1311,869283249036984350),(1312,139102986444981),(1313,2892119),(1314,103669669072943054303297556),(1315,36573474423088291454156820),(1316,138546586148961),(1317,122058073063596),(1318,977365238222078024),(1319,118755309649992),(1320,1126036810940031135),(1321,1126035161202827423),(1322,2941271),(1323,93998262389909286474366996),(1324,100616455315606),(1325,100617260621974),(1326,3416405),(1327,103064505213886385210654752),(1328,1049444274347475008),(1329,124522938512046053061689376),(1330,103668968123693699798007840),(1331,11363739315200122454036),(1332,968378385771675798),(1334,9150490364358582894712),(1335,9335025395928628043977),(1336,16980476092),(1337,869283249036443676),(1338,135802303979668),(1339,1040435979809603750),(1340,8006697660043565269044),(1341,7969952819276588228756),(1342,9150274193224595308596),(1343,1031442526463664276),(1344,19275915564526236647572706930163220500),(1345,9076622340864785694855),(1346,16711876791),(1347,103366241001619),(1348,117110606307475),(1349,968384434159108228),(1350,1139548159443738805),(1351,1072132547803592818863674662937),(1352,544742282195181600853513895964),(1353,106114684674208),(1354,990910129817165977),(1355,104465887019158),(1357,869295344739147911),(1358,1906764406487444022121956890583060),(1359,106114684543133),(1360,1107989974219931795),(1361,1139548159443640477),(1362,1139531664621707438),(1363,1139528917520195737),(1364,8560262140434176327816),(1365,105015844151461),(1366,3416373),(1367,84931429423264009921380372),(1368,103065206037019005284663316),(1369,103065206019002957306298388),(1370,1785062519713513823478733091405844),(1371,977365239832690760),(1372,2924885),(1373,19275915559573569796066474858350149652),(1374,1139511323186667668),(1375,855784546259771542),(1376,16712007896),(1377,2040040),(1378,9297843613625530097688),(1379,725165861937872960),(1380,139102986403949),(1381,3088725),(1382,100617260679318),(1383,9334921796642577686697),(1384,2040024),(1385,1040442026653720711),(1386,36572293687334791498874900),(1387,102762421323925919114084425),(1388,7969862734086948462728),(1389,103367622126017478889357334),(1390,1139516820409262233),(1391,7822320290747717984280),(1392,93091568128783305247465492),(1393,1121531562716471497),(1394,15385327684401389543444),(1395,139104731644126),(1397,812122821762973238486863757380),(1398,8744801622820511883400),(1399,139100905971886),(1400,1108016365116571827),(1401,93091568025198314727579684),(1402,7084364911025018093592),(1403,103367511535625029246705686),(1404,16712007911),(1405,2793801),(1407,8560081976655388745861),(1408,9335097462319832735940),(1409,139100905914525),(1410,9224412492627606724791),(1411,2810167),(1413,9335160511064878760114),(1414,102762273731957281459183645),(1415,83571273113624),(1416,138548666441752),(1417,98964435902516),(1418,8412616123095850721344),(1419,103366625961301253502320695),(1420,138551350796352),(1421,1026920778988101686),(1422,11275313249),(1423,136904768676053),(1424,11474298200596664598550),(1425,93694961032856003525468185),(1426,16845750444),(1427,19275672138467955724196192034754838548),(1428,1139536612759609504),(1429,17115859209289541455071325853751853129),(1430,810733700538114069),(1431,1139516820879122592),(1432,869298094457749649),(1433,8154415732221512163463),(1434,103366375415972),(1435,139104194715838),(1436,1040433780048076967),(1437,11363577185613537116185),(1438,105561505800288),(1440,812122821652252239999162458182),(1441,869278299288141848),(1442,103366375415941),(1443,99517749108884),(1444,864791196093325337),(1446,900799097895395409),(1447,9335097462319832473764),(1448,864776896871931929),(1449,1866199586675050582155596822396948),(1450,19275672138467955724088101795205906440),(1451,123314344747336099095494722),(1453,139104731644094),(1454,6715326459403781218327),(1455,105564391481441),(1456,9334903777291634155541),(1457,954868681702907988),(1458,963875880957648982),(1459,70125667490469418257424520),(1460,103367511405016790554009622),(1461,693273020434118520414937350149),(1462,99437395542479395497361416),(1463,8449599696438547349637),(1464,9224480046622218576019),(1465,98962556592180),(1466,1121531562716471449),(1467,591805464962424588981524570308),(1468,1121526065091354820),(1469,972895731307806868),(1470,105561237233728),(1471,139102516584605),(1472,869299193835159697),(1473,9335174023512826806453),(1474,869295345208918173),(1475,106115489857681),(1476,102762421323924269040902169),(1477,103668635803040358059900936),(1478,812122821762932697843678519313),(1479,102763306749625409193877524),(1480,119860593524832),(1481,963857191877664901),(1482,8818412966426128416912),(1483,103064763441275221303656456),(1484,2393611563733162676467502080507924),(1485,1062179152141161841785389129750),(1486,102762421305909871135719444),(1488,9335079428127093751968),(1489,17281748995341499459303909360840900616),(1490,19275996696640531701773550594036367368),(1491,1107991623487602838),(1492,103669226351078687398985736),(1493,106115489849489),(1494,940872213290279999756806357052),(1495,103065206253218178899132484),(1496,3088727),(1497,9150539889658148102169),(1498,9224421502574499651762),(1499,9076667379610442653856),(1500,4650168178185767948605416452004964240816775205),(1501,139101174472878),(1502,71335183677961894102401192),(1503,13909268418326325411862),(1504,824258248953766021),(1505,106115154460838),(1506,59155108469967490513573168272642949156),(1507,103366240837765),(1509,963880278937100359),(1510,1044931881915957381),(1511,9076770979996407218326),(1512,981897982156013702),(1513,886400735498763035597200875593),(1514,1071983718196297894),(1515,124807187701924),(1516,8560329707622726180999),(1517,812122821762932697843544301585),(1518,124806717800596),(1519,968391031027835033),(1520,1126035159524974767),(1521,819742001116930071),(1522,108202919607636520111366182),(1523,100617462055062),(1524,76472970796818189708927124),(1525,13208332683068834390054),(1526,106115154485398),(1527,139100905988277),(1528,74356907868128918665355417),(1529,16912425056),(1530,1121500773102297223),(1531,103366958029716727928627222),(1532,139101174423712),(1533,139101174309024),(1534,102763306749625409194074141),(1535,767576928141074380455393091609),(1536,7221164292122016912313637610954820),(1537,846786653983331405525146026057),(1538,869295344537821334),(1539,7969930299079092404295),(1540,9297978755151536250903),(1541,106115355779217),(1542,9298185943824139460677),(1543,968391031363379333),(1544,16712007863),(1545,103366241173637),(1546,262470492037476332790507159556),(1547,16711999717),(1548,812122821762973238486863740936),(1549,1866199586675050582155596822380552),(1550,8458230324885248585012813404741700),(1551,1139516821349040301),(1552,130307430523045),(1553,1139546510713127093),(1554,16711868629),(1555,139104731513022),(1556,9298028307393566179382),(1557,139102986363061),(1558,812120101421584155593287475268),(1559,137455463161951),(1561,9076667379610442629270),(1562,139102650876063),(1563,139103120842942),(1564,106115690315806),(1565,693273021504043187489376247827),(1566,130307430523052),(1567,9150589481488167305336),(1568,9335169512215812751480),(1569,157906306158329487247986210662206088093716),(1570,139102650900639),(1571,139104999809212),(1572,9335169512214873211000),(1573,972895731106570441),(1574,9335169511116435325048),(1575,981897982156210240),(1576,762606126775057607192802918405),(1577,869283249304879120),(1578,767558489956262898957153460249),(1579,107599010140684363347304516),(1580,623990692851703272654506631235),(1581,1126030763626258622),(1582,138546586198112),(1583,103366375415956),(1584,9076798001594171465878),(1585,139103120580767),(1586,1004420927289032734),(1587,247610980104290664207699984388),(1588,1139516820879220884),(1589,20106967047813607907177487843408920584),(1590,164716274055689075975598083999846201761800),(1591,139102650818719),(1592,7932964710997578661918),(1593,1135029716073283614),(1594,107598678076773038438522948),(1595,139104060186805),(1596,1139516820879220900),(1597,106115490046128),(1598,16846364904),(1599,1135012121739755550),(1600,122609975820318),(1601,139102919237789),(1602,887312492832915590),(1603,139104060407987),(1604,968378385771700374),(1605,767558489734897463723427094553),(1606,76170370389032406965518484),(1607,108505556953967340825542712),(1608,139103053652156),(1609,7261830582517546880698291272990743),(1610,8043748802220925706372),(1611,981902380337037398),(1612,3088695),(1613,19608344260406572436277187413438677014),(1614,7969961829224622252167),(1615,122058743996573),(1616,2941239),(1617,1004420928631373854),(1618,1121517267924459668),(1619,7895918079571503816727),(1620,1032518464258541976168451186756),(1621,157907136925826852820406775541618763341849),(1622,15237542093418975084594),(1623,138000857333908),(1624,2109620692288900960889202582781972),(1625,7121258456903106633824),(1626,9297978721614351212598),(1627,125731864331660682236395552),(1628,869294244556046352),(1629,119860593524848),(1630,959376134184804486),(1631,886400735498763035597402202185),(1632,954848886466486293),(1633,70125925758396699048984712),(1634,7969952822025031950483),(1635,138545982087233),(1636,16912228417),(1637,16913006689),(1638,131407076245695),(1639,106115154460822),(1640,102763306749625409193877529),(1641,869298094659051665),(1642,1067478469435760772),(1643,107900909459610304393134148),(1644,767558491468895913001336619015),(1645,9076653868811560542377),(1646,120411020517574),(1647,1139534964633034930),(1648,1121527164670107874),(1649,103367511432038389324652566),(1650,9076770979996205637767),(1651,16711868569),(1652,3088737),(1653,9224480048820772126894),(1654,9224493559619654238382),(1655,1126035159524958375),(1656,1139548159443722414),(1657,124829818654540477128917062),(1658,92367097765961),(1659,7261394823392441142168785078640663),(1660,9297717489193711812632),(1661,92367097765989),(1662,125355600846953),(1663,11275280481),(1664,1121515618656649288),(1665,1376377),(1666,16912810081),(1667,7785431306752970793092),(1668,4990042280206309504225034221305990),(1669,108203214796074095909396553),(1670,9187334333253415149718),(1671,9224480053219892322476),(1672,972865490711117959),(1673,869294245563105428),(1674,8560113501852780404871),(1675,131407076384942),(1676,92367097765991),(1677,1139516821281767452),(1678,1139516820879024281),(1679,138549740314721),(1681,103669742931986839857840166),(1682,19608465930102068645621777045735596052),(1683,995415378645082268),(1684,4219177001118470015299023543566472),(1685,164716274055689075975819449444976002588697),(1687,139104932839614),(1688,954862087519248519),(1689,83571004678168),(1691,19275996696640531701773557191911440404),(1692,122058072907929),(1693,102762421346446116274118676),(1694,107598678099293235598630948),(1695,103366958002694580072947734),(1696,990910679573217413),(1697,29319587378422851043532822),(1698,136905708331177),(1699,869283249036984348),(1700,693273020434118520415205924886),(1701,693275741697858329887904022548),(1702,16712122473),(1703,12544222866020157857817),(1704,2454411748102172688156673689665565),(1705,1040432131183288470),(1706,8117540287063193264261),(1707,136902687924377),(1708,1031427680908943508),(1709,762606126184779812882075762717),(1710,8043649699386536173714),(1711,8523368657784919343254),(1712,1139540462862344349),(1713,981897982156111924),(1714,1139548159443738781),(1715,8560104498502420471974),(1716,139103590424749),(1717,4138096883630202113681146359382149),(1718,881448370989392170525762625604),(1719,107598567378292547061915721),(1720,9076770979996205965462),(1721,1139545960554815687),(1722,767558489956258394258014412822),(1723,93696104730988573517668377),(1724,136905708183705),(1725,864795044384989340),(1726,810731502253547541),(1727,1040450275608510671),(1728,1040457421293019305),(1729,126451958227017),(1730,16912425057),(1731,113643491687322916674248729),(1732,1022566885453503855081363529753),(1733,999919528229519510),(1734,1126035162209697998),(1735,1126036811477139662),(1736,855784545655709831),(1737,8560081976655523029127),(1738,1139528917520589001),(1739,74357129229057803783684231),(1740,139102986592444),(1741,139102986444957),(1742,93091568025198314727579668),(1743,7416347806491076534406),(1744,119687567288493311217205314),(1745,1139545960554553503),(1746,139104999809221),(1747,14027448510),(1748,70125667467947571359850649),(1749,1135043453593198689),(1750,16711868617),(1751,9076798003793396162710),(1752,9335047858390890127381),(1753,106115154362518),(1754,136903694934199),(1755,972885831676248197),(1756,138555109081185),(1757,93093892567155380354195476),(1758,124825944730198607066185798),(1759,693273020434118519865450110998),(1761,16040902799),(1762,9261373516625682489504),(1764,93090424349583742737989661),(1765,255046176938117856474140295190),(1766,4482781464206317953657673066651670),(1767,1130524467044843668),(1768,12751593567),(1769,1067469673342738564),(1770,881448370657337264749968695332),(1771,138001662746793),(1772,137454457438398),(1773,9076667379610442653865),(1774,1031430430090764457),(1775,693273020434010430175254290440),(1776,16711852185),(1777,136904768659657),(1778,8560081978854747472005),(1779,17614096571487847391846150224063021060),(1780,67102024374980887817125918),(1781,139100503318676),(1782,15906668685),(1783,614082944839078682571887001748),(1784,11437373172956055117849),(1785,58035117751989548841205824),(1786,981897982155628657),(1787,16711983273),(1788,130869466852455905547681800),(1789,137455665529022),(1790,8043708269823003770934),(1791,812120101642945084477869203524),(1793,137453853139116),(1794,846786653651262990050518294547),(1795,7969961830870668173448),(1796,1107989974220185766),(1797,968378385771577497),(1798,135802303979684),(1799,18777597050402363529304283675741339692),(1800,1328598175166021636),(1802,9335178531511306256593),(1803,76472749309785218502516894),(1805,83571273310232),(1806,9334921788944116072476),(1808,869298643810984093),(1809,869295344739156125),(1810,810700715189280789),(1811,138546586189921),(1812,105561505865792),(1813,8560077473055761301639),(1814,106115691421877),(1815,106115020169376),(1816,106115489956000),(1817,106115691421853),(1818,103064726547790922779271190),(1819,7121294493398921978023),(1820,106115489931424),(1821,767573605070922559411213230133),(1822,16912425072),(1823,58336611337101117405700117),(1824,58337312349436052207476757),(1825,113944468511401592092008479),(1826,810731503327289365),(1827,810733705034899477),(1828,14899724399),(1829,1139531664151019548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722623,get4 s2722623 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722623 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48e08382f512e5 0x36e00e80db1a66 0x238c4b980f517d9 0xb2e02188df11c2) (w 0x2bd2219c7130865 0x240239ac1350976 0x4d467c87351206 0x36141cd89168e6b)) (q (w 0x240239fc7130e6f 0x1d3e4a8891d1bd6 0x1d3a2c5ce2f0b15 0x23643e7c0ad0e7e) (w 0xb2a3e8c7090596 0x246a3e7c7090f9e 0x28c5d347d39852 0xe9c47f80f30d76))) (q (q (w 0x1d3a1d3c7130e7e 0x158e2b189011be6 0x1f4c5fd81cd074d 0x1e1400080110ac6) (w 0x297440b885f05fa 0x43c08487cf0956 0x1f4407a87130e6a 0x1a4424684a30e12)) (q (w 0xb2c09a802709e6 0x10cc548858a8003 0x15542ab81350f0e 0x616580010a92) (w 0x22640e68bfb1b09 0x3244a681098e26 0x25cc46c80430e26 0xfc6cf852a821f)))) (q (q (q (w 0x21f40e6815102a6 0x29742558b0d015a 0x2e9c40b82df0542 0x238c42f86bb06ca) (w 0x131c251804311c2 0x13cc34886c3091a 0x119c13983d8807f 0xd943c78b5b05be)) (q (w 0x1c4c6c289330d76 0x2d6c233859885fb 0xdb411f43a7984e 0xf662b48c4e847f) (w 0xfc38982fd1299 0x21f201fc10f01ea 0x238447188fd1a3a 0x15542ab8b7d0212))) (q (q (w 0x1cda000c001007e 0x25cc46c82ef015a 0x2b2c586403f8e26 0x12ec70e89170df2) (w 0x1c4c01f81111b0a 0xfe2798691091a 0xe4c2da83011019 0x246c0e68e2e8213)) (q (w 0x7345fd410f913a 0xbf60878a4110fe 0x25cc0888e1d1b09 0x15542ab82fd05de) (w 0x36c000803f0a92 0x65be8cff003a 0xad41598c510211 0x2c007403f895a))))) (q (q (q (q (w 0x33aa007c007001a 0x34e4342820f0b2e 0x1aec1b98a5b14b2 0x638b800081b7) (w 0x42644c80bd10e5 0x26fa17ec0011375 0xc06494890d157a 0xc04723839b1139)) (q (w 0x1c1c1a0874f017a 0x7446c80ad05fa 0x14ca17ecd030002 0x21a448680f50532) (w 0xbf600082fd1252 0x17840ca8dd70711 0x392c5118365066e 0x24a40b88549098e))) (q (q (w 0x2772180c90d1a06 0x247444088ff0abe 0x2dc1c444338a92 0x81c7178a3d032a) (w 0x2de14c83651786 0x220c2af8c2b12a1 0x10cc4868549016e 0xbf468184c70602)) (q (w 0x77c2dd42fd8002 0x48c70d83408603 0x344a17ec01d05fa 0xa645e1820705f6) (w 0x10cc714874e8867 0xb2c49488d9015a 0x1d1c5a3836c8a67 0x1eca2c5c2990d76)))) (q (q (q (w 0x8342c580d101c2 0x14cc07a8acd17da 0x14ce16589290532 0x2fb421981451c5d) (w 0x2b1c06e80a68867 0x209c20040a782e2 0x29c441855f0e9e 0x14cc2a489290866)) (q (w 0x34f2053c2cb121a 0x10062ea82cb8ca6 0x23640568cb31285 0x250c51f8e2e8a67) (w 0x351a299c5330222 0x29044df8e2f0abe 0x19345ad458b8a92 0x2bbc37847358d6e))) (q (q (w 0x14cc2c589428e6f 0x417e80a711de 0x29e000890d003a 0xafa17ec6d30a75) (w 0xa645f382fb0686 0x16442cb8b908687 0x44b680a68a67 0xb0c05087cc814f)) (q (w 0xa6417d83431782 0xecc1e989be85f7 0xf7418b801f146e 0xa344da8921056a) (w 0x250c6028a5b041e 0x152417c88ef12be 0x12b4410872f061e 0x1a946c3881714ba)))))) (q (q (q (q (q (w 0x22cc34884f3091a 0xf5c00f84228687 0xa344da82b5007e 0x1a9452c8a5b041e) (w 0x13cc24684ad12be 0x22cc1a1870b0d22 0x40408280fb0996 0x1cbc52e8a0301ea)) (q (w 0x205c40a89731252 0xbe418781231042 0x12344348d7d1b0e 0xa9c00e84f30d4a) (w 0xfe00088ef014e 0x107a091c489082d 0x48c1fe860f0912 0x35a40f88d6a8247))) (q (q (w 0x48c4c083ab1366 0x10c421584ad074a 0x39040e88149028a 0x26fc5fc82f3074e) (w 0x4544078065103a 0x1aec08c8365030a 0xbbc3e0892914ba 0x131c07a897313e6)) (q (w 0x13cc3528691091a 0x4664778943054e 0xa0c4df8bbb0711 0xd9411f881d0472) (w 0x25cc17789290247 0x61608c88ef1286 0x46447781231285 0x20342da82248247)))) (q (q (q (w 0x132c00f86e50a9a 0xacc5fe84ab095a 0x280c4df80ad14ce 0x2fec6f7872f14ba) (w 0x28fc4108817102a 0xbbc14781110df2 0x4640c281231252 0x123426384a31286)) (q (w 0x13cc35286910d86 0xfc4b688ef12be 0x600e80a70002 0x59200ecdc30e01) (w 0xa846a9403f8656 0x4660058bd0814f 0x902091c00b1bf9 0xa646a9416586b6))) (q (q (w 0x354c3448886830b 0xbd40b142258c1e 0xbce17a803882c7 0xb52187c20d1b21) (w 0x25e4119434383fe 0xff60f78ddd0c2a 0x592211c28306b9 0x16c114416586c2)) (q (w 0xeb46f343618412 0x2cc06083928a77 0x3240e181508167 0x2ea426540c1815a) (w 0x7f4115415187ae 0x1d7c3d441c3979a 0x1cfe0e68e228da7 0x275a3a3c9b70001))))) (q (q (q (q (w 0x600087470e26 0x1aa45158a551a7d 0x1d1e1ff891112ba 0xb84114825106d9) (w 0x1e162c188bc8e9f 0x1e1e44780bd10d1 0x28f23e6c84117cd 0x10f43b347cf9bb6)) (q (w 0x79c0f687cc887b 0x21040c089768ecf 0x336a0c0c0e101a2 0xb045a38a3d02ca) (w 0x1f3a3e6c6b50532 0xa640c047cf8532 0x51e0a3852c8303 0x51a3e8c6131821))) (q (q (w 0x30443658deb0c2e 0x51e3e886b51396 0x2bbc608821f1669 0x1f0c1728df71396) (w 0x51e35a8299028e 0x2aea0f5c1eb169d 0xafc16081df015a 0x1f4e144884c8f87)) (q (w 0x1f56088858313e5 0x2c9a3eccd230a6d 0x16444154827815a 0x123471a8ad69083) (w 0x1d2c3e3801690bf 0x240e3be878114ba 0x106a4a5cb4f0481 0x252a1f7c60f07de)))) (q (q (q (w 0x9ac577896717ae 0x1bc30a822f0466 0x42c29d426b83de 0x2bbc33f8da28837) (w 0x38aa4a5c2c50586 0xac1ce824114da 0xafc2e78b4f053a 0x7bc4b382c517ae)) (q (w 0x374c2e649678c2a 0x25ce1d98da092db 0x16e42bd8dbd0fd5 0x1bb4213862d1b1e) (w 0x12342a489dd920a 0x252c4b04a0f8d36 0x19fc16283310672 0x15f420d43318586))) (q (q (w 0x27a44f58d3f080e 0x1234356832f07ae 0x115c00980cc8837 0x1eec58b840915ae) (w 0x1fac3f98a030f42 0x20942de810b0226 0x12342d583d71502 0x29c2009c3ab0d36)) (q (w 0x16f2066c8d10c82 0x34da22bc69b19ae 0x295465f494b8d36 0x288e6fc87c893d7) (w 0x173c2e6802b1ba5 0x19ec33f82c30057 0xa6c0f382408b9b 0x2a3251fc2c1058a))))))) (q (q (q (q (q (q (w 0x8042eb4a5598fa 0x2ebc2534a6b8c8e 0x2a6652888a29523 0x1e7c56b8c2d16ad) (w 0x1f043e2839314ba 0x4c4f48151002a 0x129a009c6ad091a 0x24020a8c69b1802)) (q (w 0xcba55dc87f067e 0xcbe2468ad71476 0x37aa55ec64f0e09 0x26f2565c9e70302) (w 0x1c3c4dd4acd8002 0x24a417d89be95d3 0x24a4219894285f7 0x10ce43489bb0e1e))) (q (q (w 0x21a257ac14d0bc1 0x14b217dc43305f6 0x131c60884338c2e 0x2bf635a86cb0946) (w 0x1f0e2d583ab0f85 0x27444e3898b0f9e 0x2bf2584c299129a 0x24a45668afd826a)) (q (w 0x262c5f787c2967f 0x1a6c14c89e513a2 0x1fdc3298cbe8f87 0x2c2434d89c6968f) (w 0x7bc2e686c89613 0x2cfc17d45cd8c26 0x1d9c3e782c485f7 0x1c444a786bb0302)))) (q (q (q (w 0x1c644f141819596 0x253a565c0010ecf 0x24d40c08acb016e 0x2c2205bc001098e) (w 0x51a0c0c7110e1a 0x131c25187190f86 0x304430986170302 0x1234277854f0d6a)) (q (w 0x158e5e08562828f 0x158c3e687cf15e9 0x1b2c2968181028e 0x304435a86130c2e) (w 0x13bc24684c70946 0x24ca0a3c0b70a9e 0x53429641818e1a 0x185c5688e2f0736))) (q (q (w 0x24dc169891d1586 0xbec05b81470302 0x36da05bc4c70946 0x41e541338266) (w 0xbee2cb8840828f 0x2b3220dc5a10835 0x15ca2b1c0010ece 0x1f3622687c38a7a)) (q (w 0x38bc538814b039a 0xce4251814b9482 0x35645eb802a9083 0x2e641b587849597) (w 0x2724611869b184e 0x29042a4833909de 0x11342b9853d13b2 0xe6c53880ad02fa))))) (q (q (q (q (w 0x21d40838a411c5e 0x158c4a783391082 0x128c566814713ce 0x1e1605b86ad0002) (w 0x21064dd870f137d 0x2b5c5488b470f69 0x13c41eb89dd0a92 0x1b5c34d85ab0756)) (q (w 0x185c4da89b31302 0x12344dd8ac30c26 0x13b456849d98a9e 0x2b442198ac293bb) (w 0x1ab44ec88408867 0x2a424ecc785016e 0x162c2d58a918756 0x26cc4c086970c5e))) (q (q (w 0x153c4da89bf1286 0x277456186170c26 0x1e144ec848d1376 0x2bd62968ad08b17) (w 0x131c251858b0865 0x7bc706458b8f0a 0x2b440a6839a9613 0x2bd259fc9431c5e)) (q (w 0x227c5a3c4c70946 0x27642c58b3f1697 0x44442f458b8f0a 0x1c344e889c70976) (w 0x217a25dc4ef0aaa 0x43c0e485571812 0x12ec4ea89cb1c5e 0x262a087c4ef058e)))) (q (q (q (w 0x27664c784bb8e1a 0x355c2e68b19021e 0x2d2c664854f0946 0x43e2c58785016e) (w 0x106a59fcb091845 0x1ee40098a030f3e 0x2b5c197810b0f6a 0xeac2d58a0f10be)) (q (w 0x262c5e589c70dae 0x1234263871913a2 0x13bc16388850d5a 0x2bec56b4013826a) (w 0x11ec2d58a0f1682 0x25344a283d70dae 0x123449e8b15128e 0x53471c441b89de))) (q (q (w 0x1b2c507c3390736 0x4c20d83391846 0x1ab42518d570b9a 0x1e142c5810f0a9e) (w 0x128c3c28433016e 0x160c54c4013898e 0x2c4c48640b78af6 0x2432087c0131236)) (q (w 0x27a220dc9170e32 0x241c4ae847b140a 0x1b5c56180b70c2e 0x153c488890d09de) (w 0x1234487841b1202 0x37dc48b80011232 0x40098919021e 0x1f0452e8bb88027)))))) (q (q (q (q (q (w 0x1a7c2468d3f104a 0x43e2d583ab09e2 0x1e9c25682a90b79 0xaa634f8a5d13ee) (w 0x6760ce8dc315e1 0x280c3a587bb002d 0x27f400bc7710eee 0x19ec2e7441b820e)) (q (w 0x162e0f883c30867 0x152180c7ef0601 0x77c69e405588b6 0x17364f589e88b7b) (w 0x2caa3c2ca3b13d1 0x29144f447ef891a 0x6da412c48d0756 0x12341d5847b07ae))) (q (q (w 0x257630986c6836f 0x16e24f5c26306b1 0xeac087885f0dc6 0x1f044fb869f0b56) (w 0x36a371c48d1a7e 0x26f206dc23f0472 0xc5c4fe4a058e1a 0x15ec3c989349477)) (q (w 0xfe01f819a948b 0x1ef40c787831645 0x12342558b99164e 0x66e08080c30d3e) (w 0x279c502ca0513c5 0x13bc4de4a998002 0x338c02a84aa95e3 0x280c3a587bb0a6e)))) (q (q (q (w 0x2c9a02ac7710eee 0x1ab44964b13820e 0x1340604b238d52 0x106a060c94b174a) (w 0x15220dc0c30d3e 0x15608386ad091a 0x2cae0d483531419 0x2ba25a7c5831175)) (q (w 0x18d43694b598e22 0x1b4e2c0857d1926 0xeca5cfc6130d91 0x115c0858da103c6) (w 0x16ac37187ef0c6a 0x1fc4356832f0756 0x12342aa8ad70f72 0x2d6458c89428217))) (q (q (w 0x254466489be865f 0x223a197c32f08af 0x26ea58ccd471c46 0x21a458c80c9095e) (w 0x1b2a257c5ab0756 0x2d6635a8b19946a 0x12bc5d2c54f1369 0x38e2257c00116b2)) (q (w 0x1a7c0604b598656 0x18bc4dd40c18756 0x21a449481110182 0x12341eb86e301ea) (w 0x2e942d586a9095e 0x28d451c89808183 0xcbc00980010182 0x153c4e840c19532))))) (q (q (q (q (w 0x2e9e30689d0895f 0x2ea60e6832b0721 0x2a625acc1cd16b1 0x12be060870d095e) (w 0x1fba3afc75f1b41 0x42c1eb86e30da6 0x1fdc00986a90b56 0x2b5c3dc87f10f6a)) (q (w 0x9c2578555091a 0x9fc1c7410b8182 0x12ea257cb5906d2 0x345c46044bb9aae) (w 0xa0c13f81f91bf6 0x42c25d8b0e8da7 0x26d2060ca990182 0x22ea085ca990c1a))) (q (q (w 0x7fc3178b1b180a 0x252c29b80f50202 0x16ac1eb86e317d6 0x1fdc50185b30d52) (w 0x12341d584ad0f6a 0xd6225dc0c30d3e 0xb44131818f0646 0x37c446989fd19c6)) (q (w 0x1ab4147810705da 0x1ef4397874d0f06 0x24a4371c7b51406 0x30c34f848d095a) (w 0x42c6088ad78026 0xcbc1bc83ab0976 0x260400980c11532 0x67c3a188d28217)))) (q (q (q (w 0x16d43728e39101a 0x27f459d84ab062e 0xbb402a86e315ae 0x304449486ad051e) (w 0x1234085861712be 0x2a6419783790d3e 0x15600980c10186 0x30409a8b471531)) (q (w 0x304437181808217 0x1554255810b0c2e 0x123406080c300aa 0xcbc1bc80130d3e) (w 0x1cfc44840559532 0x2b0c30989b28183 0x60602a8a990217 0x271a060c0c11255))) (q (q (w 0x37dc0c080550e1a 0x6dc4e540559532 0x183430989e513aa 0x128c1ff852d0d9e) (w 0x12ba0c0c9bf098e 0x153c4ea44af839a 0x263c34f89e5036e 0x12bc44e80c91aae)) (q (w 0x9141ac44bb937e 0x1b222dac2d104c6 0x6044c786cf8c2e 0x272c25d88770186) (w 0xcbc02a86af173e 0x15654c80130d3e 0x6061f083dd1829 0x2a62197c2030ed1)))))))) (q (q (q (q (q (q (q (w 0x15602a84ed15a2 0x27ca1eec61517b1 0xf843db44bb9192 0xf7c4a746e38406) (w 0xdd45ad46e590ea 0x278a464c6b70c9a 0x2a663ee85a90902 0x18542c54ad794ba)) (q (w 0x29742c18a988b17 0x2c342ab88bd109a 0x226c0cf81c903a2 0x2a66246873f165e) (w 0x22f4587c5831a49 0x226c064855707be 0x2a6449a8561095e 0x21d45668563129e))) (q (q (w 0x154009869f098e 0x27843764b1b8002 0x318a4f0c63b0776 0x116c21e4b478af6) (w 0x1f2439789fc96b3 0x2a7467184bb06f6 0xa3c35682f70186 0x1dcc469437b820e)) (q (w 0xa3c17b81b31b92 0x17b418e89fc91a7 0x2d5c1a78351155a 0x16045068b270e8a) (w 0x1e3a18ec1bf1a96 0x91411b434f8af6 0x22f217fc2ff048b 0x2b5a1a8c583168e)))) (q (q (q (w 0x213444d8b0d0aae 0x67c24681cb038e 0x65256bc351165e 0x10825a3cb2f0dae) (w 0x2eea210c135098e 0x1de45abcb4701e2 0x108444d85571732 0xd4456b88bd0202)) (q (w 0x4d426380c30d3e 0x370c13f803e86a3 0x1c040e3833f071a 0xfe1b58c270d6e) (w 0x10862ab81b5164d 0x15ec2c1803f1179 0xd343e9838c95af 0x2a7425d819f037a))) (q (q (w 0x108444d833f15ae 0x1584147810705da 0x253c5668351126a 0x131c58d80c30ac6) (w 0x4c34f8001091a 0x1b4119435180aa 0x158e38e877c8977 0x10e425681b30879)) (q (w 0x1f043a68a5d027a 0x123469f8a1f0f92 0x271a21ec2f70d3e 0x355c42d471d8fa2) (w 0x1b344c547d39246 0x1b363e986b510e6 0x2a7651a8a850fa5 0x542566cc111251))))) (q (q (q (q (w 0x1f043688a5d13ee 0x1aa42468d3f021e 0x542087c5ab0756 0x29744fb82a90da2) (w 0x28ac323809c82a3 0x43c0a887f917d6 0x1aa424683ab0b56 0x26ca04ec0cb07ae)) (q (w 0x274154c9290fa2 0x191e4dd8ba5004e 0x1fe45a086551455 0x16ac4a581510f3a) (w 0x191c15486558756 0x2e9435483d71376 0x1d846494647891a 0x3ec08283e30ff2))) (q (q (w 0x16ac08781e302a2 0x1a7c2468a810756 0x4161eb86a90186 0x4042c385890879) (w 0x15ec5d2876d0186 0x1541a886470dc2 0x414154443d8026 0x132c3e08a5d0872)) (q (w 0x10f45d286a907ae 0xd44009848d0c8e 0x1c645d342a980aa 0x24b221ecc110873) (w 0x27a221ec43d0a9e 0x3d43e080db169e 0x16ac087809d02a2 0x36e354848d0756)))) (q (q (q (w 0x22ea38ec7190e39 0x6dc2bd85831a72 0x14b438e80db104a 0x131c25186b50d96) (w 0x36e21e83ff0d3e 0x24cc495809d0ca9 0x9c06d86af173e 0x10f41eb86a9091a)) (q (w 0x1abc4ae892a813b 0x14b45428885020a 0xaa421e809d026a 0x4c26384a307fe) (w 0x2a7204ec05506a2 0xd4400086cd0e32 0x2c0c37840db813a 0x2bf444f8922820b))) (q (q (w 0x2761a8809d01b6 0x32fc2bd864315cd 0x5443e087f9162e 0x1ab424685ab0756) (w 0x26ca06dc3d70d5e 0x36c08541b7973e 0x45d286af1632 0x42c21c8ac28217)) (q (w 0x4c02a8351013a 0x2e7c38c89c68553 0x42c15480db0d5e 0xd440098055013a) (w 0x355c38c898a8553 0x10f638c88728873 0x15408582a90872 0xaa6009809d06a2)))))) (q (q (q (q (q (w 0x1ab434f848d0639 0x30c163888505d6 0x14da175c10706f6 0x12b4255819916b2) (w 0x1df43c08a5d0f8e 0x1abc613834d1be2 0xdec469857b05d6 0xb1c44282a90186)) (q (w 0x4c34f848d013a 0x1561a880550dc2 0x27600086471539 0x66642d852d1509) (w 0x542060c0c11289 0x1d7a0a8c5ab0756 0x101c4f48c9308e2 0x5443ce87c10ff2))) (q (q (w 0x12342d5810f0756 0x43e1eb86a90026 0x1e44586857b0f09 0x4c246810f0182) (w 0x119c55f86508183 0x1e3c36b86fd0292 0x1abc1b28a8517f2 0x184c060892d128e)) (q (w 0x128c1ff81991586 0x2742a78027098e 0x1f465b40c18026 0x2c34421858314ba) (w 0x67c0e888ad0aae 0x1cfc59783df1112 0x2a1430b852d127a 0x27406087d31822)))) (q (q (q (w 0x4c24684c70946 0x3062b883d8813b 0x2e62087c4af1289 0x32458741518b06) (w 0xf7c44888b50aae 0x37dc06d8945021e 0x27435680130d3e 0x2c34257889281b7)) (q (w 0x160c26787c114ba 0x251c1ef8703116e 0x153c009848d01b6 0x2bd404e86ad058e) (w 0x36e26384a307fe 0x297458684af1111 0x4442c184cf0f82 0x355c49e83df115a))) (q (q (w 0x218a087c6ad091a 0x4c06d810f113e 0x4c04e810b013a 0x36e44f8888813b) (w 0x71c54f84230715 0x43e09a8b4a8217 0x133c2a48a8f0f91 0x30c34f848d1732)) (q (w 0x16742b141998d5a 0x1bfc1a68a0d1be2 0x1b5c35781990af6 0x1ab4061869f091a) (w 0x276087809c8553 0x66c175c549146d 0x44e08986e28337 0x26ca18ec26d1549))))) (q (q (q (q (w 0x22421bdc9b5182e 0x224a1ecc893182e 0x2be2211c889118e 0x10e6431886d0c16) (w 0x23a2238c5290c35 0x7e229bc6cb0a52 0x167637f85639ad2 0x7e2323c09d10ad)) (q (w 0x2b740e6838b1072 0x108e2118655867e 0x174436584710d91 0x73471844238846) (w 0x22246b4833f08e3 0x1abc36584230a52 0x7e432686fc8847 0xcfc44986cd9776))) (q (q (w 0x332371c6d7067a 0x29c443e8add04a6 0x16cc23883d88e07 0x1b8c53887030c7a) (w 0x7e429e8c2687b3 0x186c6b484710ae6 0x11c636488d1146e 0x128c1ec85d11a36)) (q (w 0x274064842307fe 0x14f46c746e38d5e 0x234451b85730862 0x1abc29b47038dae) (w 0x10c71d81748a6f 0x1ef41a6836b0f06 0x152429e84ab0dfe 0x128c4688a370ae6)))) (q (q (q (w 0x1b5c34f86e1091a 0xcf436688f28e3b 0x1b5c1ec81710e3a 0x309c67987b487b3) (w 0x23bc43e81f9161a 0xf5c238833d067e 0x128c1ec85d10d52 0x1b8c29b83ff091a)) (q (w 0x14de32386af013a 0x1b5c37e8467184d 0x27429b88e28c8f 0x9640a683308a6f) (w 0x7ec0668ba10a7a 0x29c446886070ae6 0x5c452083390e06 0x1b2c361842314f2))) (q (q (w 0x5ca0fdcac30d5e 0x21fc35685830222 0x26e46f4890d121e 0x5341a6853d058a) (w 0xe441c48573033e 0x334129825915ba 0x28dc23885d10c0e 0x14a43708a7111a2)) (q (w 0x7ec56186af0d96 0x67c53241738946 0x24441c7847b13d2 0x1bf4326826f122e) (w 0x2eec0fc80b70aae 0xcfc19c890d10fe 0xd040fd8173067a 0x123425186d70d5e))))))) (q (q (q (q (q (q (w 0x238c29b809d0dc2 0x2acc58641fb813a 0x27ca198c69f0192 0xe5429d44239446) (w 0x14de19c8c2288e3 0x48a29dc27305bd 0x184429641238a7a 0xaa608382a88d9b)) (q (w 0x1aa413980991425 0x14b430588f30ca2 0x1b240cf86fd0c8e 0x2fe41b2857b0d96) (w 0x1b5c15488e102ea 0x131c25180c30086 0x7ec09a809d0dc2 0x182c46e87028133))) (q (q (w 0xaa6296825904a6 0x1b3636486cd1705 0x1b2c36682a90c81 0xce436488d114e2) (w 0x128c04c88df118a 0x4d404e86e1098e 0x27447786af03f6 0xf6204cc09d11c6)) (q (w 0x32450f89cd0a9e 0x1b2c29489870d3e 0x2644a48655112a 0xce45078172813b) (w 0x155c04e81739226 0x25243658655112a 0x43c47a409d8132 0x27604c809d10de)))) (q (q (q (w 0x2f4a087c3ab1295 0x270c5cf83d90d52 0x2c343da87f7021e 0x19544c388950192) (w 0x187424686cb0a52 0x2644a486210c3e 0x7ee1398650821f 0x1bf4323837f0d91)) (q (w 0x24bc45c8c3914b2 0x1b5c07a81070202 0x1b2c08781728553 0x252404e82a910de) (w 0x1abc04c89b70132 0x16dc25640999a9a 0x1f043978a5d1676 0x123408389f30f92))) (q (q (w 0x1caa04ec0c30d3e 0xd342e9838b033e 0xacc6f882d1062e 0xa3c1768903002e) (w 0x43e061869f020e 0x20aa04cc6af0131 0x29c451b844d0a7a 0x2cdc323864d1776)) (q (w 0x5ce6b481f9184e 0xd4447d42a98d6e 0xf6604c800106ff 0x5b62e5816d0b9d) (w 0x160c52e8481196d 0x22f45868557109a 0xf7c44d819f03a2 0x21d424684af17f6))))) (q (q (q (q (w 0x26f404c89e311f6 0x18044f144818132 0x1bc2a345b79392 0x29c422688fb0c82) (w 0xce42f88a410552 0x173a2e5c98d10ea 0xf620fbc3c303ee 0x120448c89d30b96)) (q (w 0x7bc01545cb8132 0x23ec4e485af1ab2 0xae1ff85f10c02 0x246419c85cb13c6) (w 0x26425189d30902 0x49c538448187b2 0x193429a8bbb0a7a 0x7e46138b370c8e))) (q (q (w 0x21cc2ff886b1ad2 0xf64370886d0d6e 0xa7c53b41278902 0x172e4bc82308a6b) (w 0x34003839d02d9 0x309c323853d0016 0x28dc538844d0ac6 0x17c467e85af0d6e)) (q (w 0x158c39a8bba8d9b 0x892366c6cd19fa 0x3d45f184cb07a2 0x160c3da88d91406) (w 0x22ec0648557161a 0x1c4c352848d1132 0x17fc4d9422592de 0x12bc11284cb9376)))) (q (q (q (w 0x14f41d3422587be 0x1adc2b18a37184e 0x894381c3df0dc7 0x19342f34225898e) (w 0x7f42d786b70bcf 0x25e459c8bcd0456 0x89419e832d1776 0x89615385f10d9a)) (q (w 0x8944da871313a1 0x49e24083d9024e 0x7ac4bc8b390455 0x8962d78ddd03de) (w 0x309c32381c9026d 0x158c35b8a411652 0x4de47986cd19fa 0x128c0a5870312c9))) (q (q (w 0x25ec4e0414b898e 0x1c764c2891104d6 0x2ce4483806f0461 0xcf4196833912f2) (w 0xd0409b871d0296 0x17c437084c7024e 0x21ca093c48107b2 0x360c263896f0e06)) (q (w 0x4de1ff860511f2 0x52e0b281150f49 0xbbc14783311375 0x1f5c0ef814b1266) (w 0x25e45e6822b1b26 0x2ce44398899122e 0xcfc196833d091a 0x23e409b8d830672)))))) (q (q (q (q (q (w 0xf642f881270c0a 0x7c430441278902 0x2ce42e541378786 0x17fc38189c28297) (w 0x21bc26388f513ae 0x2644ed8001139a 0x1bc0a541f1824e 0xcf419688f50297)) (q (w 0x2734437898703e2 0x49c4ed80010be2 0x18144eb41f18132 0x49c4ed800103e2) (w 0x276c1bf41278132 0xcc6137865083e3 0x15244de80c902a1 0x4442578a371136))) (q (q (w 0x1a7c43a83df117a 0x2a644de41519232 0x9ac48c8151126a 0x23ec4f185f31392) (w 0x21d409386a903e2 0x2f8a0a8c099131a 0x15cc46c853d0f26 0x245c2ab844d0192)) (q (w 0x160c44c8a71146e 0x26ec36b84af04d6 0xf7c4c589c71176 0x17d4251887311f2) (w 0x49c0a880010bf2 0x7c604c81f082a3 0x26f449a8557161d 0x1bc45e85cb040e)))) (q (q (q (w 0x7c42f888fb07be 0x21d419681270d52 0x226c0648bbb131a 0xce448c869f067e) (w 0x22620f8c09902a2 0x1d410e426b867e 0x2f8c46c407582f2 0x22ec2ab82070b06)) (q (w 0x1bc1ef89bb0b96 0xcb45dd898b11f2 0x32400085f90be2 0x17e40a8887304d6) (w 0x245c09381f10002 0x42fc81510672 0x278a0a8c12703e2 0x23ec1a881f18bf6))) (q (q (w 0x2644ed8151024e 0x9ae2fe8000843b 0x49e0938151043a 0x26f456b84211135) (w 0x27408382ed02a3 0x2d1c4e489350ac2 0x30c47d83510552 0x4d424684c70d3e)) (q (w 0x2644e989db024e 0x2b3c0b28a76813b 0x151a10ec299041e 0x2b45aa8641009a) (w 0xe6c2a4844d033e 0x41c5208a7117f6 0x272434d821d126a 0x246447d860f12ce))))) (q (q (q (q (w 0x2634093848d013a 0x1cd204ec09913a6 0x8765dd833d03f2 0x27604c89d3013a) (w 0x259c4e485f313c5 0x41c0cc42a99232 0x1a7c06181510333 0xbb40a8c107091a)) (q (w 0x2d1c49a82a90787 0x131c47d83510dae 0x2644ed8127026a 0xaa604e8099131a) (w 0x2afc0cf80f51425 0x66449a83d9965e 0x12040a88a448903 0x2eec19e86d703f2))) (q (q (w 0x2464093833f165a 0x2fda0a8c0990672 0x3d41a7804d1716 0x81c55f819f0462) (w 0xbb449a8b2f02ca 0xd444bc85f102a2 0x27435489db11f6 0x2cb45dd832d067a)) (q (w 0xce448c8127067e 0x309a04ec0990552 0x23ca0a8c6b70ac6 0x2c3d742a98d9a) (w 0x24a2240c00d000e 0x5941094609820e 0x31a414c81f703ea 0x23cc47085af0d7e)))) (q (q (q (w 0x7d62f888e911e2 0x17c44f6822512d1 0x29046e6839a83ef 0x41c0cc89170427) (w 0x23e436b8b471266 0x1a443528135098e 0x389417588d88333 0x8960cc81070e26)) (q (w 0x1bfc323844d0245 0x1adc2b18a3714e2 0x2d1c4f689690dae 0x131c15482250247) (w 0x40cc85f9026a 0x1c4c10988ee844b 0x84e34886a5020e 0x84c0fa8b4703ed))) (q (q (w 0x17e409a84c7044a 0x66600081990bfe 0x237c0ba85f5021d 0x1b8447a88e50552) (w 0x6642bd80010d4a 0x2c9a087c127013a 0x37a4061859b0b46 0x15ec348848d0b06)) (q (w 0x26ec0bac10705ea 0x17d409381990dc2 0x7d604e80010bfe 0x7d4109cb4712d1) (w 0x409a84c70b66 0x7d60878127013a 0x22ec01f84211131 0x160c0ba85f91c8a))))))))) (q (q (q (q (q (q (q (q (w 0x1a4409a86e1091a 0x43c0cc857b0002 0x49c083809d05ea 0x2cec2da8df0807f) (w 0x1a9400b89030836 0x221408382f50d22 0x270a00bc28f058e 0x37a20a8c9cd02a2)) (q (w 0x158c6ec4175802e 0x1b5c0cd89651222 0x1a94370815102ea 0x49c17a857b0002) (w 0x245c0cd801682a3 0x38940a885f913ae 0x435282f5007e 0x7d4093809d0332))) (q (q (w 0xfe5a38932802f 0x4d426380170245 0x43c093809d0002 0x15240cf8826802f) (w 0x41c5208bfb0736 0x84c348848d05ea 0x4d426385b319f6 0x3764479410f8002)) (q (w 0x23c436b85f90ac6 0xbd4589417591f2 0x7dc2a4819f015a 0x2d1c5208bfb0736) (w 0x1234263810f02ea 0x15ec3488001026a 0x49c04e8199002e 0x43e10381c2802f)))) (q (q (q (w 0x58a0bac16507b1 0x280c656874b0f76 0x27f43b88777140e 0x1a44352848d051e) (w 0x24442fc891682c7 0xb1c4428163043a 0xce419f8b2d0002 0x34641544199862e)) (q (w 0x70e10e89ec8337 0x1a9417c834f02e9 0x204415087be82eb 0x2afc5e6803d02ea) (w 0x70c0b282070462 0x2eec0cc819b12f2 0xcb419e80010be2 0x5c19c833f165a))) (q (q (w 0x270200bc127013a 0x291a04ec9c70bf2 0x421184050806 0x2b2a0ccc10705ea) (w 0x17ec4e9419b83de 0x66c4e3402b8056 0x70e1e189348337 0x2d1c10e81f113a5)) (q (w 0x246447d83510386 0x1b5c4ed8135098e 0xd4401589e28387 0x276c0e1833911f6) (w 0x5c09380990946 0x1a940a881988057 0x180c2fe89170186 0x5c01580010c0a))))) (q (q (q (q (w 0x4d42638123024e 0x5c30288f9024e 0x58a091c02b0002 0x54606182c7110a) (w 0x2eec0a881751265 0x30c0918317067a 0x181447c8127122e 0x48e0158001002e)) (q (w 0x23e409183390335 0x430286030be2 0x128c00b83ff0056 0xae302894c802f) (w 0x179a091c2ef1b39 0x49e35b82411672 0x313c0a8c3bb1601 0x49c151868d0942))) (q (q (w 0x4dc3d981eb0bca 0x251c1ee86b70b5e 0x25342ff85f9128a 0x238c015893d0dae) (w 0x5c4a780010be2 0x17c1f740178132 0x26617d8c628057 0x2c0a09bc1b3111d)) (q (w 0x58e1a383b70c9a 0x5a0bac65116b5 0x23bc0ccc8f90e32 0x70e2998c628337) (w 0x7ae31d85710dd9 0x5d20f8cb07099d 0x1aa460141758c8e 0x7de183834883eb)))) (q (q (q (w 0x1bd2109ce150dd9 0x89658182410c7e 0x1d0a0b6c3c902d9 0x191470742a39b12) (w 0xbae2c78d8a8553 0x1be21a7c6011add 0x146c70343b78d26 0x48e34981228787)) (q (w 0x314216ec39905b9 0x1aa465f43998d3a 0xe561ca8c668793 0x1cea1ecc6bb1a1d) (w 0x13c442f4297852e 0xfbe3558a6a87bb 0xc0a0a5c60f0295 0x142c31543038d5a))) (q (q (w 0x101614c8e168807 0x60220dc4ef0fdd 0x3fc5954181872e 0xaa630f82a8872f) (w 0x284a210c6a91935 0x2ec01d442389ea 0x2160d180848077 0x2a1a0cac1950bc1)) (q (w 0x17dc1e44533868a 0xa5e24a82968793 0x2e7201dc5010075 0x261c02a459b8756) (w 0x66c56185f10c2e 0x7741c8419b802e 0x1d9c4de41dd8dde 0x17622dac0170b47)))))) (q (q (q (q (q (w 0x311c04c45e19942 0x6cc09e40998dae 0x17fe39887428bcf 0x2142301c2830c81) (w 0x1eda0dcc1b9037e 0x41c35687d90ce6 0x13bc27889808c57 0x1b3612c82c48c8b)) (q (w 0x2af20ccc4ef0331 0x338237cc59706ea 0x1c762d786070c96 0xdda0ccc19911dd) (w 0x1cae6bd8175060e 0xf5c34d83ab086d 0x275c4e689c308f6 0x15430e8621136e))) (q (q (w 0x2b0c2f8860d0c26 0x277400b81990336 0x66e5778a3e8333 0x66457881990b69) (w 0x16d667a88e88333 0x1bc204ec97b0139 0x262400b46818d02 0x49a00bc19909e6)) (q (w 0xdb453b8689053e 0x1bc4c54127841e 0x17e44c2419990e6 0x5c47544f39316) (w 0x3ec50a813c8e63 0x134c09e40fb892a 0xabc0f1829089a7 0x462148c69d064e)))) (q (q (q (w 0x191a193c5650ad6 0x15bc6b0473586ca 0x1cfe10e8a368e77 0x1d7e36b88e71439) (w 0xe42174c28d05d1 0x304218ec38b063a 0x15ac41547618c1a 0x15ac007476d8aca)) (q (w 0xe7c44347858aca 0x112c25e43a38746 0xea423984408f4b 0xc842e344418c62) (w 0x18a446847b38632 0x16442678b910cc6 0x22cc69786470af6 0x280c6f88861069a))) (q (q (w 0x1d143a18aad140e 0x18a614781070d5a 0x182e358860b15c5 0xe72082c56f0209) (w 0xf1c1e2800b001a 0xf1e19f831c878b 0x4123e3c7430281 0x2d723e9c6d71192)) (q (w 0x10ac2cc47d9820e 0x124c26747ef884e 0x209624a8e049023 0x12a053c115014d) (w 0xfd61fa85ef08d6 0x209e06980e3101d 0xf8a41cc3e30f65 0x2d63d980b5018a))))) (q (q (q (q (w 0x23ec037860f0465 0x1904129825910ea 0x1cfc0b98a710ad6 0x278c38c894f043a) (w 0x13e427d898d0d6e 0x1c6449e484389ee 0x13b4417884290bf 0x25dc10485ca9087)) (q (w 0x218603786f30c2a 0x29bc43fc67d074d 0x2eec43089050856 0x1d7c51b81f9065a) (w 0x21861ef86d7098a 0xefc30a8da7083d 0x194c2eb48878ac6 0x1dfc4fb87fd0b72))) (q (q (w 0x1dfe2d585f30efa 0x1d444fb89ff00e9 0x1cc12647518d3a 0xab406283e30b8e) (w 0x16e43fa875500ea 0x176432c865307c2 0xd543a887f90bae 0x26c3bf82d505a2)) (q (w 0x8241d283c1073a 0x118c13d841703fe 0x193c6d3870108d2 0x2eec1c0838504c2) (w 0x17cc34e8453062e 0x936088828f0b56 0x1d642dd81e30101 0xb543be878113ee)))) (q (q (q (w 0xe24114834d03fe 0x1904121825304b2 0x4441268a710c5a 0x1a744438bfb051e) (w 0x1cd2040c5ab0be6 0x20449a82ad8d76 0x15ac3b688871392 0x22f40e8884d10c2)) (q (w 0x23ec1ef806f17f6 0x276c43a8027098e 0x253c0c9889b13c6 0x1de44f187190b8f) (w 0x13ec276898d13a6 0x169c27b84f90b4a 0x167e4ee88430b3e 0x29d4323825903f1))) (q (q (w 0xce45388c4d058a 0x278c2d3c719129e 0x5c43a891914fa 0x167e2cf84f909f6) (w 0x196643987190681 0x167e2768ad10b3d 0x67c4e987790b8d 0x171e47d894f17f6)) (q (w 0x183c1f48cc315cd 0x160c2e386b70c96 0x1bc45e85490eda 0x253c47d83df10c2) (w 0xe621f4c135098e 0x124c23c8181018a 0x2b6c41284cf0b52 0x207c3978a030fc2))))))) (q (q (q (q (q (q (w 0xbbc1db8821102a 0x1a944998be3051e 0x31645d858313ae 0x1fbc1d385651209) (w 0x1b5c35d878f06ca 0x7f41c287968303 0x13143af8a3712a6 0xbbc1db8549102a)) (q (w 0x6044998be3018a 0x185430789c713a2 0x1bc15384c70be2 0x160c0cf81931132) (w 0x74442583df1176 0x2d9c482447997f6 0x60406285490426 0x1b5c263809d138e))) (q (q (w 0x3164e881931132 0x221c20f84430911 0xe0c5764213877e 0x15942b583a70c82) (w 0x1adc10e873f14e2 0x212c23c8213018a 0x2fec037819f03a2 0x1c4c4a688f907be)) (q (w 0x3162cf84c707d2 0x84e2b284990979 0x1d9a1f4c63b1439 0x13411744438e2e) (w 0x34f4205847983be 0x1f140ff89f70f3e 0x13346e586530f82 0x16ac49a81110842)))) (q (q (q (w 0x272430c81810d3a 0x110c4a7859f098e 0x17ec45e858308f6 0x26344e983d713c6) (w 0x84c43f84bc8913 0x101c2d483a50a92 0x1f14501879f0fb6 0x44411f8934898b)) (q (w 0x35a426284cd01ea 0x17ec1eb84890ac6 0x11ec2cf84c713a6 0x67c4f180c5131a) (w 0x22f42c1894f17f6 0x110c09a88fb0dca 0x2141a784ce8b8f 0x90c3ad89f71406))) (q (q (w 0xd343f287dd0fb6 0x191c2d486410222 0x15242b58561126a 0x27240c08a71189a) (w 0x1adc0b9821d0e7e 0x7442c1884d0b8e 0x1b945fd88bd033e 0x9c2cf84c711f6)) (q (w 0x263423d89db026a 0x64c44d89e3018a 0x5d2013c443129e 0x1db41f4434f84e6) (w 0x2b6a17dc59705f6 0x24cc5f183b71762 0x20c21f4c8bb0b06 0x12641098abf1a82))))) (q (q (q (q (w 0xd941d381750aca 0x27441eb83e90d76 0x171e1ef84c71b06 0x24cc3ef8819076d) (w 0x15240c0896f0b52 0x171c10e873f0e06 0x7442c1884b00fa 0xf7c5fd88bb033e)) (q (w 0x253447c898b098e 0x167c06280270e26 0xfbc41c40278886 0x1fdc1cc82b30606) (w 0x1d143a18aad1406 0xa3c176831101f6 0x1a742f985ab126a 0x25d426389c90302))) (q (q (w 0x226c05d89e313b6 0x22f43bc89d30326 0x2ddc2318700818b 0x5444158da7082a) (w 0x185410983a70cf6 0x160c0628563077e 0x226c0da84c7117a 0xc841ac40fb8326)) (q (w 0xacc6f883ef06b3 0x1d0c5568a070fee 0xa3c176813d0e8a 0x17cc34e80bb020e) (w 0x65c55f44158b56 0x1aec597878f02ea 0x369c41545c786d6 0x1c0433d8b7702a2)))) (q (q (q (w 0x185417d8213184e 0x24d420a89c9077e 0x3ec0c3836b0b8e 0x6d44f189db098e) (w 0x274c4a781931136 0x3142b184c481f7 0x131c45e858313f6 0x11ec0c9889b036a)) (q (w 0x274c1eb89e30bf6 0xbec72488da898b 0x105409e89c90e86 0x171c49a810705da) (w 0xf5c262818706d6 0x274c07d898d0bf6 0x6d405d89e313b6 0x3ee4a781931136))) (q (q (w 0xa8e09e857b0545 0x41c1768ae7069a 0x313449a864b0c8e 0x3ec35b821d16ae) (w 0x226c0da80bb098e 0x23ec43a894f0326 0x3ee01384430b3e 0xacc6458317007d)) (q (w 0x280c4fd8a170ba6 0x1d0c68c8aad140e 0x160c188803b0e8a 0x1a4c35284c70202) (w 0x274443980bb05f2 0xb4419089ea807f 0x281c0918df105f7 0x4f43a28743155a)))))) (q (q (q (q (q (w 0xbe43528107051e 0x171c47c44c58176 0xfc45d84c51266 0x64c44c81b513ae) (w 0xa8a01fc873129a 0xd341b589330fb2 0x192c323873515ce 0x1cfc2b2856b1976)) (q (w 0x2ec0da803f0d6e 0x253417c81931132 0x9c07d871310e6 0x48a013c59f0886) (w 0x3ee177813d0ee6 0xaca151c1e10e4d 0x1d0c5568a0315ee 0x6d405d813d0e8a))) (q (q (w 0x1316147810705da 0x133c50b86630565 0x1d143a18aad1406 0x1a2c170467b827a) (w 0x390c1db47038cfa 0x1b4118475185de 0x2cbc3acc20703a6 0x131406289350c2a)) (q (w 0x160c26388750a5e 0x64c44d88bd034a 0x25e45dd821d062e 0x12641d34767865a) (w 0xe942a484c30cfa 0x1e7c3ed84070b52 0x44426687c51406 0x5340a4823f126a)))) (q (q (q (w 0x2fec23d85fb07ae 0x274c0fc87671462 0x5c263821d067a 0x22f40d2858313c6) (w 0xad23b3c1931136 0x77c5568a0315ee 0x36fc21987450e86 0x185414782ed0c8e)) (q (w 0x2ec06289350ac6 0x21d40ca852f0202 0x64c44d86d7098e 0x28dc25b8c4d117a) (w 0x280c08884cc818b 0x16a411f87db126a 0x11ec1eb81491ad2 0x14945188bfb0912))) (q (q (w 0x278c00b89d3018a 0x226c45e81a50b06 0x1d9c51b85490326 0x1e02062c59f004e) (w 0x4446f882ed1736 0x8a43c18342832b 0x2fec2d4814f0fca 0x65443a8a3308f6)) (q (w 0x94c12c828f0222 0x1cd4320834d126a 0x31435b81730c8e 0x29c462685490ad6) (w 0x167c00b8767146e 0x6942c189e3004e 0x3160c9889b117a 0x1de42b081730301))))) (q (q (q (q (w 0x31626380c50d42 0x309c3a28ae50865 0x15ec09e8615077e 0x41c26282ed1392) (w 0x274c2e38935082a 0x278c4ed8317043a 0x6d405d836b030e 0x64c44d83790dca)) (q (w 0xc540b48a6c82e7 0x18542c582410832 0x274c20a89c91ad2 0x19fc35b864f08ca) (w 0x191c6d389350e02 0x313404c84b70b2e 0x226c4ed86d7146e 0x1b941b581870326))) (q (q (w 0x1de40b9409986f2 0x6d42978099043a 0x131c06286e507be 0x226c1bc80270b3e) (w 0x26647d89e30326 0xfa2062c379007d 0x27444c58bcb1b06 0x131c5fd8149047e)) (q (w 0x5a60628525067a 0x32ec6c182ad07d1 0x131c4e8898b1796 0x15942b580c50a4a) (w 0x31647c8169146e 0x6544b7852510e5 0x6041a689330ea2 0x8742b286e3074e)))) (q (q (q (w 0x1adc44c88bb0e7e 0x3160c984c7018a 0xde401f83df11f1 0x15942b58cba807f) (w 0xfc35b873f0c8e 0x26438980c506d6 0xeda013c0270b3e 0x2cba01fc111177e)) (q (w 0x19c45e240998576 0x1c5c5be40c58916 0x110c4a74169804e 0x9e013816902e7) (w 0x1c4c48b839b11f1 0x1adc2e989d082d3 0xd3433183a70d8a 0x362440f84cd099e))) (q (q (w 0x1d0c3a58a0312a6 0x1a9426382f5027a 0x24ca0c0c8bb0202 0x39432c8181055a) (w 0x15ac65d8169015a 0x29040d285830aca 0x64c48b88991176 0x1c4c013859f0dc2)) (q (w 0x5a63898717129a 0x308a0c0c57b0b51 0x23e215dc3390b66 0x271c6b482411bba) (w 0x191c380864f0576 0x15942b58cbb0b2e 0xaee1b589171482 0xaea1a1c1e7057d)))))))) (q (q (q (q (q (q (w 0x25340b48713004e 0x169a0b4c7170e26 0x13404a42bb81ca 0xfa60b488fa877f) (w 0x84412e84830c31 0x8cc11481f90ac6 0x16404389f50712 0x3b40e989770512)) (q (w 0xfa41cd8e2f01b2 0xce45388c4d0576 0x2dfc22189e3129e 0x21e0b480271232) (w 0x31343238b3f11f5 0x110c4a7833906d6 0x21c01381691232 0x21e0028cd4804f))) (q (q (w 0x215a0b4c6111bc5 0x21b215dc87d098a 0x23821f4c893098a 0x25215dcb230576) (w 0x2e4c098803d00fe 0x2f0c16f81d30542 0xf669787ef17f2 0x121c01e8b9f0575)) (q (w 0xc5c139826f02d2 0x28dc48281751b86 0x1fbc2b2873f0ebe 0x37ec1d386470af6) (w 0x64c36b84c71a5e 0x2b0a01ec6af1af2 0x2b4203fc5630c36 0x1fe03f81318a46)))) (q (q (q (w 0x1f440d81951069 0x10e2017c02f0b52 0x16a40a0887308f6 0x25c04a819f009a) (w 0x1e043a587e1005e 0x2284088834d1436 0x1fc2e8860b0086 0x29c412e82530a92)) (q (w 0x11a422f81f91776 0x33c42b284c70b32 0x1b5c0c986af1af2 0x201a017c03d06d2) (w 0x1fa007c00f032a 0x3c455407f8c96 0x3e00680070016 0x3c017807f0e65))) (q (q (w 0x33c42b2836511c2 0xda45dd88d10dae 0x1abc6bc803d069a 0x17a2007c5790326) (w 0x21cc436886308f6 0xbb46c487c6805f 0x41c429402f805e 0x16a2017c02f0222)) (q (w 0x2ec23d813b05ce 0x216c44089230202 0xbe0178933114a 0x229445a8415116d) (w 0x22ec43c88b910a6 0x8a4026802f0b06 0x1a3415280090436 0x16c429184b3033e))))) (q (q (q (q (w 0x3c2a78ad117f6 0x29c42a4825904a6 0x7e42b18bbb19e2 0xd341b2836906be) (w 0x64c1bc86d7007a 0x237a007c6af1af2 0x1594482802f973e 0x131c69783a70fde)) (q (w 0xf600786af0dae 0xf5c2d48a4313f5 0x2b444888a2d08f6 0x33c42a488df0a9e) (w 0x245c0d5803d06d2 0x3c05b88a31686 0x1b0c00b86e11af2 0x84a007c6af0dae))) (q (q (w 0xf62938b750b86 0x1cac18480d70549 0x170c303868d0986 0x28743578ac30b82) (w 0x5d203fc6d70de2 0xd246bd829f1186 0x217204bc6af0dae 0x217c5e540b7887a)) (q (w 0x35e02689f907ae 0x5a64e88719128d 0x2b426185c31585 0x167c08081ab0cf6) (w 0x1b5c37883170932 0x159450e803d016e 0x5a435480270d5e 0x229c38c88ba84bb)))) (q (q (q (w 0x25c0b1825c8577 0x15ec15d807f0086 0x2414378875f0932 0x159436b8d2f0fde) (w 0x3c35784c7074e 0x8b204bc59f004e 0x2b426185c901ae 0x5a4139826f0cf6)) (q (w 0x167c26381751646 0x2874697857b16b6 0x40436b86f1062e 0x184c57187d10356) (w 0x2d2460b80270d5e 0xf405b80970fa2 0x159424c8a1d120a 0x131c69783a70fde))) (q (q (w 0x3c15d86af0dae 0xdda01ec59f004e 0x247204bc2390476 0x9a06bc9330e32) (w 0xdb44b0422d9bc2 0x97618386af0fde 0x122c35681f11be1 0xd342c1807f01ae)) (q (w 0xaec11680b70202 0x1d7c378825d120a 0x9c2cf800f007a 0x1d7c1b686d7098e) (w 0x7dc066407f807a 0x97638c888283e3 0xc1e5b082e78176 0x19ec09e866b155d)))))) (q (q (w 0xdde18b83070693 0x105665d8719189d 0x22646d8831f0691 0x10c5af8349929a) (w 0xaec2c181010356 0x8b405b807f0ade 0x10662cf8027001e 0xf5c3a18a0313f5)) (w 0x13451784338276 0xddc183822905ee 0x160c00b825104aa 0x95611c81ab0202)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,5132066188245857885061810634817623),(9,6235476935654773530676),(11,16979255381),(14,126458736918671),(16,515044718053547161499015979150),(19,1139547059461562455),(21,571997214891512034342143697031),(22,959372835650085017),(23,1121531562514874420),(27,108203214755541699262603271),(28,20106967047813607907177487843408920596),(29,299616552193145460409961259033),(30,626462042188870380912995131445),(31,2454429081983027260147209089753119),(33,1376313),(35,569517707998579924663146971289),(42,51081027056884454653599809),(43,7969714099905612619911),(46,7969898751338826875015),(49,7969916788280344584325),(53,7969898751338826875025),(58,3166850113202627106908418604445470220431294481),(61,62870636653085369849487502),(62,109957673000977),(63,626464158657604933904690241589),(64,257711909694184621402026253575580182254515328421166573732215873234297692350612600246732300305),(66,389300641935232441916208542080267184160785),(67,1067478469435760787),(68,106115020087441),(75,864796144030818462),(76,76472564846848630387450009),(78,126459139006569),(79,130869245464505973024653331),(83,1040432130579177619),(85,999917878961578119),(89,15089819494548301324294),(90,262463237855265752723526688774),(91,105563317608472),(96,9335047910077265846336),(98,7221082576898040891445736811159588),(99,1040457421158785193),(102,139103523274924),(103,707149264137011296),(107,105565330874422),(109,1121489226417373212),(120,127006546518191),(124,693273020434127527614192189459),(125,2454389457624683023001919437324308),(130,1139548158973821085),(132,702645112270397461),(133,869298093518217373),(135,574473093752453557095543177385),(137,255042247670922653255986462727),(140,119860593524904),(145,11363739317949035880468),(147,1044962119425294505),(151,1139516820744765464),(152,16711852233),(153,65289890352962715876794501),(155,702614322790277145),(163,9150148067694473830485),(165,69822882543159460287029401),(168,9335097462319832735945),(177,1139537712002818205),(178,106115691372716),(179,9224371956933029240979),(180,126456722931809),(182,42041541452770861791971978035911262340),(183,65893578449967793822720146),(185,136352327729249),(186,1139545961091547310),(191,67405731727066671241920652),(192,106393699810843989130215456),(194,1040432131384615062),(200,138004749852849),(201,139102516682909),(202,217903743338447538825424248857),(204,761183661088899096),(205,1139510223205376148),(206,609136020754245087501185441942),(215,711652310518341665),(219,1121531558487687264),(220,702645111263600673),(225,1139522868192993376),(226,725166955476254736),(235,1139545961628442807),(236,1040449724912705683),(237,139104194404535),(238,76473782489595028256030880),(242,7221260810945623479514783197593604),(245,1139548160047816861),(248,76472970670719050752295068),(250,103366958029716727928602697),(251,7084410015749225414812),(252,12953575596),(253,131407076245671),(258,1324087980348203014),(265,1139531116745236676),(267,105014636109975),(270,139103724642493),(273,21763099804354644795244548),(274,9335043405927480148125),(278,1139527813981544535),(283,307041168638452088749129302044),(287,100616858050710),(288,12483674284),(290,307041168638452088749129244700),(291,108202698242201285713911815),(292,107598678058756990325727277),(294,257711909694184620723336111337611223608701776976914207574814345962299511154603290688452010001),(298,12706184262240836331045262737190919833048238112476733437632537),(299,1031427681043259561),(302,864776897946198044),(307,108203214755541699262930991),(308,126941269622481847775969294),(309,544992185599828041),(328,419245490366227134823456305071734728589318),(329,124824616379946375282081811),(330,1022574140041488761575499587639),(331,15827698258648691277843),(337,1900373798700106474921923302502815453519495981161594896388),(340,279808000370424893023302664236),(342,139102114029751),(343,11363464596172608667668),(348,12886278241),(349,105563720261662),(357,107598678099294884866072612),(358,93696104730989123407880230),(361,100062068219958),(366,32039670540121858879045636),(367,104465886920854),(371,58034195234613285529788437),(372,9076653868810755031091),(373,120410953269398),(377,20106967047813607907172984243781550100),(381,28317910111543316023348782718549042040115585851414),(382,126035128804232467466305562),(383,307041168638461097597651427356),(384,127245530462460982172885090),(385,886468435123296014099766763527),(391,855784545857036423),(392,693273021577830175329086578713),(398,1139531664957341856),(403,1139532216055480488),(405,106115557081245),(407,17614360195764928077432756408097587204),(408,131407076245681),(416,684615317376630808),(417,846776247694762153),(420,23112459134002120041014086849539431832688120766486),(421,1135011022027219100),(423,9335160518212442374311),(424,74959636293042663672438869),(428,262462633466178954350228127773),(430,106115691282591),(432,6494042136800291659911),(438,12819292332),(439,12819202207),(445,136896043581536),(447,74957828512123440136380501),(457,1842008532686258180),(458,30225949719762040749342724),(459,292180448775620523464566497305),(460,93091014604860055328292869),(461,1139516820744904852),(462,108311694327940),(463,109411205955716),(464,116008275722372),(465,70126220757662196286144644),(467,9335160506666496540830),(473,1787965337157812228),(475,13872496536165005320245),(479,7674638247921714298889),(481,968391028141875336),(482,1031444175731146949),(483,1139531664957112477),(484,13208364209366677250121),(485,136347831435361),(486,7933005268139679883414),(487,574473094970082794893887996036),(489,119688268305299409180672066),(492,1126030763625996460),(494,31133566511758590756855830),(495,1139516819939516569),(497,1823994134176776196),(498,446504633550722664533097488588155801600025),(500,2564798059285705823693529163119440211825057845),(503,108203030288100962167349295),(506,609136323133350497794323972231),(508,963883583378350217),(509,1035941177416278150),(510,8449514115399096279176),(512,487343502470207877911899766312926108500004),(513,1032472521277227706945060118553),(514,9335052405979573805214),(519,66498779337646440900370566),(521,130307765928101),(522,981897982156210273),(524,626462041819881456243275653173),(525,255046177048825345263880806473),(528,2231322579063310946033274303594518),(529,2393557092255555536847344857432084),(530,15053020595190753755202),(532,112709740839044),(534,1032467685131204875410242707481),(535,113809252466820),(537,140212453845943007804128889610718633164808),(538,120406322233476),(539,19275996696640531701773554442528407620),(544,129661463572743782413180940),(545,16643792961),(554,108203214755541699263078479),(555,16913006716),(556,1765472634030112814),(567,123314603042287727034376258),(568,262470492295739760873408970758),(570,126035128835749417312296977),(571,9261373529272213880982),(572,1044928033422876681),(576,981897982156275784),(578,8523395679932774531204),(596,12544200349672429617172),(599,106114214764697),(600,106114684543129),(605,8560194570494699405457),(610,19608080564318390301049005588619698201),(613,125352446599264),(614,12617996333166656798742),(617,1906764406486890619787100750528532),(625,999917878962077846),(628,7969952822025367494789),(633,1035937873579024456),(665,139100368904339),(666,1040435980078080166),(667,1139546510713168053),(669,1076464776828543126),(671,9076816019291618558130),(672,1044962120431952038),(675,8560158544446727987336),(679,16711999657),(689,139103590424767),(698,138553297895580),(710,262472003637517751443241058334),(717,102762421305909871135760404),(718,9335178536459175706817),(719,1139527810223382615),(721,16643981377),(726,1031445275377049801),(728,15436906723),(730,109962438058089),(731,1117018059967373385),(734,107600485893726007131431013),(735,1376381),(739,9335088435326482718879),(741,8560158547195238596744),(742,19608344260406572546971165953113079881),(749,2231322579062941979623303044972566),(751,1076488417872240814),(752,93998336375069806460190758),(753,139104731250799),(754,1044962122311262409),(755,693273020766173422891324063764),(758,1842030525603495980),(767,84931392511760914035556374),(769,8744783623816507433129),(772,819707914578239511),(786,7969952812676565639318),(787,695755551375809803273168797718),(788,25670443888853709786233940609563604826487001391124),(789,17282053251296826546188015769621938201),(794,107599010100150317097787465),(796,13429788193594314162220),(800,130307430383788),(802,109957136179285),(803,139104731390142),(804,9335178526561893056684),(808,131407076245678),(810,139101174210713),(812,684615319591223320),(818,1121514518205620393),(827,128150638416193211930918962),(832,139103456428220),(870,1067456477927940244),(871,136905708085417),(873,9224493559618781716649),(874,990860094185406516),(889,1031441426146336915),(891,139101979844796),(892,1126035160665809055),(896,15973728446),(897,116011228913830),(909,1751958533056086060),(910,136904701681871),(911,118210453307551),(912,262470492037476332793191841836),(913,8412616116498780954676),(914,14647012062339038109700),(915,28317776302989068642133190450579977017154502541316),(916,9924825742699498405954),(918,3514653),(919,3547445),(920,139102449369175),(923,1139548159443640494),(924,107598678076773038304157764),(925,1139540462392582301),(926,977398225181523992),(927,139103724863681),(928,7969961813278951940243),(931,313089687428491125451924044312071721353238),(932,99437395434389155948429320),(933,3514649),(934,3547417),(935,609123627825693951110115786888),(936,299612924825390811113144623135),(937,689132664120836148),(938,3547421),(939,1108016912255041711),(940,38551689095232147871599465099064213656),(941,3547423),(943,16980345005),(944,136904701305001),(945,14499618272979467206722),(946,1121515609998917656),(948,262463237744553761983627837444),(949,1071983720276615337),(950,9335169515514951745656),(951,824258248953725061),(953,2531609),(957,84931318742799567664070676),(961,3547447),(962,9335047913926496059420),(963,702645111196655637),(964,990910129817329812),(965,869295345141883030),(966,3547457),(967,139103120662711),(968,9335079444064575684662),(969,137453853221047),(970,80273342496875),(975,3481929),(976,3514697),(978,8744747601617900683469),(979,126035018231867610875183154),(980,14610298737421724516418),(981,92368775725188),(982,1026940575633997924),(983,900800198816596040),(984,954843394345042004),(985,14905446626656480772125),(987,1785067471473744751977227037753366),(989,3514709),(991,139100503294127),(993,1004424227167240348),(997,1134987379439861884),(998,1067475722066100380),(999,9076667382909313130665),(1000,136904567087273),(1001,1139537713613234333),(1002,846786653761943454492976930847),(1003,80273342496880),(1009,963850593599782998),(1011,819735405523927094),(1012,1035947774888738918),(1014,1032474637598514425730978979908),(1015,122609909473438),(1016,3481957),(1019,3383655),(1021,3449191),(1022,3481959),(1023,13909390023763541147686),(1026,12101964889459450839107),(1027,981897982155882520),(1029,972865490711134341),(1030,124826092412252981700476978),(1031,80273342496864),(1032,103367511432040588549742614),(1033,657604719426961424),(1038,8389599328),(1041,9298059812248247607377),(1043,959350843269759072),(1044,3416445),(1045,1117012568181407864),(1047,16711999704),(1056,16912220225),(1066,13208413748962577801223),(1071,900825486174462024),(1080,725166958697775132),(1085,136904701567177),(1090,1491011),(1091,5132016671551718825945570815058056),(1099,137454927143102),(1103,16711753897),(1120,137455665397950),(1125,36573991003988746660413476),(1126,93696104744499372198453273),(1127,99135754568056224505602065),(1128,16980222140),(1130,107598678058758090038738980),(1131,1139537164461859022),(1133,1022571721747150195846537592854),(1147,7933005268139210096788),(1154,1139548159980830924),(1162,792726454290939941),(1167,8376892688969619483514553105850423),(1168,2454463747326441678224943078383636),(1176,8458230324885248585012813404741705),(1181,1031423831812767891),(1194,100617260728470),(1195,981901280825409620),(1196,125358553636981),(1200,76473634888614243275817118),(1201,103366643851428),(1206,574473397570472579475550011524),(1207,125357748330601),(1209,2150175607069896720337864199553028),(1211,1116972980930379896),(1212,106115355779241),(1217,626473226486911966036520247506),(1220,991297),(1229,684599925623136277),(1237,1139514621720789020),(1250,9335079442971306139816),(1255,98964167467060),(1260,138551887667272),(1262,2039897),(1264,9335097462319430082761),(1271,117661972242521),(1272,846776247090651269),(1274,9334921795542730481829),(1275,3416421),(1276,29319661174406345270697992),(1277,12618009843414641926169),(1278,11363577188362450542617),(1280,972895731106570438),(1281,3383639),(1282,16644022392),(1283,3383607),(1284,93997229354213564211183624),(1285,19607897943394122334570776875350802452),(1286,2393542236369772647757286555721750),(1287,9335029888531192684697),(1288,15973728467),(1292,93696104730989123407880214),(1293,93694961032856553415680031),(1294,16980476124),(1295,287233222348656069942127542292),(1296,999917878962176150),(1298,762606125262424593148619759641),(1299,11363568183911840456729),(1300,7969862721992052097160),(1301,108203214782563847118823494),(1302,8006697641899207491636),(1303,8006751685094735937600),(1305,977347095474798616),(1306,977347096280104984),(1307,16980345020),(1308,136903694819497),(1309,11364045576467592421401),(1310,106115557138606),(1311,846776247426293908),(1312,139102986444981),(1316,138546586148961),(1317,122058073063596),(1318,977365238222078024),(1319,118755309649992),(1320,1126036810940031135),(1321,1126035161202827423),(1322,9335174025162362724533),(1323,93998262389909286474366996),(1324,100616455315606),(1325,100617260621974),(1326,3416405),(1327,103064505213886385210654752),(1328,1049444274347475008),(1329,124522938512046053061689376),(1331,11363739315200122454036),(1332,968378385771675798),(1335,9335025395928628043977),(1336,16980476092),(1337,869283249036443676),(1338,135802303979668),(1341,7969952819276588228756),(1342,9150274193224595308596),(1343,1031442526463664276),(1345,9076622340864785694855),(1346,16711876791),(1347,103366241001619),(1348,117110606307475),(1349,968384434159108228),(1350,1139548159443738805),(1352,19275996696640531701791573239889805385),(1353,106114684674208),(1354,990910129817165977),(1355,104465887019158),(1357,869295344739147911),(1359,106114684543133),(1360,1107989974219931795),(1361,1139548159443640477),(1363,1139528917520195737),(1364,8560262140434176327816),(1365,105015844151461),(1366,3416373),(1368,103065206037019005284663316),(1370,1785062519713513823478733091405844),(1371,977365239832690760),(1372,2924885),(1373,9334903780586948034588),(1375,855784546259771542),(1376,16712007896),(1377,2040040),(1378,9297843613625530097688),(1379,725165861937872960),(1380,139102986403949),(1382,136904767701046),(1384,2040024),(1385,1040442026653720711),(1386,36572293687334791498874900),(1388,7969862734086948462728),(1391,7822320290747717984280),(1392,93091568128783305247465492),(1393,1121531562716471497),(1395,139104731644126),(1396,8389394497),(1397,812122821762973238486863757380),(1399,139100905971886),(1401,93091568025198314727579684),(1402,1121513969188143256),(1404,16712007911),(1405,2793801),(1407,8560081976655388745861),(1409,139100905914525),(1410,9224412492627606724791),(1412,1112515014659842217),(1413,9335160511064878760114),(1414,102762273731957281459183645),(1416,138548666441752),(1418,8412616123095850721344),(1422,11275313249),(1423,136904768676053),(1424,11474298200596664598550),(1425,126456051982423),(1426,16845750444),(1427,19275672138467955724196192034754838548),(1431,1139516820879122592),(1432,869298094457749649),(1433,8154415732221512163463),(1434,103366375415972),(1437,11363577185613537116185),(1438,105561505800288),(1440,812122821652252239999162458182),(1441,869278299288141848),(1442,103366375415941),(1444,864791196093325337),(1446,900799097895395409),(1448,864776896871931929),(1449,1866199586675050582155596822396948),(1453,139104731644094),(1457,954868681702907988),(1458,963875880957648982),(1460,103367511405016790554009622),(1461,693273020434118520414937350149),(1462,99437395542479395497361416),(1463,8449599696438547349637),(1464,9224480046622218576019),(1465,98962556592180),(1468,1121526065091354820),(1469,972895731307806868),(1471,139102516584605),(1472,869299193835159697),(1473,9335174023512826806453),(1474,869295345208918173),(1475,106115489857681),(1476,102762421323924269040902169),(1478,812122821762932697843678519313),(1479,102763306749625409193877524),(1480,119860593524832),(1482,8818412966426128416912),(1483,103064763441275221303656456),(1487,136905708314793),(1489,17281748995341499459303909360840900616),(1490,136900539891808),(1492,869291496783978649),(1493,106115489849489),(1494,940872213290279999756806357052),(1497,9150539889658148102169),(1498,9224421502574499651762),(1499,9076667379610442653856),(1501,139101174472878),(1502,71335183677961894102401192),(1505,106115154460838),(1507,103366240837765),(1509,963880278937100359),(1511,9076770979996407218326),(1514,1071983718196297894),(1517,812122821762932697843544301585),(1518,124806717800596),(1519,968391031027835033),(1520,1126035159524974767),(1522,108202919607636520111366182),(1524,76472970796818189708927124),(1525,13208332683068834390054),(1526,106115154485398),(1527,139100905988277),(1528,74356907868128918665355417),(1529,16912425056),(1530,1121500773102297223),(1532,139101174423712),(1533,139101174309024),(1534,102763306749625409194074141),(1535,767576928141074380455393091609),(1539,7969930299079092404295),(1541,106115355779217),(1542,9298185943824139460677),(1543,968391031363379333),(1544,16712007863),(1545,103366241173637),(1547,16711999717),(1548,812122821762973238486863740936),(1549,1866199586675050582155596822380552),(1550,8458230324885248585012813404741700),(1551,1139516821349040301),(1552,130307430523045),(1553,1139546510713127093),(1554,16711868629),(1555,139104731513022),(1557,139102986363061),(1559,137455463161951),(1561,9076667379610442629270),(1562,139102650876063),(1563,139103120842942),(1564,106115690315806),(1565,693273021504043187489376247827),(1566,130307430523052),(1567,9150589481488167305336),(1568,9335169512215812751480),(1569,157906306158329487247986210662206088093716),(1570,139102650900639),(1572,9335169512214873211000),(1573,972895731106570441),(1574,9335169511116435325048),(1575,981897982156210240),(1577,869283249304879120),(1578,767558489956262898957153460249),(1579,107599010140684363347304516),(1580,623990692851703272654506631235),(1581,1126030763626258622),(1582,138546586198112),(1583,103366375415956),(1584,9076798001594171465878),(1585,139103120580767),(1586,1004420927289032734),(1589,20106967047813607907177487843408920584),(1590,164716274055689075975598083999846201761800),(1591,139102650818719),(1592,7932964710997578661918),(1593,1135029716073283614),(1594,107598678076773038438522948),(1595,139104060186805),(1596,1139516820879220900),(1597,106115490046128),(1599,1135012121739755550),(1600,122609975820318),(1601,139102919237789),(1602,887312492832915590),(1603,139104060407987),(1604,968378385771700374),(1605,767558489734897463723427094553),(1606,76170370389032406965518484),(1607,108505556953967340825542712),(1608,139103053652156),(1610,8043748802220925706372),(1611,981902380337037398),(1612,3088695),(1614,7969961829224622252167),(1615,122058743996573),(1616,2941239),(1617,1004420928631373854),(1618,1121517267924459668),(1619,7895918079571503816727),(1620,1032518464258541976168451186756),(1621,157907136925826852820406775541618763341849),(1623,138000857333908),(1624,2109620692288900960889202582781972),(1626,9297978721614351212598),(1628,869294244556046352),(1629,119860593524848),(1630,959376134184804486),(1632,954848886466486293),(1634,7969952822025031950483),(1635,138545982087233),(1636,16912228417),(1637,16913006689),(1638,131407076245695),(1639,106115154460822),(1640,102763306749625409193877529),(1641,869298094659051665),(1642,1067478469435760772),(1644,767558491468895913001336619015),(1646,120411020517574),(1647,1139534964633034930),(1650,9076770979996205637767),(1651,16711868569),(1652,3088737),(1654,9224493559619654238382),(1655,1126035159524958375),(1656,1139548159443722414),(1659,7261394823392441142168785078640663),(1664,1121515618656649288),(1665,1376377),(1666,16912810081),(1667,7785431306752970793092),(1668,4990042280206309504225034221305990),(1669,108203214796074095909396553),(1670,9187334333253415149718),(1672,972865490711117959),(1674,8560113501852780404871),(1675,131407076384942),(1677,1139516821281767452),(1679,138549740314721),(1683,995415378645082268),(1684,4219177001118470015299023543566472),(1685,164716274055689075975819449444976002588697),(1687,139104932839614),(1688,954862087519248519),(1693,102762421346446116274118676),(1694,107598678099293235598630948),(1695,103366958002694580072947734),(1696,990910679573217413),(1697,29319587378422851043532822),(1698,136905708331177),(1700,693273020434118520415205924886),(1701,693275741697858329887904022548),(1702,16712122473),(1703,12544222866020157857817),(1704,2454411748102172688156673689665565),(1705,1040432131183288470),(1706,8117540287063193264261),(1707,136902687924377),(1708,1031427680908943508),(1709,762606126184779812882075762717),(1710,8043649699386536173714),(1711,8523368657784919343254),(1712,1139540462862344349),(1713,981897982156111924),(1714,1139548159443738781),(1715,8560104498502420471974),(1716,139103590424749),(1718,881448370989392170525762625604),(1720,9076770979996205965462),(1721,1139545960554815687),(1722,767558489956258394258014412822),(1723,93696104730988573517668377),(1724,136905708183705),(1725,864795044384989340),(1727,1040450275608510671),(1728,1040457421293019305),(1729,126451958227017),(1730,16912425057),(1731,113643491687322916674248729),(1734,1126035162209697998),(1735,1126036811477139662),(1738,1139528917520589001),(1739,74357129229057803783684231),(1740,139102986592444),(1741,139102986444957),(1746,139104999809221),(1748,70125667467947571359850649),(1749,1135043453593198689),(1750,16711868617),(1751,9076798003793396162710),(1752,9335047858390890127381),(1753,106115154362518),(1754,136903694934199),(1756,138555109081185),(1757,93093892567155380354195476),(1759,693273020434118519865450110998),(1761,16040902799),(1762,9261373516625682489504),(1765,255046176938117856474140295190),(1767,1130524467044843668),(1768,12751593567),(1770,881448370657337264749968695332),(1774,1031430430090764457),(1775,693273020434010430175254290440),(1776,16711852185),(1777,136904768659657),(1778,8560081978854747472005),(1781,139100503318676),(1782,15906668685),(1784,11437373172956055117849),(1786,981897982155628657),(1787,16711983273),(1789,137455665529022),(1791,812120101642945084477869203524),(1793,137453853139116),(1796,1107989974220185766),(1797,968378385771577497),(1800,1328598175166021636),(1808,869298643810984093),(1811,138546586189921),(1814,106115691421877),(1815,106115020169376),(1817,106115691421853),(1819,7121294493398921978023),(1820,106115489931424),(1822,16912425072),(1823,58336611337101117405700117),(1827,810733705034899477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722623 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27e438c83d7145d 0x4042c180170692 0x2ec21943078356 0xc1c17b8883145e) (w 0x9641298229009a 0x337c16b825514e2 0x1d8425981690b62 0x5c0f88097150a)) (q (w 0x6ac080803d0d86 0x3c15d822d016e 0x15bc20c859f004e 0x65412e409780fe) (w 0x1f445a480d70692 0x106403f856f012e 0x8b405b81010356 0xaec2c1803d069a))) (q (q (w 0xf62cf8027001e 0xf403fcb731201 0x3e013859f001e 0x186a01ec3e91259) (w 0x2b4456185230e7e 0xe8407784c2812f 0xf1400680070016 0x28c15241f18c76)) (q (w 0x28ca116c68d0986 0x36a129c86b0b9a 0x248a06dc8910b9a 0x36c262892b0b9a) (w 0xf4361801704a6 0x171c591822d0916 0x2b0c2d885230be2 0x25c225854f15a2)))) (q (q (q (w 0xc5c19681f1120a 0x35e40c98a1d146e 0x16442bd86af0c8e 0xdac6fd86431a5e) (w 0xf243d6403d8dae 0xc9c2a78b9f0fd2 0x11ec2d487db0fee 0xe8426085230902)) (q (w 0x201c0da80ef073a 0x32ec00680070016 0xf42a4856b0f0a 0x1abc3238d790326) (w 0x190c69785910af6 0xf636b836b1bf6 0x34bc5fc819714b1 0x28b4568409786d6))) (q (q (w 0x8b4083848b0e8e 0x16c42f9809711fe 0x24440f8844b121e 0x2eec10e8a1d04e6) (w 0x358c468856b065a 0x190c01e8b43122e 0x34bc6fd86470b22 0x1b841b581931af2)) (q (w 0x1abc36b86c3002e 0x36e38c8944807b 0xdd46784197938e 0xf415c41f18dae) (w 0x94e2cf8027001e 0x1abc6bd854f02e9 0x2c405f82a284ab 0xacc1588623060a))))) (q (q (q (q (w 0x1e0c39787a71be2 0x122c26787c90f82 0x2d24116828f020e 0x1fc34e888501ae) (w 0x10a212ec5ab0d52 0xc3c5b8817f01d2 0x16c4130825d047e 0x1f4c199810502d2)) (q (w 0x94c6bc80b704aa 0x112c31d8451032e 0x191c2bd8591082a 0x1bc418b81f11a5e) (w 0x1abc36b875f143a 0x167c013800f007a 0x4f41738db081d3 0x37c408387810e96))) (q (q (w 0x35e405b8b511692 0x191c631834d01ae 0x15942b584150b2e 0xf403f80e90ade) (w 0x9c2cf86af001e 0x350466a84bc801f 0x3d46e5403d8dda 0x3a617082e303fe)) (q (w 0x352a082c56f1ac9 0x2db4205417f8ee6 0xb4433885e084a7 0x148c51c42558f6e) (w 0x18ac33a825484bb 0xb142e2861a84ab 0x2b4453884b90a46 0xa8e19c8a411586)))) (q (q (q (w 0xae2158c85f1315 0x3c01385d10546 0x33425c86cc8547 0x2b0c3038ad114e2) (w 0xae447983391482 0x15942b5841485af 0x9c15182d685cf 0x2e0c29b42a3801e)) (q (w 0x34a216bc3390d96 0xd9c13a8451088e 0x90432082270712 0x1b6c1a182bf12f2) (w 0x2a3437a831d0d0a 0xc1e19c8c230d92 0x28fc36b82390c91 0x1b2c183856b0972))) (q (q (w 0xb419c8b7f1846 0x2e0c25c8a54860f 0xce41838d590c26 0x10840f885e2861f) (w 0x363c2bd859903e3 0x35c213842b020e 0x16ac2638c2b120a 0x1abc36b8169032e)) (q (w 0x16a403e883e863b 0x843c187db119a 0x27ec22f87c91406 0xaec0ea89610b06) (w 0x35c11c823d051a 0x1a341ba826d04ea 0x12cc3238deb0336 0x15242b582e70972)))))) (q (q (q (q (q (w 0x167c36b86af063a 0x17dc2d883d70d52 0xac42a78169032e 0x19645a882a304ba) (w 0x1b8415380270a4e 0x2b445cf800f16fe 0x9c151830f0d5e 0x13f44c0400f801e)) (q (w 0x9e00788ee8043 0x2e42062c6630189 0x2d6a06bc5650ad6 0x2b432184c30cfa) (w 0x1cbc3fb82b31456 0xa3c1db8821102a 0xf5c087892905de 0x1a944c0861909fa))) (q (q (w 0x26f44d9868f0996 0x7e439f89b51482 0x28dc5dd827f062e 0x2ec1478920821f) (w 0x171c43489290a02 0x29ba0b4c6a507be 0xec33e88690a4a 0x43c0b488b3074e)) (q (w 0x112c0fc831711de 0x28743af8a370856 0x1b8448286d50e7e 0x64c44786d7098e) (w 0x26cc34784cb1286 0x11e4465410f937a 0x195c32981ff0816 0x18641eb83c917d6)))) (q (q (q (w 0x26d447789bb1302 0x207c3d088150fee 0x1a3c35284cb0d8a 0x75600789bd1366) (w 0x93453886030711 0x2fec0cf81d11092 0x21a41a6806f0a4a 0x26dc4af803b0ea2)) (q (w 0x132c0c9888f0d4a 0xab449489b30d1e 0x3c4dd89891286 0x21a41ac8df084db) (w 0x9b445983df02d2 0x1e0c3fb83ef03aa 0x26dc3628821102a 0x132c0c9888f0d4a))) (q (q (w 0x23bc2b585490d1e 0x35c156892905de 0x26ec4c48943021e 0x26cc4da85ab137a) (w 0x178450d41d5801e 0xe24114834d03fe 0x1324320828304b2 0x2124126808114e2)) (q (w 0x22cc5fd819f03a2 0x21a44c083df00de 0x754276850109fa 0x26dc4af89b50b56) (w 0x132c0c9888f0d4a 0x23bc2b585491366 0x35c156892905de 0x26ec4c48943021e))))) (q (q (q (q (w 0x36a2040c00f137a 0x13b427e89810c1e 0x22cc01d875110d2 0xd341b5845f08c6) (w 0x1adc325864715ce 0x132c0c9888f0102 0xab449489b30d1e 0x26244a1810f01ae)) (q (w 0x20600788ef137a 0x67c304850105e5 0xe6c7178869015a 0x23bc040890d005a) (w 0x43c06b82ad1252 0x1a9426589b30d1e 0x3c4de89891286 0x43e08382548103))) (q (q (w 0x1264109814d0985 0x209c0a784be83ab 0x170c2e483610466 0xec4348bfb03aa) (w 0x5a413f84991166 0xc5c5dd85f91722 0x28dc34989b50c76 0x35c36a873f143a)) (q (w 0x64c44789bb0dc2 0x9ea0b4c8ef1286 0xe14327870108d2 0x374446d41d59776) (w 0x1bcc4c083d7007e 0xe244bc831502d6 0x44416881ff03aa 0x1a941ef88b317f6)))) (q (q (q (w 0x19fc21881930dae 0x158c32386b7136a 0x1e0c40a828f05de 0xab449483b71042) (w 0x37c417d8920807f 0x21a401d80bb020e 0xedc4108783007e 0x26dc34982ef051e)) (q (w 0x24a40c9888f0d4a 0x2c2201dc943055a 0x1bc443403f8672 0x140427e88691302) (w 0xfc486803b09da 0x191c35b89b50bf2 0x2042b188ef02d2 0x26f44dd89891286))) (q (q (w 0x360c279403b801e 0x20605080ee807f 0x24120b4ca571be1 0x5bc0c1416b8dae) (w 0x19e433e803c82df 0x1fba01ec5271af2 0xf5c6c7857b03e2 0x109c26385d10b56)) (q (w 0x4f20eac6af0dae 0xbc40d980bb0c52 0x7545d241f1820e 0x752109c4ff020e) (w 0x1d8468689b501ea 0x13fc109892906da 0x1d7c477803d10d2 0x26cc4c0803b02d6))))))) (q (q (q (q (q (q (w 0x654459403d801e 0x1abc323834d06d6 0xec4778307121a 0x24a20cac4ff001e) (w 0x37844348195055a 0x15bc44780d70076 0x6560078981007a 0x1014167857b1641)) (q (w 0xf5c34686f9051a 0x12cc4da85b10336 0x2434568854f0972 0x1ab408381f105e2) (w 0xd3447784ff0dae 0x223c4a186af0c8e 0xc420eac0d70ade 0xbdc18f80bb0ef6))) (q (q (w 0x337c486828d0d3a 0x12e425985b11bd6 0x70c54287611166 0x13fc47781d51252) (w 0x6544a18de110d2 0xf42b7856b111e 0x3c4c0803b1366 0xec6fb8026807b)) (q (w 0x974013403d807a 0x26ea013c03b007a 0xf6013800f0c02 0xf44dd85fb06f5) (w 0xf6013803b001e 0x17c401e8de31301 0x3e01d800f004e 0x253449e85fb128d)))) (q (q (q (w 0xee0078730804f 0x3c01ec7131339 0x27dc2de4195802e 0x7fc32987c10452) (w 0x18046e58421099a 0x33b20e1c5ab07ae 0x249415683650132 0x160c34e81c30222)) (q (w 0x72450788af1212 0x265c369852d029e 0x153c36b8ad117f6 0xec4ce8719127e) (w 0x264c27b8195133e 0x3c4ca897d098e 0x15ec2104195802e 0x37dc4cf41c38c86))) (q (q (w 0x5c0078993007a 0x236a0cac03b032a 0xf44cf41d58cae 0x5c007803d9326) (w 0x3e01d8195113e 0x374201dc7191339 0x13e40104195869a 0x1aec1b686468043)) (q (w 0x84e4d58aba83e3 0x2732126c6430791 0x116212ac61f0792 0xf245f5876304ca) (w 0x41c6a4425584aa 0x2fc058839284bb 0x17c03487d684cb 0x9d600383a084db))))) (q (q (q (q (w 0x9ee2e5835b0a69 0xa8e17c80bb0071 0xac610786bf1c11 0x26da15dc4650ca1) (w 0x23d2173c9d70e26 0x276c4e68af90c1a 0x199447a42f385ce 0x144c28889db130e)) (q (w 0x28e447a42fb9352 0x140c6bc8998860f 0x13b43608307130e 0xf0c0718794860f) (w 0x327447a806f11ee 0x14144c38999092e 0x48418389db0a1e 0x24bc4d482fb10de))) (q (q (w 0xb7a17dc9b709da 0xd945ad82ad03f6 0x2ae463a43079292 0x1442488e10861f) (w 0x175c60c859b040a 0x1fcc3fb87a10f76 0x10dc63a83db0fd6 0x275c4e1847b0756)) (q (w 0x8d430e8ac30c26 0x30c4b586210c3e 0x14744c388f50d3e 0x816612899915a2) (w 0x23d211ac6c11a99 0x166a18ec92f0fa2 0xc744e183ab061e 0x30c568851d130e)))) (q (q (q (w 0x8144cc865f0cd2 0x24bc11a861d184a 0x8d66da89a8840b 0x2cd453888d10825) (w 0x2d12187cc1117de 0x13643ca8a4b066a 0xd946448bf5024a 0xc3c4ef87111292)) (q (w 0x8144898299046a 0x24bc17389db136e 0x81617d82f31352 0x21ba11ac34714e1) (w 0x1c5c1834205840a 0x24bc36085d10242 0xb9e4db8ce713b6 0x276a17dca49136d))) (q (q (w 0x276a17dc2fb15a2 0x26dc17d85210e12 0xbcc10282e713be 0x2b8425542059352) (w 0x141c061813c85cf 0x1de21f807685e7 0x2ff217dc70d1339 0xc1e34b80c91562)) (q (w 0xc7636c842b1209 0x1bd2193c0ff0071 0x5c4854333867a 0x3c47643439212) (w 0x2114029897c8693 0xd9e4bc838886b3 0xdd61c08abf1775 0x8aa1bbc3ab18e9)))))) (q (q (q (q (q (w 0x19ac0ef82a30be2 0x1d1455682b3055e 0x23b2151c2f9027a 0x18b439c42af802e) (w 0x29744fb86f5095a 0xabe15788ea86f7 0x17ba1cec6c117e1 0xe9e35e84e10d0e)) (q (w 0xe2166cc990599 0x19e423b43c98a1a 0x1b12202c6ed07d3 0x17ec6ff44138a1a) (w 0x80c1f0810e8833 0x144c5d9410f8d5a 0xd7619e835c87c3 0x1762215c36314d1))) (q (q (w 0x21540a08033006a 0x2c941848bb48067 0xe3c1c582510482 0x23aa01ac36501e2) (w 0xec4c943098a9e 0x37ec23381fa8867 0x333c16f86851182 0x7a4114443986ca)) (q (w 0x1c3400789a0887b 0x114614f8c0a887f 0x133222cc43f1339 0x11a650188db185e) (w 0x265a23bc68505c5 0xa3c0b444798612 0x345403283a282d3 0x29e053820f045e)))) (q (q (q (w 0x2ab45018a271a7d 0x2ec2f387450e86 0x28fa117c2f709fe 0x163c6b143a3947a) (w 0x3c48544818b26 0x122635781748907 0x1154245c3d5080d 0x1d7414a871a88ab)) (q (w 0x12661778a18852b 0x1524259cac90b71 0x2e4225bc4a90ce2 0x147451c4415882a) (w 0x10bc1bc8414898b 0xb0220ac4350852 0x35d2264c299147a 0x6ac17944cf851e))) (q (q (w 0x10a42178df489e7 0x1c343e544f9886a 0x148e5cf87aa89fb 0x1e740e78bdb1025) (w 0x15cc19f8ca903ba 0x1b242f884a302d6 0x1ebc1d585b30d72 0x10bc20a8c4f1b5a)) (q (w 0x141c27e8429086a 0x5ac29187ac82d7 0x1ae42148435085e 0x13f20b5cc250f62) (w 0x201a0b5c16b0dae 0x10bc5c8816b19ce 0x25da0b5c429086a 0x1e4a0b5c16b09f2))))) (q (q (q (q (w 0x1056357836508ee 0xe3c0c8c1910715 0x1c345c844778e02 0x5ac64b800f0f96) (w 0x5ae21a8429085e 0x1342214c52915a1 0x279a217c6670cde 0x2bec20c4435801e)) (q (w 0x129e24684f1094e 0x19bc33686611521 0x130607184c089a3 0xa645f680451785) (w 0x34407087e2808b 0x45408e87e289f3 0x175c3fd8268822b 0x32ec003816a84d3))) (q (q (w 0xc1e192830689fb 0x502140c2810655 0x148e02782030bfe 0x42e54f8e210215) (w 0x902294c61715c5 0x138a297cc33053e 0x1a29ac46508ce 0x331229bc56d0ace)) (q (w 0x19c4259449b8936 0x27dc21684ad062e 0x1302216c69f14ba 0x323c51543c18782) (w 0x12ce08b84e6895b 0x1e64a83e7000d 0x1bf2047c279011d 0x111420f44c1972a)))) (q (q (q (w 0x246c6128482883f 0xbe357802e8907 0x20ea2b0c07f1219 0x1e742b98bdb039e) (w 0x363c30087ed0862 0x153c5fd89070e46 0x242428388df098a 0x339c42c802f121e)) (q (w 0xda46788549122e 0xd0c46884810dae 0xcf4538862d0906 0x243448d856103f2) (w 0x11ec52f8b88898b 0x6842838dad120e 0x84c42c89170aae 0x243c484837919ce))) (q (q (w 0x30d4451857b005e 0x34bc24088d1121a 0x246c2418343098a 0x3ba017c90d00fe) (w 0xf6c204407f8006 0xd0e1448afe8427 0xbe017870d1219 0x1f7420681390b51)) (q (w 0xbc48b41398f3a 0x10262f98c74805f 0xcc637e83310711 0x12060e68a931751) (w 0xa065c282811661 0x28c27285430d19 0x11ac04740a38142 0x14402783b2811f)))))))) (q (q (q (q (q (q (q (w 0x120e5088a0088d7 0x246201bc03719b1 0x158c32344c5939e 0x1ae42ce44e58d72) (w 0x1a2c16d84ea8a87 0x136c6d284168ac3 0x15e60338d068adb 0x162e275814909c1)) (q (w 0xb922c8c3f71abd 0xb9636082a1024a 0x363203fc00900fd 0x9dc573459d8dba) (w 0x9de36b86ff19e2 0x1cbc0648ae11619 0x167e3ee8a5d0fca 0x34aa2d3c73d097d))) (q (q (w 0x1ce42cd45bd8a26 0x27dc52e83ab0c5e 0xfac30783ce8b83 0x46c51445c380de) (w 0x219c05d888c8237 0x9522e3c90b0b8b 0x3f41d942558ba2 0x19c465840f781ee)) (q (w 0x1286250853e8b93 0x2c2a0b5c16b0fad 0x39c0b5453f893a 0x16d447d40d581aa) (w 0x8c414f8aaa81cf 0x29c0378d5305be 0x377a053c20f0c1e 0x18fc19945b58176)))) (q (q (q (w 0x1de12580768667 0x10aa08ac1210229 0x127c259424b8256 0x8962b882248857) (w 0x104a1bbc69b06ed 0x1a6c6ea44138d22 0x120e2c984828967 0x5a212ec2ed04b9)) (q (w 0x1a441e4416985da 0xde35580368793 0x148a09cc5110271 0x1a0c2b645238206) (w 0x1d60d180748adb 0xa8a019c5f50065 0x30c21641a38176 0x5944bc8d668547))) (q (q (w 0xac610782b106b6 0x16bc06381ef12d9 0xe841ce87e6818f 0x40c059439d873e) (w 0x3e2081c1430282 0x14402783930166 0x1a6415940b38206 0xb8207cc28f05da)) (q (w 0xc94512410382ca 0x47c40741418d32 0x384162439f822e 0x10b614484ba8743) (w 0x84a25dc34d1885 0x11543d482dd08d6 0x142c334848f0922 0x1234278859a8427))))) (q (q (q (q (w 0x174e061859a8b9b 0x2f0a2ebc053109d 0x47401a8bb70432 0x37744bc822a806b) (w 0x6f4427411d83de 0x1a60348de48433 0x279c2eccd85137d 0x13046e2828a8bc3)) (q (w 0xd941c7838b04a2 0x30c080842284a3 0x23f42a785e08517 0x30342ab84a68847) (w 0x1abc2578b9f113a 0x263c23d805512a2 0x21dc4ef84ef1aae 0x1564df88fd0bc2))) (q (q (w 0x1a7c02a842313a9 0x275460b89ca80ab 0x355c4c785fb0c02 0x178447e805510ee) (w 0x11ec20c405593ca 0x184c4f289d5181a 0x17844df84ef0c1a 0x173220cc98f11fa)) (q (w 0x272c4c7879d14ba 0x178430986170832 0x2b0c2f0441991fa 0x15406184190847) (w 0x4c2f8842280ab 0x1564ef88fd00aa 0x10660168cc912a1 0x1a4c57980b514cd)))) (q (q (q (w 0x106447e40b585de 0x339c4f34419937e 0x268402a89b10bb2 0x124423844198832) (w 0x108e25484ab091e 0x17608f851f00b9 0xe3c12884510069 0x2b4436484390292)) (q (w 0xd9435d8b9f182e 0xe3c110803484a3 0x1aec56886c90292 0xd66678bc306ca) (w 0x9ea0a4c33d183d 0x25e421e427b841e 0x1aa0b2c35b02ca 0x2da4167406b83a2))) (q (q (w 0xd6e3568a071406 0x10f61208b251609 0x1312238c1010999 0x1032017c90d005e) (w 0x6841e4440d80a2 0x14c0d38c6a894f 0x1336218859c898b 0xba277c0c90245)) (q (w 0xb341db459d947a 0x26b438989a2859b 0x176619c802e8b9b 0x178600787091341) (w 0xcc22f1c6dd0dfd 0x1b5c27286b90ac6 0x17a62ab89a08bcf 0x16422fac593187d)))))) (q (q (q (q (q (w 0x355c47c4591823e 0x1544d045ff9316 0x163c26646039362 0x167e2cf85a8899b) (w 0x2942157c2af0c05 0x9c410d46098b2a 0x262c44f88f884e3 0xc9428989208c17)) (q (w 0x21c44f280bb1376 0x32ea308c379188a 0x13945388a37089a 0x3ec01c8317013a) (w 0x1a4c35389bb0356 0x3fc35c84cd05de 0x3c4d68c451176 0x36c43c4899c81f7))) (q (q (w 0x26ea226c0ad0186 0x26b422680fb0a26 0x59c54540fb801e 0x38f20b3c6dd0b1e) (w 0x182c4f1898b01f6 0x18762c78cba81f7 0x163c65d8c910d01 0x7fc61386470bd6)) (q (w 0x281c62a8c8b069a 0x4f401c87430be2 0xfac45d80ff0356 0x8744d68c45089a) (w 0x262c2898d85001e 0x278c17786930d4e 0x3ec35b828f0c16 0x36144f140fb9376)))) (q (q (q (w 0x98c197444d8c16 0xbbc353849905a2 0x312c30e4263851e 0x1ae46ca849718c2) (w 0x14d629a8482865f 0x36ba2f5ccbb000e 0x2d230ec6b90b1e 0x664141872f122a)) (q (w 0x226441082010406 0x86c36282cd11f2 0xd7c1b4809d044a 0x275c1a681f90ac6) (w 0x1a4c35382c712e2 0xcbc4ce850505de 0x21cc28f861d0bd6 0xfac4e883ed01f6))) (q (q (w 0x113400789ad1316 0x12b205ac60b13c6 0x86e4e889c7013a 0x12a4101801b0729) (w 0x1cb43dd85dd02f2 0x1ddc33884910fee 0x6941598d510ee2 0x226418b85490192)) (q (w 0x18ec0f58a710dda 0x2d6c321821b0b66 0xf441f589d1016a 0xa3c17786930d4e) (w 0x311445d86d70d72 0x10ec197899d0a0a 0x21cc28f861d0bd6 0x113400789ad01f6))))) (q (q (q (q (w 0x6e4c5860b13c6 0x2d622284470809 0x15e405a856d09c5 0x17ac00d84e70856) (w 0x1ae4439851f0c3a 0x3c4d6898b01f6 0x1cbc277401b889a 0x358441083171132)) (q (w 0x111422386c50dea 0x267420b85f10a0a 0x1a9c6ca83bd1552 0x3c4d682ef0d26) (w 0x15cc25788f8816b 0x312c2728497120a 0x147c66e80b51976 0x19c36b800f135a))) (q (q (w 0xf9c26f8d8c816b 0x45c0b580b507d6 0x1ae436b801b023e 0x278c226800f135a) (w 0x3ec439898b0c16 0x34440b5401b9376 0x26b40078e3c816b 0x361207dc60b13c6)) (q (w 0x3612101c9ad001e 0x182c4f189bb188a 0x32145bd421b81f6 0xbc71788f8844b) (w 0xcc111432f8036 0x2bc2d5874d0fee 0x274441088150172 0x183c3628c6b0072)))) (q (q (q (w 0x1a3c4b8898b0be2 0x10b44fa8d848067 0x144c07f89c70066 0x21cc44c83fd05ea) (w 0x2440e881cf00da 0x182c4f186a71316 0x67c10d88bb1376 0xce00d802f065e)) (q (w 0x9040fc8b250629 0x3ac1e4899c8123 0xe8c05683fd013a 0x5ac1188ad30412) (w 0xcdc4f88a8704da 0x1a9c09a80ff03a6 0x1b12111c19f1176 0x274404e83d10ffe))) (q (q (w 0x7fc28285c3079e 0x26744ac89c703da 0xb41fe82330462 0x88c43981990a3e) (w 0x182c4f186a71316 0xcbc10d80fb1376 0xce019801b005e 0x88e068811711ed)) (q (w 0x7b41e783ed02d6 0x147c01683fd0466 0xcc17a88730332 0x3ec4c5860b13c6) (w 0x31da019c01b005e 0xfa46c28a8d0f9a 0x147c1f6811f09c6 0xe041398896872b))))))) (q (q (q (q (q (q (w 0xb146578229147a 0xe540b580e103da 0x278c0e6802d0446 0xe6c6c243cf9376) (w 0x144c07f8039015a 0x1a9c1e7887305ea 0xbc0cf88bb1376 0x31b201cc9e30d1e)) (q (w 0x1340cc82f50a26 0x18544e3868f0072 0x1a9c4c580330be2 0x26ec00d860b13c6) (w 0x67c10d88bb01f6 0xe540b54033865e 0x26ec0e6802d0446 0x5ec048403993c6))) (q (q (w 0x7b401c81d30746 0xa0c144829b12c6 0xcc1c2827f12f2 0x6c017860b1316) (w 0x6e197821b01f6 0x29c45208c210589 0x6c47c40338672 0xa640908cce8037)) (q (w 0xe64f18203005e 0x47207dc06f07f9 0x23e412b86151c6e 0x28f41c28758823b) (w 0x44ce4199866e 0x86e1728a89135a 0x19e453a817b0629 0xe0c144810303a6)))) (q (q (q (w 0x9b411885cb0a8e 0x40e0cc82990436 0x7b44f8834303a5 0x26b40928bec82f7) (w 0x5ac544899d0002 0x664081820d02f6 0x40e0c382b1013a 0x87c0bdcc791b09)) (q (w 0x5ea0ccc5f10436 0x26ec01789e303da 0x5ee305801b1266 0x5aa022c045005d) (w 0x6c499804502f6 0x66419c8e2682f7 0xe408e810302f6 0x6c49989bb005e))) (q (q (w 0x23e430589e31316 0x19440eb8d848073 0x147c36089bb1ae2 0x278c09080a70f16) (w 0x29c3458cce814f 0x26ec4f182030242 0x40e14f8366814f 0x47619d82830711)) (q (w 0x7c4198860f024d 0xd9436b833f023a 0x47636089e31b0a 0x2eec07a82070345) (w 0xc5c349819f06ea 0x74c1448d8518f6 0x144c0c3811d1132 0xe447c80a710e6))))) (q (q (q (q (w 0x278c4c5801b1266 0x278c10189bb0c16 0x26ea01cc9bb0c16 0x2cbc47c40a7889a) (w 0xe4053801b1266 0x76424f80468073 0xf34405816b0542 0x80c090851f00ba)) (q (w 0x11e4dd89e30392 0x26b4192800f13c9 0x1a42f886111242 0xa8414180bb02d6) (w 0x296c11f802f051a 0x144c1bc887117da 0x83c4e886a31536 0x24cc45d836305be))) (q (q (w 0x2fe46c2406993c6 0x23e403489e31376 0x22ec02388731376 0x4ac10140479266) (w 0x26ec49989e3008e 0x262c30580391176 0x4940b5401b8036 0x21c0b74039825a)) (q (w 0x1a0c2a283130986 0x7cc1d040478306 0x15542ac888a80d3 0x29e00785cc810f) (w 0x14fa08ec00f1345 0x2bec2544125854a 0x5be2308486824f 0x24da0bdc20b0a81)))) (q (q (q (w 0x120a0c1c9330e1a 0xdea0c3c64b07e2 0x50c60d87450a92 0x1e745ed41998d36) (w 0x160c52888a48347 0x153c47041d78af6 0x7c62a788f883b3 0x4642c9864b0df5)) (q (w 0x58c46886f10ad2 0x10520b1c6b10dae 0x3d447187dd0302 0x2e246a1871914ba) (w 0x6ac0b1887d0aae 0xeac288847b0086 0x58c63788a082c7 0x21ec4748c2511d6))) (q (q (w 0x215a0b1c8f11a3e 0x153c60b816319ce 0x5220b1c1f103b2 0x37b4023418186ca) (w 0x15bc082873b17d2 0x26444d885c7067e 0x347a023c0ad1282 0x58c0f8854f0692)) (q (w 0x255a0b1c54f11de 0x4920ecc5690ae2 0x15f44084125800a 0x125c28c84bc83e7) (w 0x82e30089308407 0x1bc426b817b1605 0x1ac436b8ac104ee 0xc34697417b8c1a)))))) (q (q (q (q (q (w 0x21da10dc58f0a7e 0x47c0b5421f8e1a 0x8fe2a788ee8447 0x95e3588d7911d5) (w 0xba111c2230909 0x45c2424225844a 0x2f1c05a42238446 0x2b6406e83370e82)) (q (w 0x153c58e40b5839a 0x153c12b40dd847e 0x95c25182ae84af 0x2e0212bcce70a9e) (w 0x95a136cb871c5a 0x1ab43ea40dd81ba 0x153c06e885684af 0xa86160802e81bb))) (q (q (w 0x13f2157c107194d 0x19da006c00d0016 0x25f2158c5b90fe2 0x2b9a160c5070a22) (w 0x20b2172c64b0b26 0x6ac25d43018602 0x33405688a10292 0xce40198c450a92)) (q (w 0x13b406e8163138a 0x23ac021802f047e 0x1a6c68f882f0a32 0x146460b88eb11e2) (w 0x8fc41788ed11f2 0xc3638689b08293 0x153c0a44313935a 0x5240078d048293)))) (q (q (q (w 0x212a0a4c54f047e 0x2c13a407d80fa 0x8fc0a482b884eb 0x23b20a4c6b11a8a) (w 0xcbe00783159a02 0x2344378853d0019 0x153c197433b8dae 0x496092816c865f)) (q (w 0x5b6007854f11d9 0x321a1c7191359 0x321b3c5690ae2 0x112450e4125824a) (w 0x153c092863b16f2 0xa9c0b182c70d62 0x146419783ff0292 0x49630385af02da))) (q (q (w 0x2ef431d821b0019 0x16bc0a482a70d62 0x4942a7823b0c0e 0xe62092c71d02da) (w 0x86e0288b6b0ee6 0x78e0f185c91569 0x1654450817b10f1 0x353c69d854904ee)) (q (w 0x1ddc6a587bb01fe 0x1ac420189fd0e8a 0x8fc061816d09da 0x3740b1814905da) (w 0x22621bac32f0756 0xc7c378871906ce 0xb9436b8375062e 0x8fc0a486b102da))))) (q (q (q (q (w 0x2d0422d85a8863f 0x11ec300879907ca 0x3045a8894d0166 0xb1c44285d1188a) (w 0x13b4007816305da 0xeac358816d05ca 0x1e7c3de874d063e 0x34ec52e87dd0f72)) (q (w 0x374061823f0a92 0x36fa060c32f0292 0x153c450887d01fe 0x1d340b182ed09da) (w 0x8fc2a48d3b0f7a 0xcbc0a480dd0186 0xd9c36b86f10182 0x5b417286d70de2))) (q (q (w 0x15240bd40c18d62 0x1eec6a78d3b1106 0x8744fe88e30eee 0xeac18f80c1062e) (w 0x30c0b6832f02c6 0x30611f814901ba 0x22d44fe80ff02fd 0x1bc44a28595062e)) (q (w 0x30c36b873f04ee 0x5fe10e819682f7 0x310c45a8c4501b5 0x34bc0da89c7069a) (w 0x1eb42b4858f1122 0x5ec2a4817f11a2 0x30c34f823f0182 0x3740b1814905da)))) (q (q (q (w 0x5b4172812509da 0x5b428c83090d62 0x36e05f821a8183 0x32060c0c1105d) (w 0x1cfc06ec5650ad6 0x282a0a4c187024b 0x6dc477416385da 0x5ee2a788fc82db)) (q (w 0x14c62981c510f1 0x67c09e814301fe 0x1c344d6417f86f2 0x4f43b980f8830f) (w 0x1c3411f40f985da 0x3060f880c102f6 0xba0bdc1cb071d 0x9b40174197866e))) (q (q (w 0x155c68d86f4836f 0x14641a441c58a92 0x23bc47c88eb1a3e 0x12c40e4819083e3) (w 0x5c68f419186d6 0x86e0f888ef11f2 0x21f40e2869f0b3d 0xcfc2bd863b005e)) (q (w 0x150c08c83170672 0x186c0d584e50bce 0x1b5c6228ac31142 0x13b402185bf11fa) (w 0x1abc266851d03e2 0x23bc18a847b0182 0x23b4290885711f2 0x328464541c58436))))))))) (q (q (q (q (q (q (q (q (w 0x7c6355820107de 0xcea10dc5f318ad 0x34bc3238aad1476 0x58c179834d0e8a) (w 0x311445081ab01fe 0x2a1447086ab0086 0x141c35980c111e6 0xb5c01780c311de)) (q (w 0x23f46738857038a 0x159418e423f8b7e 0x9b4625811884db 0x8fc47584971b2a) (w 0x1acc36380c10c36 0x4662df88fd038a 0x23ac06e83c50405 0x304266823f09ca))) (q (q (w 0x46435985bf11fa 0x4662df88fd0692 0x1ae42c98d731401 0x8fe609802e838b) (w 0x131216bc6a7064d 0xba184c6a701fe 0x46415c40eb81d6 0x4664778d0311f6)) (q (w 0xba14ec29d005d 0xa9c15241e783ce 0xae615f802e854b 0xba15fc2c3005d) (w 0xcd401742c38652 0x396072802e862b 0x3ba162c2c5005d 0xa9c07940ef854e)))) (q (q (q (w 0x346068802e81e7 0xba06cc0d9005d 0x3b401740e181c2 0x7b60f6802e81db) (w 0xba14cc299005d 0x7bc017429b8536 0x7f615381fc83df 0xba15ec2bd005d)) (q (w 0x2a8c017431d868a 0xc9e1538b48863f 0xba194cbed005d 0x2bbc017432f97be) (w 0xcde5ee802e866b 0xba19cc2a70695 0x307401743458ede 0xd2e49d802e8693))) (q (q (w 0xba1bacc5f005d 0x2904017437b89d2 0x226044802e872b 0xba1ccccb9005d) (w 0x303c01743a1951a 0xf1654a802e8747 0xba1e6c40f005d 0xb401743cf9906)) (q (w 0xf9665e802e805b 0xba1f4c2a71a61 0xa9c6bd412f825e 0xff63e7802e87e3) (w 0xba202c2a71c8d 0x38bc0174185830a 0x10b653a802e881f 0xba1cdc39b005d))))) (q (q (q (q (w 0x14cc017444d941e 0x8b6153822c88b7 0xba0fbc2a703ed 0xc3c017419b8336) (w 0x120e39b802e861f 0xba040c2a70101 0x126c01744858992 0x31e063802e890f)) (q (w 0x1fa06ac0d5005d 0x1064017407f854e 0x126e657802e8833 0xba023c2a7008d) (w 0x1a401742a789f2 0x12b663b802e80d3 0xba07dc0fb005d 0x82c01740338066))) (q (q (w 0xbe05a802e8417 0x356a05ac479133d 0x14c2da4479851e 0x41433c8b9e8977) (w 0x26441bc85c5008e 0x2e7c47640479362 0x269a082c6af134a 0x1a32262c0b5002e)) (q (w 0x3342264c6df0536 0x173a26bc4f5091a 0x85c3824337866e 0x1794325860f074e) (w 0x1384343868309c6 0x20aa10bc3eb0d7a 0x312a1d3c53d088a 0x2dba270c4970a2e)))) (q (q (q (w 0x350404040e381c6 0x13be00d894c89d3 0x1bea27ac4e10019 0x13e635c86dd0b1e) (w 0x13f608885831b95 0xafa02ac01700a9 0x1c2402a42bf8cfe 0x141600086051376)) (q (w 0x13c44f1860106fd 0x192c1fc437f93b6 0x274c3b58d8104f6 0x23ec1a885f10bf6) (w 0x13c41bf89c913c6 0x24d41ff84c713b6 0x1e2c47d427b8a0a 0x6046dc43518a5e))) (q (q (w 0x1b040908351137a 0x4f63bd813c86a3 0x1a7c5568a5d05cd 0x24d41a889ae85cf) (w 0x62c167427b84f6 0x1be458141898312 0x1b5c37686ef06ce 0xd0e1a189a28317)) (q (w 0x45454143519282 0xdd414c80e1054e 0xb6c01a42a787fa 0xb821bac9af06a2) (w 0x1941ba81650206 0xd4421c8351022a 0x10e2081c9af0182 0x5964d783510182)))))) (q (q (q (q (q (w 0xe3a04cc0990d95 0x90404c8339039a 0xb6c4bc822903d2 0xd4032829f05b2) (w 0xa9c0818165022a 0x235201ac9af06a2 0x61c4d140998fe2 0x22340e683c68207)) (q (w 0x1c8208ac5490aae 0x784318857f0632 0x12cc1bb85a900ea 0x1fc43ee8d0b07de) (w 0x1ee452e87550fee 0x32425487bd0f6a 0x53444688470736 0x26a40cf81cd03a2))) (q (q (w 0xd449386ab12b6 0x11ec36485f109da 0x16ac1ef88b1135a 0x26941d580c1134e) (w 0x1d9408a8ab7173e 0x40c4d881350d96 0x2fec4d189af06a2 0x1abc1a881031362)) (q (w 0x173401ac8ed135e 0x126c15f84c08207 0x59616e85d2822b 0x21da0c3c4450aed) (w 0x41c07c42198432 0xafe1b686fc854f 0x6d419280bb054d 0xb6e386843485b3)))) (q (q (q (w 0xb6c4f14319935e 0xe8c06c816a86a3 0x1abc13b437594fe 0xdfe37484a884ef) (w 0x133446b8d2704ed 0x4621e3c6b30182 0x101443243df84fe 0x176415043f99982)) (q (w 0x10d60f682c4880b 0x84a21cc63b0019 0x2e242cd80510aba 0x1fdc3d087bb0286) (w 0x1fd43f587f30e9a 0x2f41d585ab0bee 0x84e08384d280a3 0x1b5c0ba83f10de1))) (q (q (w 0x12ce1aa8a1a87e3 0xeac2fb80990f71 0x1bc204cc69b1a76 0x462260c6ef187a) (w 0x17dc1bb420f841e 0x134e2ab885086ef 0x1cfc27283670f85 0x2492282c94d0a86)) (q (w 0x17a444e4517996a 0x155c44c451d810e 0x331c4a64521933a 0x109c21885728a5f) (w 0x5ee605817a8a67 0x46204bc097124d 0x1506357853f8d9e 0x1a7415987730975))))) (q (q (q (q (w 0x219c14782ed020a 0x171404b86c3006a 0x5ec54f8847111a 0x268c28887191282) (w 0x25fc361803510ce 0x9bc11e89ad0a82 0x122436b86fd04e6 0x34bc19d83170182)) (q (w 0x14b204bc6af0c8e 0x2b446fb859904da 0x150408c86c3006a 0x191c6978097020b) (w 0x58a11ec6af069a 0x249c1b586ab055e 0x3044d382ad0c8e 0x13b411e86af10ce))) (q (q (w 0x128c0238bfb033e 0xd408c8ad10a5a 0x1b841a189410d86 0xe0404b40478a82) (w 0x11c6c7833b020a 0x3041a1894117f6 0x2d92023c6d70232 0x191c697833b0bb2)) (q (w 0x11c35789a3135a 0x120c25c819a812f 0x4141b48b64820b 0x1b2c4d1852d012e) (w 0x1b5c3578541008e 0x4644d686c3006a 0x1a7c061813c808f 0x3241738816812f)))) (q (q (q (w 0x8f60168118820b 0x14f421685d90aed 0x189402080ab179e 0x146c072811f02aa) (w 0x2ae1e2832f0892 0x462157c1ed0231 0x126c67742338466 0x7b4032827f0452)) (q (w 0xc542ce81f90232 0x462173c6b901c2 0x40c07082e7086a 0xcbe0cb82c485cf) (w 0x10141a1c81d0831 0xb9c40780d1053a 0xf1635c85e285cf 0x26f2202c1e70231))) (q (q (w 0xb9e08182e719ce 0x46202dc05b0231 0x84408c44358c26 0x176464883948423) (w 0x112c22384168907 0x9d424183428977 0x1ae427184e70b26 0x26f4004811f0c3a)) (q (w 0xf7c048427599ce 0xcc434282b9049e 0x17641a140918712 0x4640f38228849f) (w 0x93c04881f90706 0xfcc1fb80410092 0x1ae430e8d5d04ea 0x339c4de811f0012))))))) (q (q (q (q (q (q (w 0x7e2004c10305ce 0x4641c082c503ce 0x1062020c009029a 0x26ec0cd80498e0e) (w 0x24608c838904fe 0x7bc10486190461 0x16741c2811906c2 0x24667389bd0122)) (q (w 0x854025827917a9 0x1a24150419b8b3a 0x17bc13c808c83cf 0x79c108804b07ea) (w 0xfdc0e881c90336 0x53c02080910d7a 0x47c004851f029a 0xe2a004c10305ce))) (q (q (w 0x10667389bd049e 0x12e0048e390231 0x104025831503f1 0x1a2004c1030012) (w 0x2d3403e4041862a 0x146c05582248097 0x1f0c6d7406981ca 0x19540a28533001a)) (q (w 0x2fec22683950906 0x361435c802d0736 0xb600481190206 0x1f64be85571111) (w 0x25da046cca105a9 0xf2a048c117023e 0x176420c80ab99ce 0x66e1148118828b)))) (q (q (q (w 0xb408181450011 0x29c412c84c0828b 0x79e38684190dae 0x106436b848303b9) (w 0x79c162814d0e1a 0x2ac08141e793c6 0x3122055c009005a 0x79c05584190ac6)) (q (w 0x24016814519ce 0x10411140ab8206 0x14cc2fa81f911ae 0x10641ca84831892) (w 0xf2c017806919ce 0x40c0168ce70156 0x15a004c1450012 0x1a14150402d83a2))) (q (q (w 0x10616d89bc805f 0x7e41208be10711 0xbc216840500af 0x1a6150829b058a) (w 0x5aa055c40f0231 0xd2c19b813306c2 0x42f8896f03de 0x278a081c009098e)) (q (w 0xe142ce81030082 0x14ac034840f0392 0x40e2518009098e 0x2134501847d14c5) (w 0x67c0e8858304ae 0x24258838f117a 0x45401280708267 0xe146058d1102b2))))) (q (q (q (q (w 0x24d404381f90266 0xc540cb89bd131a 0x1a42ec84190586 0x24263852b0c8a) (w 0x2012c1030946 0x24081802501ce 0x1c638684ee804b 0x4c4db870d13ad)) (q (w 0x9456185f10232 0x1a42ec84190012 0x10404e8000804b 0xc5400480fb0296) (w 0xffc27784290586 0x1a4012811906f2 0x106417d8992804b 0x162445940878bb2))) (q (q (w 0x8f4043409d8b02 0x462012c069004a 0x276c009408792f2 0xff408c40138002) (w 0x1a435d83fc8207 0x264a012c119004a 0x6a034ca7d0bc2 0x17e4000411587fe)) (q (w 0x246ab80128267 0x17cc6ab89c8828b 0x3ec0048133028a 0x264a099c1150232) (w 0x4540998145887e 0x456004802501ca 0x2401280e500d1 0x2b440a680aa80d3)))) (q (q (q (w 0x1a601280690157 0x2055c0ab0049 0x1744004898d007e 0x60558069022a) (w 0x405585fd0795 0x51c004806900aa 0x2ac004806900aa 0x45413589bc822b)) (q (w 0x2403480ab0002 0xfc063896e8003 0x39407083ff0232 0x152034c5f1004a) (w 0x1a400d80090e0e 0x278c16d8a348037 0x39409a80fb0056 0x34407089770012))) (q (q (w 0xffc00089d3004a 0x39a015c01b0232 0x26342f885b7018e 0x38400d89d30056) (w 0x6e000802501ca 0x2400d80130231 0x2d400780488027 0x39400980010012)) (q (w 0x940098753004a 0x6e38689d08027 0x1b0c2628419136a 0x39400080130182) (w 0x600484c7004a 0x3044da80c10035 0x4e25781188013 0x1c3408c8d571301)))))) (q (q (q (q (q (w 0x644380401b8bfe 0x960eb88a51872 0x22ea015c4771181 0xaa024c70d06d6) (w 0x2fac2bd88b50392 0x280c3fb8b9f03ea 0x287c3da80430592 0x1a7c0648b8f060e)) (q (w 0x13c400486af091a 0x1a6000828f0036 0x4643578b9f138d 0x29cc015857b0836) (w 0x6c004804900d2 0x2242024c70d0aaa 0x32408c8b9f095e 0x160c088841b143e))) (q (q (w 0x1abc000869f0092 0x1262aa801b0012 0x2202055c2511265 0x15ec07a84af082a) (w 0x271c20d83dd0232 0x105401240ab8156 0x280c0fa857b0b06 0x2e3c50f87b501ea)) (q (w 0x1c3402480ab0192 0x1234000869f0aaa 0x9600d84f10012 0xdac5cf8beb1169) (w 0x11e403480430592 0x15ec20a89290222 0x1cbc50187f703ea 0x287c3de87b501ea)))) (q (q (q (w 0xc94064855f171e 0x1abc24680010d3e 0x9400d84f10012 0x24009888e8013) (w 0x42c08c4009804a 0x6e67380348027 0x6a004c6c30012 0x2600486c300aa)) (q (w 0x462012c57b14bd 0x260c37640438a52 0x116400489928093 0x26361801b0012) (w 0x9a200dc6170231 0x378400440698106 0x24a438989328013 0x1ae46728db3126a))) (q (q (w 0xf0c1ce811f0012 0x2ae0048a048107 0x163c005844b1439 0x2ac4f3876d097a) (w 0x2f3a055c00908c6 0x47c05580b58d72 0x2882055c11f1442 0x28746c240c7823e)) (q (w 0x18742c9800b0896 0x31c25e80ab023e 0x35c3d28a1c818f 0x34630e85931722) (w 0x16a2070c11f17e6 0x263c28786c519d2 0xfc2b587091046 0x152429e85930016))))) (q (q (q (q (w 0x16442bd80e1018e 0x47c0ab819f005a 0x2ac17786930d4e 0x47c51080010106) (w 0xf0c54580b4805b 0x922016c02d023e 0x91411b82b50ce6 0x2ae5548b908107)) (q (w 0x1b5c35c85950df5 0xcd4103874e816b 0xa641a2823f0046 0x6a4434402383da) (w 0x21a2063c1af1166 0x2122070c1b9026e 0x21a2072c833037e 0x462073c1bb0382))) (q (q (w 0xe40c240fb841a 0x8e36081190046 0x42e2c785930019 0xa8a088c56f03b1) (w 0xbcc5a987450a92 0xeac17b850b0186 0x3c0234115837e 0x4ce1608ade823f)) (q (w 0x152097c001025d 0x1c4c16d413789ae 0x52e22f83a6828f 0x2072c0e701c9) (w 0x30424440e79c7e 0x61633f8560829b 0x13320c8c6a70931 0x1adc17241a98d72)))) (q (q (q (w 0x6ee2c982168373 0x363a0e0c5250781 0x73c14041c98182 0x76636b854283af) (w 0x28a0f3c6bb057d 0x1a9c16640a3814a 0x7b627b84fc814b 0x148a0f7c1f90789)) (q (w 0x13542b641f58d56 0x2ce28580b2841b 0xb5a108c69b0b81 0x1454184421585ea) (w 0x88e35385bc842f 0x462112c2830231 0x7a408c4229850a 0x8de144811883d3))) (q (q (w 0x46211ec6150231 0x88408c42458c1e 0x1b603681188443 0x462037c06f0231) (w 0x18408c406580ca 0x16602c811880c3 0x46202fc05f0231 0x82408c4207840e)) (q (w 0x89e11381188413 0x462115c22b0231 0xdfc20141198462 0x297406183ab06ee) (w 0x81c195423193ee 0x4ac1b182df070e 0x4fc00a82b48493 0x83c5e140bf817e)))))))) (q (q (q (q (q (q (w 0x946075832e849f 0xb7a016c05b0059 0x5aa07dc0fb025a 0x9b427a40d381a6) (w 0x33745c8412d9b2a 0xe8c243880e84af 0x9ae29b8d5484d3 0x59a136c5131039)) (q (w 0x13841358cdd0ace 0x9b46ca89be82cf 0x260427081671722 0x140428a89931346) (w 0x2e42135c4ed0a1a 0x5620b3c16709c2 0x1bc385826d958e 0x59c08e89bf01be))) (q (q (w 0x21a427680df14f6 0x1c54563416784d6 0xe7c033826c84eb 0x26ec13a898902a6) (w 0x9b666e80aa80cf 0x21a40b3806713dd 0x172033c4ed04d6 0x26ec03380cf04ea)) (q (w 0x59c4f7826b10d2 0x264c5538bf280bb 0x844d189810a12 0x86135886900ba) (w 0x13b40108ad11379 0x1c29a8b908043 0x30944de40078c3a 0x26ec0048b3c80bb)))) (q (q (q (w 0x35c071839e80cf 0x125c27281d901a2 0x209c25f40cf9286 0x125c6bf859101ae) (w 0x26041bb89b281a3 0x26f2071c01b086a 0x2fca0b3c9dd1312 0x250c00489bd023a)) (q (w 0x34245e7426b82ce 0x3460688c5c84eb 0x10ac4c98d7107f6 0xe7c0b58509093e) (w 0x1bc032805b1302 0x250c00489bd09da 0x26ec13586b902ce 0x34606889ba84f3))) (q (q (w 0x260412283eb04d9 0x35fc06889930a12 0x250c00489bd09da 0x34613c826b02ce) (w 0x9141f581bb0155 0x12744c985091302 0x26f427680d1092e 0x9ac0b389430012)) (q (w 0x118437d40ab84f2 0x10740038b9109ba 0x127434186b91552 0xf9c26d8d8c81a3) (w 0x1a0c35c80d104db 0x1a0c35c826c81a3 0x26f43768c5c84db 0x363213fc6830012))))) (q (q (q (q (w 0xa0634186b909ba 0x9fc2ba84450419 0x2e4425d828109c6 0x250c136849d1376) (w 0x14cc4828c5c841b 0x34411e820d084e 0x250c00489bd0d06 0x31744de40d19376)) (q (w 0xc14131420d8012 0x18cc149880d15aa 0x55469e84a501ea 0xa450387f11962) (w 0x1dc43ba85ab0022 0xa3c09189b303fa 0x24a40ef823d05de 0xc5c705819b0232))) (q (q (w 0x2d6c19883df04e6 0x26dc4af81f902ea 0x46c45986b90d26 0x223c06485f90d46) (w 0x83436b8c4b0002 0x264c284898101a2 0x2ac4da8009137a 0x250c13589bb04f2)) (q (w 0x48e0b384ed0042 0x1fdc3f882cb1455 0xf4453387710eea 0xd9420b81df1252) (w 0x113c22289b304be 0x35a431f81750892 0x8e41128333067a 0x8340d48b910246)))) (q (q (q (w 0x14244c080d11896 0x223c27689930192 0x1ae400086930042 0x17e4351827904d6) (w 0x26f44dd80ab136a 0x2ae0b389430012 0x71406780d70091 0x2ac62e84970dae)) (q (w 0x244de826b1376 0x2ae27681671286 0x5246ca81a91721 0x13844a18707137e) (w 0x12f40c38416819f 0x33745c88d950772 0x1282068c4e1092e 0xa7464683eb0b62))) (q (q (w 0x2a2c1f2837501ae 0xdec06883ed079a 0x34627084970d72 0x260461280cf1379) (w 0x104412b40cf9376 0x33a091c4e10772 0x13b461289bd0a2a 0x172067c0ab10d2)) (q (w 0x2ac43489810a2a 0x59c00d8b1e82cf 0x26f438580ce841b 0x13a43c440cf841a) (w 0x26fc6ca80d7000e 0x2ac01084ed019e 0x1e0b384e1092e 0x34402f812304d1)))))) (q (q (q (q (q (w 0x59c01084ed000e 0x140427f8a4e800f 0x21a427680071346 0x142c52740078156) (w 0x21a400389930a1a 0xb2003c4ed0156 0x462001c003092e 0x8240cd402183fe)) (q (w 0x17e08f89be805b 0x26fa055c49704e9 0x19c02a40cf801e 0x10d436440679326) (w 0xb7c103824081a3 0x48e4aa836d053e 0x19e568852700cd 0x26f4263811d18b9))) (q (q (w 0x33a033c9bb00ce 0x7842dd40cf95d2 0x2e420b3c6990c6e 0x54439f81d90a7a) (w 0x18142d789431302 0x6e44dd84cb1312 0x17c440e89bf023a 0x5464dd85f9136a)) (q (w 0x836468858f1721 0x90610e81b903b2 0x19d42a487870955 0x133c62a83a1079e) (w 0x208440b878314ba 0x21a435382f50826 0x3d4526834d1252 0xbac66e8c370f26)))) (q (q (q (w 0x1b5c00780070b1e 0x95e08e8c451166 0x3d40c88c99076d 0x1e4c275834d1252) (w 0x1ae436b8007186e 0x23445c8425f823a 0x4b44c9825704c7 0x6e40a883ff07d6)) (q (w 0x9044d9868f043a 0x26ec38389bf023a 0x1e3a096c9891286 0x47410e81b9041a) (w 0x223c1b38be8841b 0x39e05680c901ce 0xeac07384b70b35 0x522073c9b3000e))) (q (q (w 0x6e407389930a36 0xe32073c241043a 0xd3444781cf046e 0x85c2678dbf1092) (w 0x27dc073886901fe 0x205c3c1874d14ba 0x1c17783b71042 0x1a3c10e8c451166)) (q (w 0x1a9c08e82411366 0x129a073c20d1252 0xd9c4c9888f0f0e 0xe8417a80ff01ae) (w 0x1a9c0738001025e 0x4b44c0820d1252 0x22cc36b81510372 0x4744c48943188a))))) (q (q (q (q (w 0x39e4dd8707137e 0x20843c18bff0571 0x96434782f50d8a 0xd340fc89b31252) (w 0x2e4432384e5055a 0x4bc25684830bb2 0x311445986b9000e 0x21a2096c6a3023a)) (q (w 0x28dc2998d770caa 0x97c41084970f06 0x24a419e8465076e 0xab41a681f915ce) (w 0x1ae400386470b26 0x4b43518c451166 0x39c4da811d0352 0x250c4dd8707137e))) (q (q (w 0x98c0a4c1511312 0x26fc08e80e70352 0x12fa106c9bb0e0e 0x264c24b80d70a36) (w 0xacc44780ad0192 0x1cbc1068317067e 0xbbc14783b71042 0x6a40968693000e)) (q (w 0x26fc07389b5023a 0x26244a189bb0e0e 0x382a06bc14902a2 0x24a41b281db069e) (w 0x1ae44c4894301ae 0x26ec38389bf023a 0x3d417440d781ce 0x223c05d8dbf1242)))) (q (q (q (w 0x1d3417c8317067e 0x23440038d871042 0xd940ed817504e6 0x1a8c62288b30d72) (w 0x26d408e81a9025a 0x30c04189fc841b 0x64c0f589931366 0x36fc1aa8357111e)) (q (w 0x83449480ff1aee 0x1e0c3a6872f13ee 0xbe46c38821102e 0x5245c880d710d2) (w 0x6a4351812d0d26 0x311445980e7136a 0x250c4df811d0dae 0x26dc4dd89890e0e))) (w 0x41c151000e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12953264180),(1,7969961830873352577159),(3,786521),(4,16711688345),(5,119860593524871),(6,14631420108),(7,2072663),(9,12953313437),(11,16979255381),(13,16712016073),(14,126458736918671),(16,127555161096231),(17,1139537713747648564),(18,103069153806903758899773472),(19,1035937878343753792),(21,1121518365959504032),(22,792729752691605639),(23,138001326964788),(25,1139536063003525172),(26,117658012811350),(27,7261870192367526728186649626689543),(28,118209782145156),(29,116554742792257),(30,16644735060),(31,126457259958377),(32,136347495833687),(33,136905708183753),(34,106115154108468),(35,139104932773974),(36,76473782489603825892761810),(37,109960827248721),(40,3980827314777149895676534146266260549711142937),(42,8322211925),(43,9224480028478599020716),(44,9731907719),(45,10268778631),(46,118211795157088),(47,136903559970912),(48,9731907717),(49,7969916788280344584325),(50,10268778629),(51,10268442711),(52,160631556181250641396801947504194756010001),(53,7969898769480768733329),(54,13490069641),(55,13490135177),(56,68725986885696),(58,386578382959305066761281567924922548912145),(59,1207024624592855044),(61,62870636653085369849487502),(62,7822320292946741272648),(63,702645114753835061),(64,5756068781163868618805),(65,991328),(66,389300641935232441916208542080267184160785),(67,12953534641),(68,106113543577652),(70,108505446021267780706549782),(71,131402243891334),(72,9150553418602596302968),(75,1785062513063979080228054243680278),(76,255046177048816334215395442708),(78,86867794649167),(79,130869245464505973024653331),(81,74357276821028091041325203),(82,299612924825278217823925477414),(83,16980295801),(85,609136020532996767301737037958),(89,8296198800007900205062366265868313),(90,139104194584735),(91,105563317608472),(95,51180957199636971123029077194782720005),(96,2040039),(98,881479806750249125659288428580),(99,86871619674145),(102,139103523274924),(103,6443163713),(104,16712122597),(105,959350843269759108),(106,86321663098932),(108,117107988783156),(109,2048741269480695421768562722938885),(110,139103053717710),(112,85772108046369),(113,107603585473648797623779413),(114,83572547919905),(116,40877614981350712287078843122203680841),(117,117108525670452),(118,117107988668468),(119,5756068780064155664437),(120,127006546518191),(121,7822122130718134927413),(123,14647012049144898576388),(124,2535519096039289704697708442468372),(125,118210252169351),(129,1107991623890296884),(130,933434598162037659675272847389),(132,702645112270397461),(133,14967038156),(135,257522661258232974810745610247),(136,1139532215585316948),(137,255042247670922653255986462727),(138,42038944987389951777354750123716059158),(140,127555161342088),(141,7969961819875954598024),(143,16980582614),(145,12282331286),(146,1139537713613619393),(147,12138371980050819481620),(151,139101173350424),(152,16711852233),(153,954873082366664793),(155,1531271707766267929),(156,69121965391603185937408012434232778777),(158,19275590939496133135402816916963901460),(160,93091900048575593386844185),(162,116555816558676),(163,136347025940567),(165,1117015317967151224),(166,139104932577454),(177,2393542229418190921537392270819348),(178,3791270980257068921272648355822667137034534916),(179,107599010100150317097590829),(180,287228385538451353318900047892),(181,9798992004),(182,136905707257952),(183,131405666943176),(185,136352327729249),(186,1139545961091547310),(189,869299194170695825),(191,46526894756168852035425905867848097812),(192,139101174423725),(193,138550679707702),(194,8191322751510859112615),(195,1135028616763678876),(196,767558489734897463723091550235),(197,1139545961493946525),(200,11437526295343385714710),(201,139102516682909),(202,7449862207),(203,106115556941876),(204,2821300177236061059605807082560269325929971720),(205,96768164659336),(206,609136020754245087501185441942),(209,1030000268677159626225790165009),(212,15436832983),(215,711652310518341665),(219,106113610686516),(220,139103724822735),(221,1040450275608486089),(224,959382182840967301),(225,4848048047966142291586688609730582),(226,1139529467410661583),(228,137455665397966),(234,8376914972192890116656486093996054),(235,106115154288785),(236,1139536614706045121),(237,139104194404535),(238,76473782489595028256030880),(241,17282012686477014263365474452278247429),(242,7221260810945623479514783197593604),(243,137454926880940),(244,11611185285),(245,1139548160047816861),(246,255046177048793809618980880415),(247,999919528229478572),(248,18777455066105985320142322010513727513),(249,103367511445551387431854102),(250,2089306088687998771623656480251911),(251,7084410015748688412725),(252,12953575596),(253,131407076245671),(254,1026915284114505781),(257,1121517267924459716),(258,7181353014),(259,12282355879),(260,11745419399),(261,8458230304333398930565079306412084),(263,15503646887),(264,8458074323888559693647280920403988),(265,1906764406486890619799745604034580),(266,2454458795566284514174299197874196),(268,9297843639466133823521),(269,13134644792563942072388),(270,139103724642493),(271,1134990676565172248),(272,15637815463),(273,20106926453281723081572508563436462105),(274,12953460909),(275,15637717129),(276,11879686289),(277,127555161342116),(278,41543364900656515875497789603230171189),(279,255041944922882352690147565590),(280,69288544836535373050657345516545155097),(281,127555161325704),(282,139104060022941),(283,12953460881),(286,15638241481),(287,103366039478324),(290,15638257865),(291,108202698242201285713911815),(292,64986884071754269598146717),(293,968380035039117471),(294,13208945173718608044105),(295,127006546518194),(296,959372834509135924),(297,17281748995341499459411999600389832712),(298,59485224696296771090072243376925253698),(302,693273021577825671729526317081),(306,15089733919008555704326),(307,108203214755541699262930991),(312,1035932929870848134),(315,139104932839644),(317,74960521948436180108910646),(325,2393557092255555536858890199359513),(328,419245490366227134823456305071734728589318),(330,562195155522347531545501422615244543737900),(331,15827698258648691277843),(332,12282388532),(333,12550823988),(336,103366039601204),(338,837769598262722613),(339,2535519104199723463555937063870484),(340,279808000370424893023302664236),(342,139102114029751),(343,11074052148),(344,20273120547287931907608586984765292594),(348,103366039732276),(349,131407076188334),(350,103914923008052),(354,103365100077108),(361,100062068219958),(364,309514329519489523862856769561),(366,32039670540121858879045636),(367,104465886920854),(373,120410953269398),(382,126035128804232467466305562),(383,307041168638461097597651427356),(384,115156272266314690425823330),(385,886468435123296014099766763527),(390,1135024761425633366),(391,139104932519988),(392,693273021577830175329086578713),(393,138552827191382),(396,1117010363386044513),(398,139100905775156),(399,1139548159443443764),(403,864791187838902297),(404,106115154231348),(405,106115557081245),(408,75566940559939765464973500),(409,1139531665762689197),(412,1135011021691519029),(413,139103187878076),(416,684615317376630808),(420,8458230301613315836432163663282228),(424,136347495702615),(428,7822320286348798533641),(429,1022565072027804383796517068822),(430,1139516821416157343),(435,139103053660317),(439,12819202207),(443,13134568225872584286281),(457,1842008532686258180),(458,139102986444852),(459,292180448775620523464566497305),(460,869282146773532688),(473,1787965337157812228),(475,13872496536165005320245),(479,7674638247921714298889),(481,968391028141875336),(483,9335174019664469196956),(484,2454463747326330979734555761754132),(485,136347831435361),(489,119688268305299409180672066),(492,1126030763625996460),(495,12953460911),(496,1117009262330716185),(497,1823994134176776196),(500,954848892909838389),(503,108203030288100962167349295),(504,626472017302801890183484768309),(508,954848893110493205),(512,487343502470207877911899766312926108500004),(513,1032472521277227706945060118553),(514,11611185204),(516,107598678099293235598630980),(518,812120101089506725772176596997),(522,1121518365959446678),(527,70125851971419304699134088),(528,2231322579063310946033274303594518),(529,56494542842844045061542538519756570630),(530,15053020595190753755202),(535,12618126937555850543126),(537,14227767361),(538,16712016101),(539,19275996696640531701773554442528407620),(540,1139541013222342862),(542,8523413691030601842860),(544,129661463572743782413180940),(545,16643792961),(552,869295345410384017),(554,59489605733910268203474826212166672452),(555,16913006716),(557,139098758209588),(564,8377254210680557868213836144230422),(565,14647043593583743614985),(567,123314603042287727034376258),(568,103366625961301252495368217),(570,126035128835749417312296977),(576,106114684526745),(577,139101979811892),(578,869295345074602036),(581,812120101642945080629511397444),(589,137999716352052),(596,12544200349672429617172),(598,139104060186676),(601,93694961019345754533568543),(605,8744729581171271843976),(608,1139548159980568748),(612,1108009767241474100),(615,93696104730988573517619222),(616,304565894498710824090293936201),(617,5756068751473296187416),(626,1139536614236217537),(631,7516782656),(633,693275741587137331949891428374),(636,15973703895),(642,5132068669567430967317179759722560),(651,9298113876332685008950),(654,1135023664799686749),(656,954848890426499165),(663,138551350919265),(665,121510263644316),(669,1076464776828543126),(671,16712122569),(672,2040009),(689,139103590424767),(709,74357129229057803179794585),(710,262472003637517751443241058334),(717,102762421305909871135760404),(718,106115557081140),(721,16643981377),(723,66498779337617298539855896),(726,1031445275377049801),(728,15436906723),(731,1117018059967373385),(747,9297807599670575439881),(748,139101174472756),(749,2231322579062941979623303044972566),(751,1076488417872240814),(755,9335088455119839699132),(758,1842030525603495980),(762,1117015317564457080),(769,138552828133500),(772,1126036810470269087),(773,16711024712),(787,695755551375809803273168797718),(794,107599010100150317097787465),(796,13429788193594314162220),(803,139104731390142),(808,131407076245678),(891,139101979844796),(896,15973728446),(897,116011228913830),(911,118210453307551),(912,262470492037476332793191841836),(914,14647012062339038109700),(915,28317776302989068642133190450579977017154502541316),(916,9924825742699498405954),(918,3514653),(919,3547445),(926,977398225181523992),(927,139103724863681),(932,99437395434389155948429320),(934,3547417),(938,3547421),(939,1108016912255041711),(941,3547423),(946,1121515609998917656),(948,262463237744553761983627837444),(961,3547447),(963,702645111196655637),(966,3547457),(967,139103120662711),(968,9335079444064575684662),(969,137453853221047),(975,3481929),(976,3514697),(980,14610298737421724516418),(985,14905446626656480772125),(991,139100503294127),(993,1004424227167240348),(1015,122609909473438),(1016,3481957),(1019,3383655),(1022,3481959),(1026,12101964889459450839107),(1030,124826092412252981700476978),(1044,3416445),(1056,16912220225),(1071,900825486174462024),(1090,1491011),(1120,137455665397950),(1127,99135754568056224505602065),(1128,16980222140),(1130,107598678058758090038738980),(1131,1139537164461859022),(1133,1022571721747150195846537592854),(1154,1139548159980830924),(1167,8376892688969619483514553105850423),(1200,76473634888614243275817118),(1207,125357748330601),(1209,2150175607069896720337864199553028),(1229,684599925623136277),(1260,138551887667272),(1264,9335097462319430082761),(1275,3416421),(1277,12618009843414641926169),(1278,11363577188362450542617),(1281,3383639),(1283,3383607),(1284,93997229354213564211183624),(1286,2393542236369772647757286555721750),(1293,93694961032856553415680031),(1294,16980476124),(1307,16980345020),(1321,1126035161202827423),(1326,3416405),(1328,1049444274347475008),(1336,16980476092),(1355,104465887019158),(1360,1107989974219931795),(1364,8560262140434176327816),(1366,3416373),(1372,2924885),(1377,2040040),(1378,9297843613625530097688),(1382,136904767701046),(1384,2040024),(1395,139104731644126),(1396,8389394497),(1397,812122821762973238486863757380),(1402,1121513969188143256),(1409,139100905914525),(1416,138548666441752),(1418,8412616123095850721344),(1425,126456051982423),(1427,19275672138467955724196192034754838548),(1432,869298094457749649),(1433,8154415732221512163463),(1437,11363577185613537116185),(1440,812122821652252239999162458182),(1448,864776896871931929),(1449,1866199586675050582155596822396948),(1453,139104731644094),(1457,954868681702907988),(1475,106115489857681),(1476,102762421323924269040902169),(1478,812122821762932697843678519313),(1483,103064763441275221303656456),(1489,17281748995341499459303909360840900616),(1493,106115489849489),(1494,940872213290279999756806357052),(1501,139101174472878),(1505,106115154460838),(1509,963880278937100359),(1517,812122821762932697843544301585),(1522,108202919607636520111366182),(1525,13208332683068834390054),(1532,139101174423712),(1539,7969930299079092404295),(1542,9298185943824139460677),(1548,812122821762973238486863740936),(1549,1866199586675050582155596822380552),(1554,16711868629),(1555,139104731513022),(1562,139102650876063),(1563,139103120842942),(1565,693273021504043187489376247827),(1568,9335169512215812751480),(1569,157906306158329487247986210662206088093716),(1570,139102650900639),(1572,9335169512214873211000),(1573,972895731106570441),(1574,9335169511116435325048),(1580,623990692851703272654506631235),(1581,1126030763626258622),(1586,1004420927289032734),(1591,139102650818719),(1592,7932964710997578661918),(1593,1135029716073283614),(1599,1135012121739755550),(1600,122609975820318),(1603,139104060407987),(1615,122058743996573),(1617,1004420928631373854),(1618,1121517267924459668),(1620,1032518464258541976168451186756),(1621,157907136925826852820406775541618763341849),(1632,954848886466486293),(1635,138545982087233),(1636,16912228417),(1637,16913006689),(1638,131407076245695),(1641,869298094659051665),(1646,120411020517574),(1651,16711868569),(1656,1139548159443722414),(1659,7261394823392441142168785078640663),(1669,108203214796074095909396553),(1675,131407076384942),(1687,139104932839614),(1693,102762421346446116274118676),(1695,103366958002694580072947734),(1696,990910679573217413),(1718,881448370989392170525762625604),(1720,9076770979996205965462),(1730,16912425057),(1734,1126035162209697998),(1739,74357129229057803783684231),(1740,139102986592444),(1741,139102986444957),(1749,1135043453593198689),(1750,16711868617),(1751,9076798003793396162710),(1756,138555109081185),(1757,93093892567155380354195476),(1759,693273020434118519865450110998),(1761,16040902799),(1765,255046176938117856474140295190),(1767,1130524467044843668),(1776,16711852185),(1782,15906668685),(1789,137455665529022),(1793,137453853139116),(1797,968378385771577497),(1817,106115691421853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722623 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ea06bc1df0335 0x101415c40e786ca 0x1b5c468850481f7 0xe2208ec94d043a) (w 0xd94127884b08a2 0x8540cc893300a6 0x4744e3896f0756 0x13bc28783ff043a)) (q (w 0x22ec0d586910946 0x25346c280a7188a 0xbe404187130e2e 0x8e4328412d8186) (w 0x3d415681db0246 0x1a8c10a83c91266 0x30c09689d1007e 0x13bc28783ff05f2))) (q (q (w 0x311445d81ab0d22 0x1c5c4a68d85014e 0x3ea096c0830e26 0x191c0e281f90d16) (w 0x24ca07dc5d90d72 0x474011896f042a 0x341b381a90212 0x4b4241839501f6)) (q (w 0x1b0c43985310356 0x22ec277850f07fe 0x25346c280a7188a 0x128c04187130e2e) (w 0x53c08c40238d22 0xbac6d783910bbe 0x1e0c0c880f5044a 0xedc052882103fe)))) (q (q (q (w 0x19341a6893305de 0x87461b878f03de 0x1ae40d4858f09f2 0x2961ff896f0002) (w 0x9bc04c81df0455 0x2d6c2ab80c904e6 0xda44e886191132 0x23445dd821d067e)) (q (w 0x1b0c4e380a5001a 0x435c850f07fe 0xedc2a48104814b 0x1bb444c831705de) (w 0x18ec0f588d11266 0xfc139800d1c16 0x4745ad81750b1e 0xffc052856303b2))) (q (q (w 0x1ae436b84ef0a1e 0x42518d85014e 0x1c4c38b894d0046 0x15cc482403f8106) (w 0x13940fc82250902 0xfc21384310c8e 0x1ae436b84a30046 0x361438b894d014e)) (q (w 0x2872011c0830e26 0x76406e858f0872 0x1364024403f89ca 0x1e3c0c0812301ba) (w 0xfc24b86d7055a 0xbd4177812e814b 0x3ec052893281f7 0x112c196822c81f7))))) (q (q (q (q (w 0xe544828a1d0de2 0x88c43941058dae 0x191c0e2834d0a36 0x1a34146810501ba) (w 0x311445d86b90dae 0x24cc4e3868f092e 0x4760dc81248233 0x4742d880a50231)) (q (w 0x267401f896f01f6 0x36141ff80a70046 0x1c5c38984ef129a 0x1ca403b40238106) (w 0x5dc0bc815f0032 0x1de11b838e8033 0x16e02d806502d5 0x342a032c0671345))) (q (q (w 0xcfc19840678ce2 0x20e1b286d7055a 0x29e43b8c4510a5 0x71c125812b0339) (w 0x1ae40418c73117e 0x311445940fb86ca 0xec46b64119937e 0x22fc0d58876824b)) (q (w 0x6a40f5800c825b 0x36ea097c6d709ca 0x5d419887bf062e 0xd9435d86d7055a) (w 0x8dc03682328293 0x53e397814880db 0x21a20a8c0ff09e5 0x2aa4006406580ca)))) (q (q (q (w 0x1bc28f8cdd0376 0x15ca0c8c3eb048a 0x1cfc468858f06ce 0x6660dc821d03b2) (w 0x1c0c34481810879 0xd94107824f01e2 0xdc429d83d881e3 0xaec0c2419d8472)) (q (w 0x67416f8a9718b6 0x21720cec685030b 0x179a0dccc650356 0x31fc49b41bb8332) (w 0x4a60948d96838f 0x11841b7822900f5 0x363437f86fb0116 0x164030816a80f7))) (q (q (w 0x22e0b0809e80c3 0x1a3427580a90549 0x2b9c2d8835f08ca 0x1ae436b84e5184e) (w 0x67417140a9892e 0x12e40e241618d72 0x7be026819a833b 0x235a106cb1110d1)) (q (w 0x4ac0b040a98152 0xfc2d881048257 0x125c35c856b023a 0xe4550816a820b) (w 0x5860df81b88073 0x2192082c0a50209 0x8dc124421589a6 0xacc17f82b4842f)))))) (q (q (q (q (q (w 0x88e26c8ad0843b 0x1bd40c2863f0be9 0x1b5c16f820f029a 0x48a0c2c1230472) (w 0xd1c0c2420f89b2 0x4ac45f41858246 0x71e49b81c718e6 0x22ec1cb8ce710e5)) (q (w 0x274435582770b2a 0x36b449142298182 0x88c0c2422b926a 0x8a4581893306e2) (w 0x169438c8277146e 0x78a0c2c5490886 0x112c10141e3876a 0x287413b899d0216))) (q (q (w 0x15240c284430e32 0x8a62ca8276830b 0x42c1f8863f03ed 0x30450e8277146e) (w 0xde42a481f78d66 0x28a0c2c443030a 0x4aa051c00d0b62 0x3322095c0c106e6)) (q (w 0xf543d44185830a 0x30ec0a1840708d6 0x42a0a1c7450f3a 0x12436b827703d6) (w 0x12628c84970dae 0x1760c2805d1325 0x48a0f5c6ab072d 0x8b649482238446)))) (q (q (q (w 0x8a412d88b303d6 0x21a450e8277146e 0x1c06089b50a92 0x1760c2805d19ce) (w 0x262c355850b072d 0x7ae43988bb1266 0x1760c2805d1081 0x35c42d683b90145)) (q (w 0x1fc04080ef0156 0x80c28c8ca51a82 0x1fe35980c1092e 0x17602e81851379) (w 0x24fc4a1855512a1 0x28e35980d08103 0x2ae4f285551339 0x3be4ea8555132d))) (q (q (w 0x4b20c2cac510c9 0x80e0cf8219042e 0x15246cd807f0a41 0x9dc31d810a842f) (w 0x366c4404219943a 0x8ce6cd88908453 0x247414780ff012d 0x24fc2838223064e)) (q (w 0x5846328317068e 0x7dc13b8a370092 0x9dc0c0820e8093 0x15240b0c6b30d96) (w 0x6d407f813c83ef 0x330444588af062e 0x28dc34e828f05da 0x26544928d9b188a))))) (q (q (q (q (w 0x6ac2018142841f 0x11ec1d58879062e 0x225403e8c45146e 0x8a41768d9b1126) (w 0x154c2ab80c30466 0x7dc442820f0a96 0x36b427685f1086a 0x85c3658c250d92)) (q (w 0x1acc06085490092 0x1fc10a404980ba 0x1524024885d1b36 0x3094040404980ba) (w 0x1a140fd86fc80fb 0x2682040ca9705be 0x7ee05581f78e1a 0x3f43348d0b05b9))) (q (q (w 0x29743fb813b0b36 0x1e8c3ce879b0e9a 0x16ac2f9805317b6 0x272c4c780fb109e) (w 0x30c2aa8c0d0406 0x36b409981fb0aa6 0xd9410280390022 0x131c16380e703ae)) (q (w 0x2ac06080ef0a3a 0x3ee3598c2501a2 0x3f66518c9f115d 0x7ee6398c9f117d) (w 0x2834101caad0439 0x6ac07f81f10286 0x16ac2f9847b03f6 0x30344ef89cb131e)))) (q (q (q (w 0x152c2a980c30aaa 0x36b409981f70d3e 0x145c14782ed0d56 0x2ac06880fb110a) (w 0x309428e80ef02e2 0x1f635980c100fa 0x12403e8c250309 0xbb4028404980ba)) (q (w 0x2b0c494898101c6 0x264c0d081611b5a 0x1fc447862d1366 0x366c50e82190232) (w 0x21a44af89b70dc2 0x68a03ec0c1136a 0x75c42489bb0422 0xeac06089b50bee))) (q (q (w 0x27a03fc0d11366 0xecc05987bd0312 0xb740b288b30e4a 0x115438f83d3084a) (w 0x1e743fc803702fe 0x78c118877d0e8a 0x24a414782ed0d56 0x16ac2fb83ab00fe)) (q (w 0x3446d689b31302 0x157c2a6855b111e 0x26fc61289930186 0x257c43489b500fa) (w 0x1244a18007136e 0x1742a480c10d66 0xfc0828904806f 0x253c2a4803f8dae))))))) (q (q (q (q (q (q (w 0x226a024c03700ba 0x253c03ec5571b36 0x26f4024899f0a92 0xe2024c03700ba) (w 0xe635c80e706ca 0xdc4de80491b71 0xc6c1ab8720806f 0x109413280f902c6)) (q (w 0xc8c07c404981fe 0x3fc212804904ca 0x1fe1d6840c8093 0x34a04fc0531095) (w 0x1cf42d38d410006 0x4d4263899f092e 0x15244f3807d0167 0xdc02e894f137a))) (q (q (w 0x15c1af838a80fb 0x1ae424086d7044a 0x253c0e689e7067e 0x54c08b805a81a7) (w 0x37c0e6803702b2 0x15644cf889b0e7a 0x131c4de807d0aaa 0x1744a78037026a)) (q (w 0x36aa01bc03719ce 0x16e4de89e30e7e 0x2cea01fc03f133d 0x2ab45038727003e) (w 0x1d143a184910642 0xd54593809716a6 0x310c07f8dbf06ae 0x141c00fcc45117a)))) (q (q (q (w 0xa3c176803f0d3e 0x6d44ba89db006e 0x24d201fc9d30176 0x111c04a405d814a) (w 0x74c03c8c8700c2 0x370c139826f05c2 0x2fe46208175000a 0x311401c81db06ca)) (q (w 0x21d401f89350d82 0x36ac02d889b137a 0x2a201fc9bd13c6 0x37402e82c70b26) (w 0xa3c176801e80b7 0x6d44ba89db006e 0x7e34f89d30176 0x74c22780610129))) (q (q (w 0x146e1865104de 0x76c5fc814b0f86 0x24d4622878f0072 0x267c1f08533003e) (w 0x226c4de887500b6 0x11bc2d44005807e 0xc843f2857b0bda 0x25c3a68c27091e)) (q (w 0xd341ab8355164e 0x22f462180ff02a2 0xdc14782ed188a 0x6d44f1897513b6) (w 0x7e34f86bd0176 0xf8400f80f11269 0x26f4002811d133e 0x26f46d588751136))))) (q (q (q (q (w 0xd5c101400593c6 0x6ac0a88c430e8a 0xa3c1768c45117a 0x5c41bc89db006e) (w 0x1a7c4de83e10dc2 0x140c9899f0186 0x3c4041401f90ea 0x1400f89350d82)) (q (w 0x5cc4de89e31b56 0x1ae45294005937a 0xeb4093807e803f 0x1cf40e280dc8073) (w 0x131c4cf80b3092e 0xfe002894f026a 0x16e00282c704f5 0x2134255806700e9))) (q (q (w 0x7443aa8a5d0fee 0xe3c3f287dd0fb6 0xf7c0d285a90d56 0x15ec4e9831704c2) (w 0x6640dd8175117a 0x1ae462281d90ac6 0x11ec4ba89db006e 0x32434f84a313c6)) (q (w 0x16c49a85031136 0x263400289bd007e 0x23442b9405b929e 0xe442c5849d1b32) (w 0x309c0fc8225067a 0x22f40d285a90af6 0x2d041e886b9188a 0x1ee452e879f0fba)))) (q (q (q (w 0x140c02d89c91a76 0xdc01f84a30192 0x11ec4a7889b000a 0x36ac4de89e3131a) (w 0x5aa01fc9e3137a 0x125c00183c30382 0xe037851f133e 0x341dd841f13c1)) (q (w 0x3662006c23d09ca 0x7e42998c4b067a 0x1b5c35c8c271b1a 0xf7c13980d680b7) (w 0xc5c5dd8b5b056e 0x111419986f503f2 0x137c1de84bb082e 0x1a7c037851f0122))) (q (q (w 0x17d435c80050006 0x4841b2808080bb 0xa40fe40618d72 0x8e41ef82730336) (w 0x1002014cb5b02ea 0x1dc43ba87f70fe2 0x212033c5ab0be6 0x1fac3ad87f719ee)) (q (w 0x1eca03cc6ab0fea 0xb2408683e300d2 0x1754400875b010a 0x235432d8653076a) (w 0xadc15a80790b76 0x17cc064869f00ce 0x301c355828f0b56 0x77c0f480f30136)))))) (q (q (q (q (q (w 0xccc37b819b088a 0x9c41c083830486 0xfa4014834d03f2 0x1ac0ab8155109a) (w 0x278c44d897513b6 0x27244e984a300de 0x1da2014c9350876 0x56c0ae8073048e)) (q (w 0xc5c0bb817900ea 0x1fdc39686f507de 0x1dc43bb884d088a 0x18c1de84bb082e) (w 0x24426f805d0022 0x18449a828f0052 0x16c2bd85f50b26 0x344e485f30b56))) (q (q (w 0x1ae40c889d30352 0x69400184a30192 0xdc037811b117a 0x278c44d897513b6) (w 0xfc28f894f137a 0x110c4de8db9000a 0x11b42454003937a 0xc38680d2801b)) (q (w 0x110c4f189bd000a 0x2e5c2544003937a 0x22bc00f893e800b 0x88a008c1ab037e) (w 0xa63c9801f8302 0xbb417b8925127e 0x191c19d403f8dae 0x4f41a68317184e)))) (q (q (q (w 0xa3c35580ff02c6 0x16c014892480b7 0x34445789950d3a 0xfc38c893f0c12) (w 0x265c35986d70022 0x26740fb899d0182 0xa619f8b868023 0x176622883710f2)) (q (w 0x229c41f807b16a1 0x6f40df805d0372 0x3040cf81ab036a 0x203202ec6d70d66) (w 0x14e414786ab05ba 0x16a445283d50b1a 0x1f740a48b41024a 0x13c397879f0fe2))) (q (q (w 0x1ef43da87b914ba 0xeac2d58d3b1836 0x22dc45c88a9116a 0x18623d80390d3e) (w 0x3fc39781491259 0xeac69d8b530f7a 0x24aa031c69f1382 0x1acc0688791003e)) (q (w 0x16a42bf814280cf 0x1f744028069824a 0x1ee452e879f0fe2 0x19c1d585ab1a76) (w 0x184031805b040a 0x311456180d10be2 0x1a7c35980c1098e 0xdda030c71908f6))))) (q (q (q (q (w 0x1ae3dc80638fe2 0x18b431e8423128a 0xa3c0fa836f08a6 0xf1c69788d70316) (w 0x1acc63288a718e2 0x251c4a486e10d3e 0x1f74034406f8182 0x34ec3dc8a5d0fe2)) (q (w 0x3445308b150b56 0x9c4a3806f1586 0x1c6403089391292 0x4434f86b30182) (w 0x9e23d8003006e 0xcfc1af8cd31079 0x15ec1e38d2f0f1e 0x1452e80530272))) (q (q (w 0x17c403383ab1a76 0x8d470140619586 0xddc2bd862d078e 0x1ee452e87f10272) (w 0xc9c5308b151a76 0x3442f88061128e 0x9c17682f71586 0x4435980c108f6)) (q (w 0x9e00186d7006e 0x34ec499814f0f79 0x34445d89c700b6 0x274434f86b3188a) (w 0x18c4e340618182 0x108c316863d0f72 0x33341e384530316 0x30d405a859506de)))) (q (q (q (w 0xb1c14781f503d6 0x3044e8869f0d66 0x2c0c2b9406393ae 0x5346788a710876) (w 0xddc11c862d0c72 0x3dc3f881231006 0x1ee400a81e101ea 0x34ec04c81151836)) (q (w 0x22ec2f889c70756 0x24cc6378ac301a2 0x1acc030894d00c6 0x6a436b86e10022) (w 0x25c406089d100ba 0x7e00f878e802b 0xbb417b8933129a 0xdc02e8027002a))) (q (q (w 0x56001851909da 0x10540ff8be5126d 0x8dc329857b0336 0x1f7442783770b52) (w 0x3d40ef87f70fe2 0x1ee452e804d00a6 0x306c5a980990f6a 0x34460689cb0952)) (q (w 0x1c3466589d50bf6 0x4b2013c47b0182 0x1860cf871f0e1a 0x4435980271996) (w 0xdc00184ed0a32 0x1c344e54027802a 0x75c00c889c80c7 0xddc09285850556)))))))) (q (q (q (q (q (q (q (w 0x4e42d58099109e 0x24dc02987550fe2 0x1ee452e89d5038e 0x34ec38680050f7a) (w 0x316403186010756 0x1a7c35980c101a2 0x131c176820508f6 0x19e00180371996)) (q (w 0x6e4193812b114d 0xbdc03381ab00c2 0x13b428c8011004e 0x1c7a013c0150006) (w 0x164c04040618396 0x3d44998365082a 0x1acc0608b5302a2 0x640eb889880cf))) (q (q (w 0x19c17682ab1266 0x18445d800d0356 0x233c1bb86351096 0x1d343aa879f0fe2) (w 0x16ac04c87bd0f72 0x271c1d585f71a76 0x275c29789e501a2 0x5401389d112e2)) (q (w 0x1acc06080370022 0x36001851909da 0xd341ac8a09099d 0x191c35580ff039e) (w 0x2344088892503ba 0xcfc6cd808301fa 0x3044cb86b3025e 0x1745b1803f0dae)))) (q (q (q (w 0x30c4ce81f7133a 0x1464276800d1982 0xcfc1e3400d8006 0x16a4316857b14e2) (w 0x29743f887dd06ee 0x3444358d3b0f72 0x11ec060886d0d66 0xc01b80b710e6)) (q (w 0x2142008c873043e 0x6b40d288330052 0x56370819f014e 0x6bc072859500f5) (w 0x1b5c00a885d01c2 0x87c0cf86b30182 0x4643980030022 0x197416e80930881))) (q (q (w 0xac43f983db1832 0x1e7440486431066 0x73c2688377086e 0xa3c3558ca915ce) (w 0x42c0ee862d08a6 0xd9c42d83ab0b56 0x20c43588d114e2 0x1acc068833f1b36)) (q (w 0x30443685fb10de 0x1b5c34f887308f6 0x87c0018037016e 0x441fc80cb10e6) (w 0x13b4263800d0eca 0x16a006c0030a32 0x7c115401185da 0x1acc62288ad0022))))) (q (q (q (q (w 0x217c00180c1130a 0x1a7c4c584ed00ba 0xc28c897d0186 0x263a008c00d10c6) (w 0x444ec40158e1a 0x8b41e3400d801a 0xc5c19f833d13fa 0x1fc4071862d14e2)) (q (w 0x12a43de87b90e5e 0x34456189b30756 0x3044da89930d66 0x9f4133837c8023) (w 0x17ec60d804f0522 0x1ed43fb878d0b56 0x1ef439782b30cd6 0xbdc34f83ab0952))) (q (q (w 0x27f44948c6f018e 0xddc3168a71062e 0x1ef43dc872f0fe2 0x28c4d983ab0952) (w 0x21a427680111286 0x3044da89b712be 0x14644c9899b1376 0x12a455c821a8023)) (q (w 0x26fc0b6801f8756 0x26d44dd899b0022 0xdc00689811326 0x146427686b30182) (w 0xc35986cb0006 0x17ec30089c0801b 0x9e0048cca8023 0x360068ce70005)))) (q (q (q (w 0xe0068dad0005 0xc4f18041135d 0xa61a889ae801b 0xde2c4818f0091) (w 0xe2c1c783df1775 0x161c0af82fc807f 0x34001811e8083 0x19e176821280b7)) (q (w 0x1a612e81070c4d 0xfe01f835d1755 0x2752037c0030625 0x58a039c86d05b2) (w 0x41c0348067032a 0x17ec1eb820d0176 0x1a606084f700e6 0x1ce060870d13a9))) (q (q (w 0x1a6006802700d1 0x1a40da8027043d 0x30402d806f1646 0x9c4394069801a) (w 0x13dc03489e505b2 0x60c006805b00de 0x175c5d1406980b6 0xac45f80f50396)) (q (w 0x13dc2bd8583082a 0x3d4040407586ca 0x37ec32184670842 0x1e607486850f26) (w 0x1c344e585ab00ea 0x1abc060836501a2 0x11ec1eb85fb0176 0x1cc10f8ccb09ee)))))) (q (q (q (q (q (w 0x1cc0da821e80e7 0x72c04f8ba280e7 0xac20a88bb01ea 0xd9427b857b0b06) (w 0x37ec3fb824c80eb 0x3a42d486850fb6 0x274427b86af00ea 0x345a03ac3650182)) (q (w 0xe246fd87930672 0x12c07482370d0a 0x3444e380750b42 0x3044e884f70d5e) (w 0x1b242f88ccb06ca 0x21cc2ac80bb036a 0x1cc4e889e51796 0x3435780c10006))) (q (q (w 0x9c02d806f00d2 0x79a013c05b001a 0x165c143830b0ca2 0xac1c7817b0672) (w 0x1c3444e402b9662 0x9e02d80271132 0x9c4c5805b0029 0x250c03b8848804f)) (q (w 0x8bc0cf81b1069a 0x26d408382a702d2 0x1a6405d80070182 0x16ac03c4069864a) (w 0xd941eb86af0182 0x1abc4a1816d00df 0x3044da85fb000e 0x33c03489291376)))) (q (q (q (w 0x1ea431a89b280e7 0x124c24a80d108d6 0x176c229813b0ce2 0x7fc32887430fd6) (w 0x190c5e1875711b6 0x1e4c38080f50d0a 0x1c3c4a18365082a 0x257c35780730af6)) (q (w 0xf5c05d89b7000e 0x26ec06089b50bf6 0x16c4df80691252 0x1944c089a3111e) (w 0x1ce013800d0006 0x212445983650055 0x6cc0d881a11286 0x1a44948073033e))) (q (q (w 0x26044d1888f137e 0xc02d802700ca 0xc32013c00d0182 0x3400189ad008e) (w 0x21dc00489508057 0x3c098860280d3 0xac013800d0006 0x1c441ff8070801f)) (q (w 0x264a007c00f004e 0x1d1452e81370262 0x250c01f89be8057 0x6c11b8020807f) (w 0x5043b88a0705a2 0x22cc0268849007e 0xc4409f819f0362 0xbb4083802b04ba))))) (q (q (q (q (w 0x1aa405d8007051e 0x864a180c1136a 0x8449486b50a7d 0x34001805e8043) (w 0x268c44780210e1e 0x9c00780651376 0x342007c00d0006 0xd443340218d5e)) (q (w 0x25340048872804f 0xd602389b08057 0xfe060811f13a9 0x2b42a48dcf1bf5) (w 0x19c2d483a5069a 0x1f6c21b82ed1436 0x190c32989370f06 0x108403787c91406))) (q (q (w 0x16ac080858313f6 0x11ec27d83d70d3a 0x272c00888bf025a 0x4c4df8069131e) (w 0x304004819301a2 0x47c4a840118d5e 0xd4007803f0022 0x340988003001a)) (q (w 0x3401a8055028a 0x47c4f240118006 0x46001800d0022 0x441bc805b08ad) (w 0xcac11083888023 0x1c0434287571786 0x4201fc3650f26 0xc4d180478e1a)))) (q (q (q (w 0x30438689b480b7 0x6f4029825280bf 0x1c6719838e80d3 0xe4c16782970f01) (w 0x109401b818d04ca 0x4041d783a90092 0xbb414785890b0e 0x11cc01b835a80e7)) (q (w 0x1cc20484370fd6 0xfc49482ed021e 0x1aa434c857b0b0e 0x17c44db800712be) (w 0x22cc080862f0b56 0x22a01bc3d70026 0x1c9c15484950162 0x12cc05f863502ce))) (q (q (w 0x1e0c3a6872f13ee 0x1f243e0828f05da 0x11c421089290402 0xf5c01b806f1b96) (w 0x17c44c085ab0202 0x1b2402189b31166 0x250c35780d10026 0x11c4af8007136e)) (q (w 0x1a64007805b00be 0x44387800d0022 0xfe00988ba806f 0x17c403740438b06) (w 0x274406886c9138e 0x1da202fc6b50182 0x36c05884b302ce 0x1e0c4fb810f0402))))))) (q (q (q (q (q (q (w 0x372c14782ed00ce 0x1f243e085f10b56 0x27ec36489c71266 0x1abc068805f0202) (w 0x3044e880131176 0x262c27d89d712e2 0xfa021c94d0086 0x1c444a680430356)) (q (w 0x2744008800f1796 0xc4d6800d0182 0x13ba01fc0371376 0x26ec01f83ff0e22) (w 0x19201bc011006e 0xc01b803f808e 0x44388802a8087 0xdc0328043001a))) (q (q (w 0x1c3c008402b8006 0x10e38689b2806f 0x4d42968ad10019 0x19202fc02b0006) (w 0x44001805f0e1a 0xa2c04e804880bf 0x1262a6855b05da 0x212411b8071170d)) (q (w 0x4c459819f034e 0x19c0248b2680cf 0x41c08980131166 0x257c34c828f05da) (w 0x4d44cd89b7000e 0x123406089b50d52 0x264c4a1801b159a 0x3c006805b008e)))) (q (q (q (w 0xfc02f802b0022 0x2bd2007c0370006 0x13bc4a683ff0012 0x3c0158003001a) (w 0x4437089bb198e 0xb82001c023001e 0x114c0054009840e 0x15242b885690846)) (q (w 0x8240f7400b8062 0x124c2a88040801b 0x460018250801f 0x22fa00dc02313c5) (w 0xae2aa851d0026 0x158c4d785d91891 0x1c640a389e7129e 0x8c00d80030e1a))) (q (q (w 0xc0e781b68063 0xd602a8034806f 0x1472018c0210061 0xfe0018549072a) (w 0xc4278089117d 0x11e00182b88083 0xb12024c0030541 0xc07540558006)) (q (w 0x17e00180d880b7 0xa62033c00301d9 0xc14d406f8006 0x1ce00182bc80e3) (w 0xc7203ac0030bb1 0xc18f40778006 0x1ee001859c80f3 0xd2203ec0030651))))) (q (q (q (q (w 0xc1ca407f8006 0x20e00183988103 0xd02042c003047d 0xc22d408b8006) (w 0x24e001830e8123 0x11204bc0030909 0xc0f240458006 0x276001849a8137)) (q (w 0xca04fc0030959 0xc10540338006 0x22600180888147 0x6da052c003032d) (w 0xc06a40a78006 0x2c600184c88153 0x120a000c0030001 0xc01740b38006))) (q (q (w 0x2d600182ae805f 0x40a05dc0030809 0x8c4de40038006 0x30e0528048817f) (w 0x860108031017d 0x5aa003c507000d 0x66a018c05f00ce 0x15202fc2250176)) (q (w 0x19e054816b016a 0x15202dc05b0185 0x844e340a98176 0x30e3738018816b) (w 0x31e4a7800110e9 0x22064c0230b45 0x2635d806f06e2 0x722065c3531955)))) (q (q (q (w 0x1bc446885330f86 0x378406440cf8dae 0x5e00b8cc881a3 0x322068c0d10865) (w 0x5c03240d399ce 0x1b0c06880d3004e 0x2a406640178192 0x2dc43440278042)) (q (w 0x47a00bc01706f2 0x1c644f28065984a 0x146408f40a98192 0x3240548ad1137e) (w 0x2a44c9803b0153 0xec57487110077 0x11c34581288077 0x8ec05d810b12c2))) (q (q (w 0x334468806706ce 0xde403b809100f2 0x8406486d70d66 0xf1c0658c808153) (w 0x279434d80a91132 0x6fc28384a3138e 0xbc4064803b006a 0xb4c38c8021002e)) (q (w 0x15245a940b78e22 0x22cc31680ff143a 0xf1c028859501c6 0xeac070888f0f0e) (w 0x26dc56180a905e2 0x260449489b51366 0xd44df8dad000e 0x4d444280c90182)))))) (q (q (q (q (q (w 0x2dc01d84a3002e 0x5e05b8ae90042 0x32400b80931991 0xec04988408077) (w 0x15a00bc0c9002e 0x44342803b8176 0x952008c05b014a 0x1f6c31a85a908da)) (q (w 0x280c4fb800f0ffa 0x160c4fd87c10f8a 0x2040ce8c4c801f 0x253c4f380750066) (w 0x5c3868021092e 0xf400d80230632 0x247c22e82548037 0xf5c2fb87f711b6))) (q (q (w 0x6e00d80be807b 0x14cc03682451999 0x5f405d8ae703a6 0xcc26081dd0bea) (w 0x1b5c05980811892 0x4d44f38c4500ea 0x128c011894f018e 0x8435c80170036)) (q (w 0x14601189bd0796 0x30a02bc79d119d 0x23c1df406d8c6a 0x1bec00281d302de) (w 0x2ccc056817d044a 0x37b40ee85f50a92 0x2cc04080330982 0x311403a86d7013e)))) (q (q (q (w 0x16dc23d870d13ce 0x1444c683ab13c6 0x253c09a89c90d72 0x8c0638007137a) (w 0x8400d80170946 0x1e01189bd0052 0x1944a8401b8a82 0x25343868017000e)) (q (w 0x2a011c0171286 0x19c31680ad00d6 0x24403c8a71004e 0x3044a3894900ee) (w 0x1b5c4a2869b000e 0x2e22005c021002e 0x220c1e38557004a 0x339c42e805d0016))) (q (q (w 0x140c386803512a2 0x24f423d8023127e 0x1c4a689450036 0x2e01080171286) (w 0x2b4404084b90065 0x8e010800b000e 0x1abc02d80710021 0xea008c0070016)) (q (w 0x12402a802f00e2 0x96003800b0d5e 0x17c446081c31bf5 0x1c56884ed1586) (w 0x280c0f9803c804f 0x102c3ce879b08ea 0x212c025805300d2 0x22ea014c1070d56))))) (q (q (q (q (w 0x15640148089001e 0x27940088899036a 0x30944d68bcb0046 0x21cc4e889bb0b56) (w 0x182c05a899d1266 0x17c400d80010182 0x1c56884ed1586 0x272a007c8850016)) (q (w 0xa601080230086 0x5600d80151301 0x1c34045402f8046 0x5e0058001002e) (w 0x7b40fc81ff00bd 0x14c04380410712 0x12d45d180b1009a 0x1abc2d88025015a))) (q (q (w 0x2b442768ac30be2 0x41c06089d507ae 0x1c0058c251362 0x44011889d036a) (w 0x31469f40358042 0x1e743cd89f71406 0x2741d281df15d6 0x13b456185f10986)) (q (w 0x1a0c1eb800715a2 0x1cc0068ba28077 0x2b0c2f880ad0062 0xf7c0038ad109da) (w 0x25ca006c00b00f6 0x280c3fb891f0606 0x2e8c3cd80af0172 0x11ec0298069171a)))) (q (q (q (w 0xf60da810707ae 0x22404a87ef0039 0x10ec227803d109e 0xec1138577030e) (w 0x9c36e800d013a 0xd403d836907be 0xf5c08385ab036a 0x26c44ea89df113a)) (q (w 0x2b0c2f880c1126e 0x30944428ad109da 0x4401180070016 0xa4017801708f6) (w 0xe04013400d8e1a 0x7600580251b9e 0x7fc146808d17d5 0x7e405d805f008e))) (q (q (w 0x1aac0058389069a 0x1ec039802c806b 0xb60188059006a 0xe940568dcf08d1) (w 0x2e3421b8ba30f36 0xf5c2d5847f00a6 0x10dc0ea87ea8063 0x1a541eb85ab0436)) (q (w 0xb400e40358c5e 0x8dc0538035074a 0x17c435780311092 0x41c56884ed1586) (w 0xf5c2d5800110d2 0x26d40058c251346 0x26fc31786950182 0x762a48023000e))))))))) (q (q (q (q (q (w 0x67c0d880a71091 0xd6005800110d2 0x9421783171759 0x12e44148a0311b6) (w 0x2e34018879d0f36 0x13b456185f10d5e 0x1a541eb800715a2 0xc0437540318c5e)) (q (w 0xe0401386d1013a 0x2b0c2f88025062e 0x1a542d580070016 0x212411b80a7005a) (w 0x18bc01a801d0062 0x26fc447810707ae 0x24a44da88691346 0x44014802f001a))) (q (q (w 0x40608c250046 0x772006c0070016 0x20401980cf02fa 0x2c03a86d70166) (w 0x7dc008c021000e 0x36007800d1326 0x21404b80a102d5 0x2403e80450006)) (q (w 0x1c357800b00de 0x12c02980048007 0x4c03080830212 0x14b42768ac30be2) (w 0x4439801b15a2 0x128c4dd80110156 0x2d4005860b0756 0x26001800d000e)))) (q (q (q (w 0xdc03f80571095 0x13b456185f1014a 0x2ac000887315a2 0xeac25189bb0022) (w 0x1c05a800b0c16 0xdda007c003001a 0x1fc422a88cf00da 0x1ee43aa87f70f3e)) (q (w 0x2e2404c87bd0f6a 0x6ac00788990212 0x1aac2d580091176 0x275c4f280ab0756) (w 0x24cc43989d11376 0x4060860b016a 0x2b442768ac30be2 0x44442800b000e))) (q (q (w 0x26001800d0946 0x3425180110029 0x22007c0090006 0x440314013802e) (w 0x24001800d0946 0x1d2446740158042 0x9442780ad00a6 0x29401b81ab01fe)) (q (w 0x2b0c2f8803f0056 0x2c0038ad109da 0xeac00984a30022 0xc006800f002a) (w 0x28c02b884e802f 0x2b0c2f880a5006e 0x2c0038ad109da 0x4c00484a30022))))) (q (q (q (w 0x3400780150756 0xa5400c401b8006 0x49404d82dd0c66 0x10422a83ef06ee) (w 0x1d543fb879f0fe2 0x1ed43dc8053009e 0x26401c80050f7a 0x227405e81b51712)) (q (w 0x16ac35580170036 0x17c406089d513be 0x1c56884ed1586 0x128c00888850016) (w 0x1a6c009800908f6 0x3400780150756 0x4438689370006 0x24001800d0946))) (q (q (w 0x223c2af801e800b 0x2f6c42480370f0e 0xeac10d87f30f42 0x26cc4da8869137e) (w 0x44004800f000a 0x13b4001800d0946 0x3045618ad10be2 0x840058001000e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h20 h64 h81 h92 h112 h120 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722623 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3792,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z954,Z1822,Z2659⟩,⟨⟨Z305,Z3945,Z305,Z305⟩,Z1216,Z2031,(R u121 Z2939 121)⟩,⟨⟨Z519,Z4035,Z519,Z519⟩,(R u21 Z1456 21),Z2233,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨Z720,(R Z4105 u112 112),Z720,Z720⟩,Z1635,Z2387,Z3578⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1022,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z434 65),(R Z3963 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1277 121),(R u121 Z2109 121),Z2999⟩,⟨⟨Z548,Z4052,Z548,Z548⟩,Z1517,Z2259,Z3321⟩,⟨⟨Z778,Z4122,Z778,Z778⟩,(R u101 (R u65 Z1703 65) 101),(R u64 Z2443 64),Z3658⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3905,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1931,(R Z2802 u120 120)⟩,⟨⟨Z474,(R Z3981 u20 20),Z474,Z474⟩,(R (R Z1337 u92 92) u122 122),(R Z2167 u122 122),(R u121 Z3041 121)⟩,⟨⟨Z590,Z4069,Z590,Z590⟩,Z1543,(R u101 Z2311 101),Z3412⟩,⟨⟨Z797,Z4141,Z797,Z797⟩,Z1753,Z2568,Z3718⟩⟩,⟨⟨⟨Z179,Z3927,Z179,Z179⟩,Z1129,(R u101 Z1987 101),(R u57 Z2915 57)⟩,⟨⟨Z499,(R Z4018 u20 20),Z499,Z499⟩,(R Z1389 u92 92),Z2217,Z3158⟩,⟨⟨Z631,(R Z4086 u112 112),Z631,Z631⟩,Z1584,Z2349,Z3505⟩,⟨⟨Z901,Z4159,Z901,Z901⟩,Z1785,Z2627,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,Z1842,Z2677⟩,⟨⟨Z334,Z3949,Z334,Z334⟩,Z1225,(R (R Z2061 u112 112) u120 120),(R u121 Z2943 121)⟩,⟨⟨Z525,Z4039,Z525,Z525⟩,(R u85 Z1478 85),Z2237,(R u64 Z3276 64)⟩,⟨⟨Z725,Z4109,Z725,Z725⟩,(R (R Z1654 u92 92) u128 128),Z2400,Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1036 u92 92),(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z446 65),Z3967,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1296,Z2139,(R u57 Z3013 57)⟩,⟨⟨Z556,(R Z4056 u112 112),Z556,Z556⟩,Z1527,Z2269,Z3328⟩,⟨⟨Z783,Z4127,Z783,Z783⟩,Z1724,Z2457,Z3665⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3909 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1085 21),(R u101 Z1936 101),(R Z2830 u63 63)⟩,⟨⟨Z478,Z3990,Z478,Z478⟩,Z1349,Z2175,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z598,Z4073,Z598,Z598⟩,Z1547,Z2329,Z3436⟩,⟨⟨Z809,Z4145,Z809,Z809⟩,Z1760,Z2586,Z3724⟩⟩,⟨⟨⟨Z183,(R Z3931 u112 112),Z183,Z183⟩,Z1154,(R u101 Z1999 101),(R u57 Z2921 57)⟩,⟨⟨Z503,(R Z4022 u20 20),Z503,Z503⟩,Z1393,Z2221,Z3178⟩,⟨⟨Z656,Z4090,Z656,Z656⟩,(R u127 Z1588 127),Z2365,Z3524⟩,⟨Z921,Z1797,Z2643,Z3773⟩⟩⟩,⟨⟨⟨⟨Z35,Z3839,Z35,Z35⟩,Z972,Z1848,Z2687⟩,⟨⟨Z353,Z3953,Z353,Z353⟩,(R u57 Z1242 57),(R u57 Z2074 57),(R u57 Z2949 57)⟩,⟨⟨Z531,Z4043,Z531,Z531⟩,(R u85 Z1488 85),Z2241,(R u64 Z3280 64)⟩,⟨⟨Z747,Z4114,Z747,Z747⟩,(R (R Z1658 u92 92) u128 128),(R u127 Z2424 127),Z3632⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,(R Z1040 u92 92),(R u101 Z1895 101),Z2765⟩,⟨⟨Z462,Z3971,Z462,Z462⟩,Z1310,Z2143,(R u121 Z3027 121)⟩,⟨⟨Z560,Z4060,Z560,Z560⟩,Z1533,(R Z2275 u112 112),Z3341⟩,⟨⟨Z788,Z4131,Z788,Z788⟩,Z1729,(R Z2537 u81 81),Z3672⟩⟩,⟨⟨⟨Z156,Z3918,Z156,Z156⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R Z2855 u120 120)⟩,⟨⟨Z488,(R Z3999 u112 112),Z488,Z488⟩,Z1365,Z2194,Z3105⟩,⟨⟨(R Z612 u92 92),Z4077,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1558,Z2339,Z3452⟩,⟨⟨Z820,(R Z4150 u120 120),Z820,Z820⟩,Z1765,Z2594,Z3746⟩⟩,⟨⟨⟨Z190,Z3935,Z190,Z190⟩,(R u85 Z1166 85),Z2022,(R u57 Z2926 57)⟩,⟨⟨Z507,(R Z4026 u20 20),Z507,Z507⟩,Z1400,Z2225,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z671,(R Z4095 u120 120),Z671,Z671⟩,(R u127 Z1597 127),Z2375,Z3563⟩,⟨Z925,Z1808,Z2647,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z985 u81 81),Z1867,(R Z2694 u120 120)⟩,⟨⟨Z404,(R Z3957 u120 120),Z404,Z404⟩,(R u121 Z1265 121),(R u121 Z2096 121),(R u57 Z2953 57)⟩,⟨⟨Z544,Z4047,Z544,Z544⟩,Z1506,Z2252,(R u64 Z3284 64)⟩,⟨⟨Z763,Z4118,Z763,Z763⟩,(R u37 (R u1 Z1677 1) 37),(R Z2430 u112 112),Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3900 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),Z2777⟩,⟨⟨Z470,Z3975,Z470,Z470⟩,Z1314,Z2156,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z582,Z4065,Z582,Z582⟩,Z1539,(R u37 Z2290 37),Z3372⟩,⟨⟨Z793,(R Z4136 u112 112),Z793,Z793⟩,Z1749,Z2562,Z3712⟩⟩,⟨⟨⟨Z173,Z3923,Z173,Z173⟩,(R u85 Z1109 85),(R u37 Z1961 37),(R u64 Z2868 64)⟩,⟨⟨Z495,(R Z4009 u120 120),Z495,Z495⟩,Z1379,Z2203,(R u121 Z3137 121)⟩,⟨⟨(R Z617 u92 92),Z4082,(R Z617 u92 92),(R Z617 u92 92)⟩,(R Z1577 u63 63),Z2345,Z3465⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4155 u120 120),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1774,Z2618,Z3757⟩⟩,⟨⟨⟨Z286,Z3940,Z286,Z286⟩,(R u85 Z1171 85),Z2026,(R u121 Z2935 121)⟩,⟨⟨Z515,(R (R Z4030 u20 20) u120 120),Z515,Z515⟩,Z1410,Z2229,(R u127 Z3257 127)⟩,⟨⟨Z697,Z4099,Z697,Z697⟩,Z1606,(R Z2381 u112 112),Z3570⟩,⟨(R Z930 u81 81),Z1813,Z2652,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,Z1828,Z2661⟩,⟨⟨Z308,Z3946,Z308,Z308⟩,Z1219,Z2044,(R u121 Z2940 121)⟩,⟨⟨Z520,Z4036,Z520,Z520⟩,(R u21 Z1461 21),Z2234,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨Z722,Z4106,Z722,Z722⟩,Z1640,Z2389,Z3579⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1027,(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z440 65),Z3964,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1280 121),Z2117,(R u57 Z3001 57)⟩,⟨⟨Z550,Z4053,Z550,Z550⟩,Z1518,Z2263,Z3322⟩,⟨⟨Z779,(R Z4124 u112 112),Z779,Z779⟩,(R u101 (R u65 Z1704 65) 101),(R u64 Z2445 64),Z3660⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3906,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R u101 Z1932 101),Z2806⟩,⟨⟨Z475,Z3983,Z475,Z475⟩,(R (R Z1338 u92 92) u122 122),(R Z2168 u122 122),Z3052⟩,⟨⟨Z591,(R Z4070 u112 112),Z591,Z591⟩,Z1544,(R u101 Z2316 101),Z3432⟩,⟨⟨Z804,Z4142,Z804,Z804⟩,Z1754,Z2579,Z3719⟩⟩,⟨⟨⟨Z180,Z3928,Z180,Z180⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R u57 Z2917 57)⟩,⟨⟨Z500,(R Z4019 u20 20),Z500,Z500⟩,(R Z1390 u92 92),Z2218,Z3166⟩,⟨⟨(R Z642 u5 5),Z4087,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1585,Z2353,Z3517⟩,⟨⟨Z903,(R Z4162 u120 120),Z903,Z903⟩,Z1788,Z2630,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,Z969,Z1843,Z2681⟩,⟨⟨Z335,Z3950,Z335,Z335⟩,(R Z1231 u120 120),Z2064,(R u121 Z2944 121)⟩,⟨⟨Z528,Z4040,Z528,Z528⟩,(R u85 Z1482 85),Z2238,(R u64 Z3277 64)⟩,⟨⟨Z727,(R Z4110 u120 120),Z727,Z727⟩,(R (R Z1655 u92 92) u128 128),(R Z2406 u63 63),Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1037 u92 92),(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z455,Z3968,Z455,Z455⟩,Z1299,Z2140,(R u57 Z3014 57)⟩,⟨⟨Z557,Z4057,Z557,Z557⟩,Z1529,(R Z2270 u112 112),Z3331⟩,⟨⟨Z784,Z4128,Z784,Z784⟩,Z1726,(R u57 Z2490 57),Z3666⟩⟩,⟨⟨⟨Z139,(R Z3914 u120 120),Z139,Z139⟩,(R u21 Z1086 21),(R u101 Z1937 101),(R u127 Z2849 127)⟩,⟨⟨Z479,Z3993,Z479,Z479⟩,Z1362,Z2191,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z602,Z4074,Z602,Z602⟩,Z1551,Z2330,Z3437⟩,⟨⟨Z811,Z4146,Z811,Z811⟩,Z1761,(R Z2588 u122 122),Z3735⟩⟩,⟨⟨⟨Z185,Z3932,Z185,Z185⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u57 Z2922 57)⟩,⟨⟨Z504,(R Z4023 u20 20),Z504,Z504⟩,Z1395,Z2222,Z3183⟩,⟨⟨(R Z666 u69 69),Z4091,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u127 Z1589 127),Z2372,Z3525⟩,⟨Z922,Z1799,Z2644,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,Z980,Z1861,Z2688⟩,⟨⟨Z365,Z3954,Z365,Z365⟩,(R u57 Z1245 57),(R u57 Z2076 57),(R u57 Z2950 57)⟩,⟨⟨Z532,Z4044,Z532,Z532⟩,(R u85 Z1493 85),Z2242,(R u64 Z3281 64)⟩,⟨⟨Z749,(R Z4115 u112 112),Z749,Z749⟩,Z1659,(R u127 Z2425 127),Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3895,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1041 u92 92),(R u101 Z1896 101),Z2766⟩,⟨⟨Z463,(R Z3972 u112 112),Z463,Z463⟩,Z1311,Z2144,(R u121 Z3028 121)⟩,⟨⟨Z564,(R Z4061 u120 120),Z564,Z564⟩,Z1536,(R u37 Z2278 37),Z3351⟩,⟨⟨Z789,(R Z4133 u112 112),Z789,Z789⟩,Z1730,Z2541,Z3677⟩⟩,⟨⟨⟨Z159,Z3919,Z159,Z159⟩,(R u85 Z1106 85),Z1958,(R u64 Z2861 64)⟩,⟨⟨Z489,Z4001,Z489,Z489⟩,Z1366,Z2195,(R u57 Z3111 57)⟩,⟨⟨(R Z614 u92 92),Z4079,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1559,Z2340,Z3456⟩,⟨⟨(R Z825 u112 112),Z4151,(R Z825 u112 112),(R Z825 u112 112)⟩,Z1770,Z2604,Z3749⟩⟩,⟨⟨⟨Z261,(R Z3936 u120 120),Z261,Z261⟩,(R u85 Z1168 85),Z2023,(R u57 Z2927 57)⟩,⟨⟨Z510,(R Z4027 u20 20),Z510,Z510⟩,Z1401,Z2226,(R Z3209 u122 122)⟩,⟨⟨Z678,(R Z4096 u120 120),Z678,Z678⟩,(R u127 Z1598 127),(R Z2377 u112 112),Z3564⟩,⟨Z926,Z1809,Z2648,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z988 u81 81),Z1868,(R Z2696 u120 120)⟩,⟨⟨Z406,Z3958,Z406,Z406⟩,(R u121 Z1268 121),(R u121 Z2100 121),(R u57 Z2954 57)⟩,⟨⟨Z545,Z4048,Z545,Z545⟩,Z1507,Z2253,Z3317⟩,⟨⟨Z774,Z4119,Z774,Z774⟩,(R u37 (R u1 Z1678 1) 37),(R u64 Z2438 64),Z3652⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3901,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),Z1905,Z2796⟩,⟨⟨Z471,(R Z3977 u120 120),Z471,Z471⟩,Z1319,Z2158,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z587,Z4066,Z587,Z587⟩,Z1540,Z2299,Z3401⟩,⟨⟨Z794,(R (R Z4137 u112 112) u120 120),Z794,Z794⟩,Z1750,Z2563,Z3713⟩⟩,⟨⟨⟨Z175,Z3924,Z175,Z175⟩,(R u85 Z1111 85),(R u37 Z1969 37),(R u64 Z2874 64)⟩,⟨⟨Z496,Z4011,Z496,Z496⟩,Z1381,Z2207,(R u121 Z3138 121)⟩,⟨⟨Z619,Z4083,Z619,Z619⟩,Z1580,Z2346,Z3467⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4156,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1775,Z2619,Z3758⟩⟩,⟨⟨⟨Z287,Z3941,Z287,Z287⟩,Z1180,Z2028,(R u121 Z2936 121)⟩,⟨⟨Z516,(R Z4031 u20 20),Z516,Z516⟩,Z1413,Z2230,(R (R u127 Z3258 127) u128 128)⟩,⟨⟨Z698,Z4100,Z698,Z698⟩,Z1609,Z2382,Z3572⟩,⟨(R Z932 u81 81),Z1814,Z2653,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z957 u20 20),Z1834,Z2664⟩,⟨⟨Z309,Z3947,Z309,Z309⟩,Z1220,Z2050,(R u121 Z2941 121)⟩,⟨⟨Z521,Z4037,Z521,Z521⟩,(R u21 Z1462 21),Z2235,(R u127 Z3263 127)⟩,⟨⟨Z723,Z4107,Z723,Z723⟩,Z1646,Z2391,Z3582⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1028,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z441 65),Z3965,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1282 u81 81),Z2119,(R u57 Z3002 57)⟩,⟨⟨Z554,Z4054,Z554,Z554⟩,Z1519,Z2264,Z3325⟩,⟨⟨Z781,Z4125,Z781,Z781⟩,Z1712,(R u64 Z2447 64),Z3661⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3907,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1081 21),(R u101 Z1933 101),Z2812⟩,⟨⟨Z476,Z3985,Z476,Z476⟩,(R (R Z1340 u92 92) u122 122),(R Z2169 u122 122),Z3076⟩,⟨⟨Z592,Z4071,Z592,Z592⟩,Z1545,(R u101 Z2322 101),Z3433⟩,⟨⟨Z805,Z4143,Z805,Z805⟩,Z1755,Z2580,Z3721⟩⟩,⟨⟨⟨Z181,Z3929,Z181,Z181⟩,(R u21 Z1142 21),(R u101 Z1996 101),(R u57 Z2918 57)⟩,⟨⟨Z501,(R Z4020 u20 20),Z501,Z501⟩,(R Z1391 u92 92),Z2219,Z3168⟩,⟨⟨Z647,Z4088,Z647,Z647⟩,(R u127 Z1586 127),Z2361,Z3521⟩,⟨⟨(R Z904 u20 20),(R Z4163 u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,Z1791,Z2641,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,Z1844,Z2682⟩,⟨⟨(R Z350 u69 69),Z3951,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1235,(R u57 Z2067 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z529,(R Z4041 u112 112),Z529,Z529⟩,(R u85 Z1484 85),Z2239,(R u64 Z3278 64)⟩,⟨⟨Z728,Z4111,Z728,Z728⟩,(R Z1656 u128 128),(R Z2408 u63 63),Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1038,(R u101 Z1892 101),Z2753⟩,⟨⟨Z459,Z3969,Z459,Z459⟩,Z1302,Z2141,(R u57 Z3015 57)⟩,⟨⟨Z558,Z4058,Z558,Z558⟩,Z1530,(R Z2271 u112 112),Z3337⟩,⟨⟨Z786,(R Z4129 u120 120),Z786,Z786⟩,Z1727,Z2511,Z3668⟩⟩,⟨⟨⟨Z141,Z3915,Z141,Z141⟩,Z1102,(R u101 Z1939 101),(R u127 Z2850 127)⟩,⟨⟨Z480,Z3995,Z480,Z480⟩,Z1363,Z2192,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z604,(R Z4075 u120 120),Z604,Z604⟩,Z1553,Z2335,Z3439⟩,⟨⟨Z815,Z4148,Z815,Z815⟩,Z1762,(R Z2589 u122 122),Z3742⟩⟩,⟨⟨⟨Z186,Z3933,Z186,Z186⟩,(R u85 Z1157 85),Z2016,(R u57 Z2923 57)⟩,⟨⟨Z505,(R Z4024 u20 20),Z505,Z505⟩,Z1397,Z2223,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z668 u69 69),Z4092,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u127 Z1592 127),Z2373,Z3534⟩,⟨Z923,Z1800,Z2645,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,Z981,Z1865,Z2689⟩,⟨⟨Z402,Z3955,Z402,Z402⟩,(R u57 Z1248 57),(R u57 Z2080 57),(R u57 Z2951 57)⟩,⟨⟨Z541,Z4045,Z541,Z541⟩,Z1496,Z2243,(R u64 Z3282 64)⟩,⟨⟨Z751,Z4116,Z751,Z751⟩,(R u37 (R u1 Z1666 1) 37),(R u127 Z2427 127),Z3637⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3896,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1052 21),(R u101 Z1898 101),Z2770⟩,⟨⟨Z465,Z3973,Z465,Z465⟩,Z1312,Z2147,(R u121 Z3029 121)⟩,⟨⟨Z565,Z4062,Z565,Z565⟩,Z1537,(R u37 Z2284 37),Z3353⟩,⟨⟨Z790,(R Z4134 u112 112),Z790,Z790⟩,Z1732,Z2551,Z3707⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3920,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u85 Z1107 85),(R u37 Z1959 37),Z2862⟩,⟨⟨Z491,Z4003,Z491,Z491⟩,Z1367,Z2197,(R Z3129 u63 63)⟩,⟨⟨(R Z615 u92 92),Z4080,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1565,Z2341,Z3458⟩,⟨⟨(R Z826 u112 112),Z4152,(R Z826 u112 112),(R Z826 u112 112)⟩,Z1771,Z2615,Z3752⟩⟩,⟨⟨⟨Z262,Z3937,Z262,Z262⟩,(R u85 Z1169 85),Z2024,(R u57 Z2928 57)⟩,⟨⟨Z512,(R Z4028 u20 20),Z512,Z512⟩,Z1404,Z2227,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z681,Z4097,Z681,Z681⟩,(R u127 Z1599 127),(R Z2378 u112 112),Z3568⟩,⟨Z927,Z1810,Z2649,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1018,Z1869,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u1 Z408 1),Z3959,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1271 121),(R u121 Z2102 121),(R u57 Z2955 57)⟩,⟨⟨Z546,Z4050,Z546,Z546⟩,Z1511,Z2257,Z3318⟩,⟨⟨Z775,(R Z4120 u120 120),Z775,Z775⟩,(R u101 (R u65 Z1692 65) 101),Z2439,Z3653⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3902,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1066 85),(R u37 Z1910 37),Z2797⟩,⟨⟨Z472,Z3978,Z472,Z472⟩,Z1331,(R Z2164 u122 122),(R u121 Z3039 121)⟩,⟨⟨Z588,Z4067,Z588,Z588⟩,Z1541,(R u101 Z2304 101),Z3408⟩,⟨⟨Z795,(R Z4138 u112 112),Z795,Z795⟩,Z1751,Z2565,Z3715⟩⟩,⟨⟨⟨Z176,Z3925,Z176,Z176⟩,(R u85 Z1112 85),(R u37 Z1972 37),Z2882⟩,⟨⟨Z497,Z4013,Z497,Z497⟩,Z1384,Z2209,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z621,Z4084,Z621,Z621⟩,Z1582,Z2347,Z3488⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4157,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1782,Z2620,Z3759⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z3943 u20 20),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1191,Z2029,(R u121 Z2937 121)⟩,⟨⟨Z517,(R Z4032 u20 20),Z517,Z517⟩,(R Z1415 u20 20),Z2231,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z710,Z4103,Z710,Z710⟩,Z1627,Z2383,Z3574⟩,⟨(R Z934 u81 81),Z1817,Z2655,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,Z967,Z1839,Z2675⟩,⟨⟨Z333,Z3948,Z333,Z333⟩,Z1222,(R (R Z2058 u112 112) u120 120),(R u121 Z2942 121)⟩,⟨⟨Z522,Z4038,Z522,Z522⟩,(R u85 Z1475 85),Z2236,(R u64 Z3275 64)⟩,⟨⟨Z724,Z4108,Z724,Z724⟩,(R Z1653 u92 92),Z2395,Z3602⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3872,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1031,(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3966,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,Z2138,(R u57 Z3003 57)⟩,⟨⟨Z555,Z4055,Z555,Z555⟩,Z1524,Z2265,Z3327⟩,⟨⟨Z782,Z4126,Z782,Z782⟩,Z1723,(R u64 Z2454 64),Z3663⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3908,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1083 21),(R u101 Z1934 101),Z2813⟩,⟨⟨Z477,Z3987,Z477,Z477⟩,Z1341,Z2170,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z595,Z4072,Z595,Z595⟩,Z1546,Z2325,Z3434⟩,⟨⟨Z806,(R Z4144 u120 120),Z806,Z806⟩,Z1758,Z2583,Z3722⟩⟩,⟨⟨⟨Z182,Z3930,Z182,Z182⟩,(R u21 Z1144 21),(R u101 Z1998 101),(R u57 Z2919 57)⟩,⟨⟨Z502,(R Z4021 u20 20),Z502,Z502⟩,(R Z1392 u92 92),Z2220,(R u64 Z3173 64)⟩,⟨⟨Z651,Z4089,Z651,Z651⟩,Z1587,Z2362,Z3522⟩,⟨⟨Z920,Z4165,Z920,Z920⟩,Z1796,Z2642,Z3765⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3835,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z971,Z1846,Z2683⟩,⟨⟨(R Z352 u69 69),(R Z3952 u112 112),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1239 57),(R u57 Z2070 57),(R u57 Z2948 57)⟩,⟨⟨Z530,Z4042,Z530,Z530⟩,(R u85 Z1487 85),Z2240,(R u64 Z3279 64)⟩,⟨⟨Z734,Z4112,Z734,Z734⟩,(R (R Z1657 u92 92) u128 128),(R u127 Z2420 127),Z3620⟩⟩,⟨⟨⟨Z87,Z3877,Z87,Z87⟩,(R Z1039 u92 92),(R u101 Z1894 101),Z2764⟩,⟨⟨Z460,Z3970,Z460,Z460⟩,Z1309,Z2142,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z559,Z4059,Z559,Z559⟩,Z1532,(R Z2274 u112 112),Z3339⟩,⟨⟨Z787,Z4130,Z787,Z787⟩,Z1728,(R u121 Z2516 121),Z3670⟩⟩,⟨⟨⟨Z150,Z3916,Z150,Z150⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u127 Z2852 127)⟩,⟨⟨Z486,Z3997,Z486,Z486⟩,Z1364,Z2193,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z609,Z4076,Z609,Z609⟩,Z1554,Z2336,Z3449⟩,⟨⟨Z817,Z4149,Z817,Z817⟩,Z1763,(R Z2591 u122 122),Z3745⟩⟩,⟨⟨⟨Z187,Z3934,Z187,Z187⟩,(R u85 Z1159 85),Z2019,(R u57 Z2924 57)⟩,⟨⟨Z506,(R (R Z4025 u20 20) u112 112),Z506,Z506⟩,Z1398,Z2224,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z670 u69 69),Z4093,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u127 Z1595 127),Z2374,Z3539⟩,⟨Z924,Z1801,Z2646,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z983 u81 81),Z1866,Z2693⟩,⟨⟨Z403,Z3956,Z403,Z403⟩,(R u57 Z1251 57),(R u121 Z2093 121),(R u57 Z2952 57)⟩,⟨⟨Z542,(R Z4046 u120 120),Z542,Z542⟩,Z1500,Z2251,(R u64 Z3283 64)⟩,⟨⟨Z757,Z4117,Z757,Z757⟩,(R u37 (R u1 Z1672 1) 37),(R u127 Z2428 127),Z3644⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3897,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),Z2771⟩,⟨⟨Z469,Z3974,Z469,Z469⟩,Z1313,Z2154,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z573,Z4063,Z573,Z573⟩,Z1538,(R u37 Z2287 37),Z3359⟩,⟨⟨Z792,(R Z4135 u112 112),Z792,Z792⟩,Z1735,Z2557,Z3708⟩⟩,⟨⟨⟨Z172,(R Z3922 u20 20),Z172,Z172⟩,(R u85 Z1108 85),(R u37 Z1960 37),(R u64 Z2867 64)⟩,⟨⟨Z492,Z4006,Z492,Z492⟩,Z1378,Z2201,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R Z616 u92 92),Z4081,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1570,Z2342,Z3463⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4154 u120 120),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1773,Z2616,Z3756⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3938,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1170 85),Z2025,(R u57 Z2929 57)⟩,⟨⟨Z513,(R Z4029 u20 20),Z513,Z513⟩,Z1406,Z2228,(R u127 Z3255 127)⟩,⟨⟨Z694,Z4098,Z694,Z694⟩,Z1600,(R Z2379 u112 112),Z3569⟩,⟨Z929,Z1811,Z2650,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1019,Z1870,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z429,Z3961,Z429,Z429⟩,(R u121 Z1274 121),(R u121 Z2106 121),(R u57 Z2956 57)⟩,⟨⟨Z547,Z4051,Z547,Z547⟩,Z1512,Z2258,Z3319⟩,⟨⟨Z777,Z4121,Z777,Z777⟩,(R u101 (R u65 Z1698 65) 101),(R u64 Z2441 64),Z3656⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3903,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1068 85),(R u37 Z1915 37),Z2799⟩,⟨⟨Z473,Z3979,Z473,Z473⟩,(R (R Z1336 u92 92) u122 122),(R Z2166 u122 122),(R u121 Z3040 121)⟩,⟨⟨Z589,Z4068,Z589,Z589⟩,Z1542,(R u101 Z2310 101),Z3410⟩,⟨⟨Z796,(R Z4139 u112 112),Z796,Z796⟩,Z1752,Z2567,Z3716⟩⟩,⟨⟨⟨Z177,Z3926,Z177,Z177⟩,Z1128,(R u101 Z1986 101),(R u57 Z2914 57)⟩,⟨⟨Z498,(R Z4017 u20 20),Z498,Z498⟩,(R Z1388 u92 92),Z2214,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z622,(R Z4085 u112 112),Z622,Z622⟩,(R u127 Z1583 127),Z2348,Z3501⟩,⟨⟨Z883,Z4158,Z883,Z883⟩,Z1784,Z2626,Z3760⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3944,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1213,Z2030,(R u121 Z2938 121)⟩,⟨⟨Z518,Z4034,Z518,Z518⟩,(R u21 Z1449 21),Z2232,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨Z719,Z4104,Z719,Z719⟩,Z1634,Z2386,Z3577⟩,⟨Z936,Z1818,Z2658,Z3791⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
