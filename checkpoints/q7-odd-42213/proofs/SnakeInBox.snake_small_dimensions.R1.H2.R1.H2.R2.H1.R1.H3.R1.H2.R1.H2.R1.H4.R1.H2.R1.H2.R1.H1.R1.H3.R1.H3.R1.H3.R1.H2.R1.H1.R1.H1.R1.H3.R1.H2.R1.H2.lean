import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2720930 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3408215) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677910169) (lf 16643981419) (lf 106113677910169) (lf 106113677910169)) (lf 127008023109831) (lf 1062975421309026468)) (node (node (lf 15944059559941) (lf 3178881) (lf 15944059559941) (lf 15944059559941)) (lf 1417357) (lf 14966972615) (lf 1007715)) (node (node (lf 117108257235091) (lf 138549069316126) (lf 117108257235091) (lf 117108257235091)) (lf 34638307680295) (lf 9076798002144061571270) (lf 139105000063196)) (node (node (lf 119307817394313) (lf 125357211287616) (lf 119307817394313) (lf 119307817394313)) (lf 96114251527134608856825886) (lf 53332555702301) (lf 3440925))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (lf 10773132750418740527108) (lf 12101460473106039095304) (lf 16711983273)) (node (node (lf 9961593105863934074886) (lf 11275534360) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819226767) (lf 14027432137) (lf 8389599349)) (node (node (lf 30238247673875) (lf 1376323) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558581) (lf 66526426882073) (lf 1148553160883421374)) (node (node (lf 837756402579759250) (lf 1925187) (lf 837756402579759250) (lf 837756402579759250)) (lf 7084410014100092207262) (lf 53332690034775) (lf 3277107))) (node (node (node (lf 2617434119) (lf 3342701) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 1794243) (lf 68726792429645)) (node (node (lf 7674638247921714299016) (lf 139648178307096) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751733905) (lf 1744981) (lf 8523800663)) (node (node (lf 87421443301523) (lf 13087703092) (lf 87421443301523) (lf 87421443301523)) (lf 1564859) (lf 136903762043033) (lf 3252619)) (node (node (lf 52231030431759) (lf 14227865684) (lf 52231030431759) (lf 52231030431759)) (lf 1728707) (lf 122610245099679) (lf 3350935))) (node (node (node (lf 40133852209159) (lf 3473785) (lf 40133852209159) (lf 40133852209159)) (lf 10994736881380318609442) (lf 14832738501) (lf 16040714415)) (node (node (lf 29139004465171) (lf 136349911810076) (lf 29139004465171) (lf 29139004465171)) (lf 837769598330101906) (lf 990910679573102740) (lf 13872496543863466033208)) (node (node (lf 6715326495144419672198) (lf 116560447045686) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16980123805) (lf 14967087323) (lf 3326221)) (node (node (lf 18144022437905) (lf 15301640288) (lf 18144022437905) (lf 18144022437905)) (lf 125908377247941) (lf 6510321753) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 17046683755) (lf 106113677893777) (lf 106113677893777)) (lf 7896134315035445444742) (lf 13208400242012121219110)) (node (node (lf 9887797121270329483268) (lf 11275468816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 14966972559) (lf 679987)) (node (node (lf 99516339658901) (lf 12214255651) (lf 99516339658901) (lf 99516339658901)) (lf 93696104730989123407855638) (lf 9076798002144061472918) (lf 8523735135)) (node (node (lf 972865490711134344) (lf 136352327729216) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115691372719) (lf 68725718556701) (lf 3522847))) (node (node (node (lf 11074084997) (lf 3424613) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 7969930299079227113608) (lf 1646761)) (node (node (lf 113811198697607) (lf 10201096216) (lf 113811198697607) (lf 113811198697607)) (lf 35737416622097) (lf 5839167571) (lf 8389566565)) (node (node (lf 47830836387863) (lf 14362673238) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023607) (lf 66526426865737) (lf 8523817057)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 12953575601) (lf 53332690001951) (lf 3473717))) (node (node (node (lf 10134560903) (lf 3309935) (lf 10134560903) (lf 10134560903)) (lf 100617059360903) (lf 5436448837) (lf 15906676941)) (node (node (lf 1543675923) (lf 100066027552796) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 102762089264516544363790356) (lf 7986667575)) (node (node (lf 100615985504407) (lf 12080382004) (lf 100615985504407) (lf 100615985504407)) (lf 12819325083) (lf 136903761928345) (lf 3350935)) (node (node (lf 88521357582479) (lf 15772319828) (lf 88521357582479) (lf 88521357582479)) (lf 55530505183301) (lf 140202699579551) (lf 3547567))) (node (node (node (lf 9740205138888510980100) (lf 3195259) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1925295) (lf 14832738445) (lf 1958125)) (node (node (lf 29139004497941) (lf 98966650126366) (lf 29139004497941) (lf 29139004497941)) (lf 11363446580124630417428) (lf 103367511432038939215151174) (lf 8389615707)) (node (node (lf 31337759301641) (lf 126456051843126) (lf 31337759301641) (lf 31337759301641)) (lf 16979959965) (lf 9224371956933029675162) (lf 3522835)) (node (node (lf 53330676293663) (lf 16643981408) (lf 53330676293663) (lf 53330676293663)) (lf 1630279) (lf 6913040483) (lf 3293515)))) (node (node (node (node (lf 1089541) (lf 3342685) (lf 1089541) (lf 1089541)) (node (lf 864779649745649808) (lf 139654889193596) (lf 864779649745649808) (lf 864779649745649808)) (lf 44535120453701) (lf 9076870067985174806694)) (node (node (lf 112711552835717) (lf 9664462864) (lf 112711552835717) (lf 112711552835717)) (lf 7449468943) (lf 53331750412305) (lf 2023635)) (node (node (lf 117110136316053) (lf 15435874339) (lf 117110136316053) (lf 117110136316053)) (lf 100617327796375) (lf 48934106603593) (lf 115457101795695841518534718)) (node (node (lf 32437673631771) (lf 14227767363) (lf 32437673631771) (lf 32437673631771)) (lf 140200686117039) (lf 121510733455517) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3359079) (lf 11074183301) (lf 11074183301)) (lf 1026915284316102788) (lf 12175328519692063703106) (lf 909419)) (node (node (lf 927837191354310790) (lf 117657945423896) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702697) (lf 5839151123) (lf 7852564533)) (node (node (lf 30238650327059) (lf 1376363) (lf 30238650327059) (lf 30238650327059)) (lf 66524279119897) (lf 53332287234073) (lf 8389599297)) (node (node (lf 10805813397) (lf 117661166649416) (lf 10805813397) (lf 10805813397)) (lf 106115624206496) (lf 69825364451415) (lf 3408183))) (node (node (node (lf 11208351879) (lf 3391859) (lf 11208351879) (lf 11208351879)) (lf 1035927981128999046) (lf 7315497029) (lf 9298226494919463764140)) (node (node (lf 10403094675) (lf 109961632350236) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 102762974726248130400518164) (lf 16712130743)) (node (node (lf 118209782161559) (lf 15772057652) (lf 118209782161559) (lf 118209782161559)) (lf 12550840477) (lf 1117012018828214424) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 14362083414) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 55531042086981) (lf 1144036915530088606) (lf 3227975))) (node (node (node (lf 84122371432581) (lf 3375485) (lf 84122371432581) (lf 84122371432581)) (lf 3288702989) (lf 7449747535) (lf 130857723101360)) (node (node (lf 46732801155093) (lf 109961766567966) (lf 46732801155093) (lf 46732801155093)) (lf 11363716796102272647188) (lf 103367511432038939215052822) (lf 17114816731)) (node (node (lf 84628054252196339615170568) (lf 138550679928886) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1564735) (lf 53332555816989) (lf 3408153)) (node (node (lf 53328528777233) (lf 136354743648356) (lf 53328528777233) (lf 53328528777233)) (lf 47833655336967) (lf 13134604257418382426180) (lf 3342675)))) (node (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 44535120437257) (lf 15503794345)) (node (node (lf 1171471) (lf 138548129792016) (lf 1171471) (lf 1171471)) (lf 16040468655) (lf 53331750363153) (lf 2056371)) (node (node (lf 6641530511650192507012) (lf 17046683683) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1107989974220161174) (lf 66526963769431) (lf 1148555360443678942)) (node (node (lf 87421711769747) (lf 786499) (lf 87421711769747) (lf 87421711769747)) (lf 140200551866527) (lf 139103053717661) (lf 3326251))) (node (node (node (lf 1105927) (lf 3539303) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 1925325) (lf 1958123)) (node (node (lf 44531361882121) (lf 10201423896) (lf 44531361882121) (lf 44531361882121)) (lf 106114751766697) (lf 14295916691) (lf 8121147495)) (node (node (lf 47830836371463) (lf 17047027838) (lf 47830836371463) (lf 47830836371463)) (lf 4228341787) (lf 136903762043093) (lf 3162371)) (node (node (lf 52231030448159) (lf 136352864600136) (lf 52231030448159) (lf 52231030448159)) (lf 680003) (lf 69825364418591) (lf 3277113))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (lf 11342749833) (lf 100344827939109294114897932) (lf 13503584176538449985582)) (node (node (lf 1220629) (lf 125354795368476) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 990910679573217476) (lf 16577781975)) (node (node (lf 100615985488007) (lf 105565330604086) (lf 100615985488007) (lf 100615985488007)) (lf 12953493661) (lf 8255168603) (lf 3178761)) (node (node (lf 18144022470681) (lf 15772336214) (lf 18144022470681) (lf 18144022470681)) (lf 117111747322053) (lf 53332690051105) (lf 3424585))) (node (node (node (lf 92919001391241) (lf 3506557) (lf 92919001391241) (lf 92919001391241)) (lf 7315234829) (lf 14027448519) (lf 958515)) (node (node (lf 46732801122309) (lf 125354929586206) (lf 46732801122309) (lf 46732801122309)) (lf 99517749035156) (lf 122610110881943) (lf 8389501021)) (node (node (lf 88520954929289) (lf 109964048269376) (lf 88520954929289) (lf 88520954929289)) (lf 69823350956087) (lf 53332555767885) (lf 3277083)) (node (node (lf 88521357631641) (lf 15772467302) (lf 88521357631641) (lf 88521357631641)) (lf 98531217785703672605851654) (lf 13134604257418382180388) (lf 3473749))))) (node (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (node (lf 106113677910161) (lf 16644923512) (lf 106113677910161) (lf 106113677910161)) (lf 118211393151111) (lf 1892455)) (node (node (lf 24740957921293) (lf 3211649) (lf 24740957921293) (lf 24740957921293)) (lf 1941677) (lf 16040714439) (lf 1007699)) (node (node (lf 117108525670547) (lf 139648580960286) (lf 117108525670547) (lf 117108525670547)) (lf 34638307581975) (lf 8191327264458147414166) (lf 2089087)) (node (node (lf 720660063086346376) (lf 126456722931776) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115691405495) (lf 68725987057693) (lf 3490077))) (node (node (node (lf 78582687194285503361908741) (lf 3539297) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10773348923200854310916) (lf 12101460473106039078920) (lf 15369576617)) (node (node (lf 96216999387271) (lf 98966247473176) (lf 96216999387271) (lf 96216999387271)) (lf 16040583343) (lf 14027432081) (lf 8121131109)) (node (node (lf 47830433718291) (lf 1597608) (lf 47830433718291) (lf 47830433718291)) (lf 31339772813337) (lf 53332287332425) (lf 9408965512754617893054)) (node (node (lf 981871590655615122) (lf 16643981379) (lf 981871590655615122) (lf 981871590655615122)) (lf 9371810785588751483038) (lf 69825498701915) (lf 3375413))) (node (node (node (lf 4764917767) (lf 3211631) (lf 4764917767) (lf 4764917767)) (lf 127005338443943) (lf 1925339) (lf 68726792429613)) (node (node (lf 7674638256168252850316) (lf 86871887822876) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460905) (lf 51132995624981) (lf 8523800631)) (node (node (lf 100615582834835) (lf 109963242962996) (lf 100615582834835) (lf 100615582834835)) (lf 1532083) (lf 136903762026697) (lf 3260675)) (node (node (lf 86441664369572614550798358) (lf 125358553464916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1859779) (lf 140202699612319) (lf 3375425))) (node (node (node (lf 40133315338245) (lf 3506553) (lf 40133315338245) (lf 40133315338245)) (lf 1433773) (lf 15906480325) (lf 140203773452463)) (node (node (lf 46731190509587) (lf 138548935098396) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 1761367) (lf 16712122584)) (node (node (lf 7895918115861830975622) (lf 117659958689846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148121757) (lf 14832853147) (lf 3326223)) (node (node (lf 35736342749209) (lf 15435874400) (lf 35736342749209) (lf 35736342749209)) (lf 117111747289221) (lf 6510321745) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (node (lf 106113677861009) (lf 17047576702) (lf 106113677861009) (lf 106113677861009)) (lf 8486430125394151096454) (lf 13208400238163494748198)) (node (node (lf 112709673787525) (lf 98965710602256) (lf 112709673787525) (lf 112709673787525)) (lf 4228243495) (lf 16040714383) (lf 111830139851395718072385586)) (node (node (lf 117108525703317) (lf 12885426211) (lf 117108525703317) (lf 117108525703317)) (lf 93696104703966975552176150) (lf 9076798001593970114710) (lf 8523735103)) (node (node (lf 972865490711117960) (lf 138551351017536) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115691372703) (lf 68725718491165) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 647245) (lf 16711753897)) (node (node (lf 113811198828687) (lf 13087473688) (lf 113811198828687) (lf 113811198828687)) (lf 1369129474381430828) (lf 6107603027) (lf 8389566549)) (node (node (lf 30238247673863) (lf 1376352) (lf 30238247673863) (lf 30238247673863)) (lf 66524279136281) (lf 48933972287513) (lf 8523817025)) (node (node (lf 10477894764999764770828) (lf 17046683715) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 12953575585) (lf 69825498701903) (lf 3506485))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (lf 127005875364007) (lf 6241787981) (lf 15906676909)) (node (node (lf 1812127763) (lf 105563585773596) (lf 1812127763) (lf 1812127763)) (lf 3691421747) (lf 102762974726248130400632852) (lf 17114800375)) (node (node (lf 118208171548823) (lf 125356405981236) (lf 118208171548823) (lf 118208171548823)) (lf 12953542837) (lf 1117012018962530504) (lf 3375365)) (node (node (lf 122606352326807) (lf 136353669906516) (lf 122606352326807) (lf 122606352326807)) (lf 55531042054213) (lf 140202699514015) (lf 3178821))) (node (node (node (lf 84122371432583) (lf 3219847) (lf 84122371432583) (lf 84122371432583)) (lf 128655344124076) (lf 1695823) (lf 1958097)) (node (node (lf 46731190542357) (lf 100066161770526) (lf 46731190542357) (lf 46731190542357)) (lf 11363716797751741530148) (lf 103366625961301253300994070) (lf 114248139091603012690067514)) (node (node (lf 31337759285257) (lf 12214689846) (lf 31337759285257) (lf 31337759285257)) (lf 864793395117523100) (lf 1810525) (lf 3178773)) (node (node (lf 18143888220177) (lf 16912449632) (lf 18143888220177) (lf 18143888220177)) (lf 47834058006599) (lf 1053968771944571074) (lf 3342667)))) (node (node (node (node (lf 872488965) (lf 3211615) (lf 872488965) (lf 872488965)) (lf 303139) (lf 48933166964805) (lf 15504023721)) (node (node (lf 774704907479523460) (lf 125353990062096) (lf 774704907479523460) (lf 774704907479523460)) (lf 91277957943850287122137102) (lf 53331750395977) (lf 2023603)) (node (node (lf 117108525670533) (lf 1925155) (lf 117108525670533) (lf 117108525670533)) (lf 105015642742935) (lf 66526426882133) (lf 140204578824415)) (node (node (lf 50029859676187) (lf 14228676692) (lf 50029859676187) (lf 50029859676187)) (lf 140200686117023) (lf 139103053766813) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3408231) (lf 13221666949) (lf 13221666949)) (lf 1026919682631049348) (lf 1695949) (lf 876643)) (node (node (lf 1187857) (lf 10201333784) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 102157552558725185994768402) (lf 7852433461)) (node (node (lf 47830836371475) (lf 1925288) (lf 47830836371475) (lf 47830836371475)) (lf 66524816023577) (lf 66526963769369) (lf 8389402689)) (node (node (lf 14832378013) (lf 13422559304) (lf 14832378013) (lf 14832378013)) (lf 1597507) (lf 52232909938719) (lf 3473719))) (node (node (node (lf 13355835527) (lf 3506547) (lf 13355835527) (lf 13355835527)) (lf 1035927981531652230) (lf 5167947789) (lf 1957999)) (node (node (lf 12013707411) (lf 116558702215196) (lf 12013707411) (lf 12013707411)) (lf 3691405331) (lf 121510599237829) (lf 17114783975)) (node (node (lf 100615985488019) (lf 136351522422836) (lf 100615985488019) (lf 100615985488019)) (lf 16980074677) (lf 6376104027) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 125358687682646) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 46734412128261) (lf 1144036915530023070) (lf 3342663))) (node (node (node (lf 92918464454789) (lf 3391869) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 6375989319) (lf 974965)) (node (node (lf 29139004465157) (lf 116558836432926) (lf 29139004465157) (lf 29139004465157)) (lf 11363716797751741415444) (lf 103367511432038389123694614) (lf 17114816699)) (node (node (lf 84628054252200188107210760) (lf 139650191573046) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35738356244535) (lf 68725718605909) (lf 3473689)) (node (node (lf 53330676293661) (lf 138553766936676) (lf 53330676293661) (lf 53330676293661)) (lf 56629748359175) (lf 13134604257418382426148) (lf 3375445)))) (node (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (lf 29140078338053) (lf 12101460473106039095364) (lf 2040037)) (node (node (lf 17043571204103) (lf 139647641436176) (lf 17043571204103) (lf 17043571204103)) (lf 12819226791) (lf 12396576851988690042896) (lf 1859795)) (node (node (lf 7822230220957683957892) (lf 12080971828) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1107986125593821334) (lf 53332287348761) (lf 1148555360443678910)) (node (node (lf 120407194837147) (lf 1597536) (lf 120407194837147) (lf 120407194837147)) (lf 140200551833775) (lf 139103053652125) (lf 3522863))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (lf 10846928735012479320070) (lf 1695939) (lf 1925347)) (node (node (lf 44533509398537) (lf 15771828248) (lf 44533509398537) (lf 44533509398537)) (lf 11879686313) (lf 14698602707) (lf 8121147479)) (node (node (lf 47832447049751) (lf 100067638165556) (lf 47832447049751) (lf 47832447049751)) (lf 3959840795) (lf 119311441764505) (lf 3187075)) (node (node (lf 34636696870935) (lf 138551887888456) (lf 34636696870935) (lf 34636696870935)) (lf 811075) (lf 105785658228184424664121374) (lf 3473723))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 792726454291169416) (lf 14027432133) (lf 17114718439)) (node (node (lf 15944596496403) (lf 126454307012636) (lf 15944596496403) (lf 15944596496403)) (lf 12148170899) (lf 990910679573217428) (lf 16577781943)) (node (node (lf 118208171532423) (lf 12214362166) (lf 118208171532423) (lf 118208171532423)) (lf 16980123829) (lf 6376087579) (lf 3227913)) (node (node (lf 18144022470673) (lf 136353804124246) (lf 18144022470673) (lf 18144022470673)) (lf 112713432342661) (lf 6510338137) (lf 3457353))) (node (node (node (lf 110512261177481) (lf 3359103) (lf 110512261177481) (lf 110512261177481)) (lf 1450157) (lf 14966989007) (lf 974947)) (node (node (lf 83417800140907063963435012) (lf 126454441230366) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1499191) (lf 119311441649815) (lf 14020088513050675347548)) (node (node (lf 119307817394327) (lf 116561118134336) (lf 119307817394327) (lf 119307817394327)) (lf 34638576148511) (lf 68725987057749) (lf 3326235)) (node (node (lf 88521357631633) (lf 136354877866086) (lf 88521357631633) (lf 88521357631633)) (lf 118211393167559) (lf 15906676933) (lf 3490133))))) (node (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (node (lf 88521223381137) (lf 16912449643) (lf 88521223381137) (lf 88521223381137)) (lf 127008023044231) (lf 56631493189671)) (node (node (lf 42333143965709) (lf 85771570872336) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 13893165199) (lf 811091)) (node (node (lf 117110136283283) (lf 1376291) (lf 117110136283283) (lf 117110136283283)) (lf 93694038668630720082395158) (lf 9076798002144061571222) (lf 8523833455)) (node (node (lf 972865490711134356) (lf 12885778496) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115691405471) (lf 68725718556749) (lf 3522845))) (node (node (node (lf 9463472261) (lf 3375461) (lf 9463472261) (lf 9463472261)) (lf 99517413531813) (lf 14564270277) (lf 2040009)) (node (node (lf 96217938927759) (lf 100065759117336) (lf 96217938927759) (lf 96217938927759)) (lf 16040452239) (lf 941365585509941392) (lf 8121131093)) (node (node (lf 17044108140551) (lf 13423149128) (lf 17044108140551) (lf 17044108140551)) (lf 66524279136309) (lf 66526963769429) (lf 8523849849)) (node (node (lf 981886983952629915) (lf 16644595832) (lf 981886983952629915) (lf 981886983952629915)) (lf 1581121) (lf 53332690001999) (lf 3391797))) (node (node (node (lf 4765048839) (lf 3244399) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 1053962173398220994) (lf 13429788191944845393964)) (node (node (lf 7674638256168252850312) (lf 11275567132) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879653521) (lf 51132995510293) (lf 7986798679)) (node (node (lf 118207768879251) (lf 116560312827956) (lf 118207768879251) (lf 118207768879251)) (lf 1532059) (lf 119311307448473) (lf 3293443)) (node (node (lf 86441664369572614550798350) (lf 126458065109076) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1613893) (lf 140202699579599) (lf 3408193))) (node (node (node (lf 40133852209157) (lf 3539321) (lf 40133852209157) (lf 40133852209157)) (lf 1532077) (lf 13758931085) (lf 140203773255855)) (node (node (lf 46732801122323) (lf 139648446742556) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 52232641470487) (lf 2056315)) (node (node (lf 7896026205551422750854) (lf 12214599734) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16980025517) (lf 16846151899) (lf 3457297)) (node (node (lf 53328528793625) (lf 876640) (lf 53328528793625) (lf 53328528793625)) (lf 125908377182341) (lf 6510321697) (lf 3244363)))) (node (node (node (node (lf 1597587) (lf 3244381) (lf 1597587) (lf 1597587)) (node (lf 725166411895472272) (lf 138555109113976) (lf 725166411895472272) (lf 725166411895472272)) (lf 8486466154191170060422) (lf 13208400242012120989734)) (node (node (lf 112710479126669) (lf 100065222246416) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 1712209) (lf 2056439)) (node (node (lf 99516071190661) (lf 14362001443) (lf 99516071190661) (lf 99516071190661)) (lf 93696104730989123407757334) (lf 1777753) (lf 8523604031)) (node (node (lf 1269787) (lf 139650862661696) (lf 1269787) (lf 1269787)) (lf 140200686117047) (lf 105181121531399715726917660) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3506533) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 745549) (lf 1117019166727536808)) (node (node (lf 927828394321764486) (lf 109961363914776) (lf 927828394321764486) (lf 927828394321764486)) (lf 1369121227842879504) (lf 5704933395) (lf 8389566517)) (node (node (lf 47830433718279) (lf 15302197348) (lf 47830433718279) (lf 47830433718279)) (lf 35737953542169) (lf 66526426865689) (lf 8523620417)) (node (node (lf 10478164982626875818004) (lf 17047249022) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115691323553) (lf 53332689936415) (lf 3522869))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (lf 127005338427527) (lf 5436448781) (lf 16980484301)) (node (node (lf 82814444134824463330082835) (lf 10469531676) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959857203) (lf 102762974708232082422267924) (lf 16712130791)) (node (node (lf 100615582834823) (lf 126455917625396) (lf 100615582834823) (lf 100615582834823)) (lf 12953542813) (lf 977398781112287384) (lf 3391749)) (node (node (lf 122606218043535) (lf 138552693194836) (lf 122606218043535) (lf 122606218043535)) (lf 46734143692805) (lf 1144036915530088654) (lf 3227973))) (node (node (node (lf 92918464454791) (lf 3277179) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 5436465223) (lf 1958065)) (node (node (lf 29138736029701) (lf 105563719991326) (lf 29138736029701) (lf 29138736029701)) (lf 11363716797751741530132) (lf 103367511432038939215151126) (lf 17114833147)) (node (node (lf 84628054144109948558278664) (lf 15772074038) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1135012671697289372) (lf 53332555817045) (lf 3277079)) (node (node (lf 35736342732825) (lf 17046683744) (lf 35736342732825) (lf 35736342732825)) (lf 56630151028807) (lf 1876069) (lf 3391821)))) (node (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (lf 319523) (lf 40136939708425) (lf 2040039)) (node (node (lf 918828892453732493) (lf 9664552976) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702695) (lf 44535388905489) (lf 2056419)) (node (node (lf 117110136348821) (lf 16643981347) (lf 117110136348821) (lf 117110136348821)) (lf 855784546461073558) (lf 48934106603545) (lf 140204578693311)) (node (node (lf 10404369013426501156891) (lf 14362001475) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015911309471) (lf 139103053717709) (lf 3260715))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 1679555) (lf 1007723)) (node (node (lf 26939175854089) (lf 125354526933016) (lf 26939175854089) (lf 26939175854089)) (lf 12953460911) (lf 14430150867) (lf 2023543)) (node (node (lf 47832446984211) (lf 16644374648) (lf 47832446984211) (lf 47832446984211)) (lf 11511056563710617616408) (lf 66526426767385) (lf 8120967233)) (node (node (lf 8117288054694580748428) (lf 13422649416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 565315) (lf 69825364418639) (lf 3506487))) (node (node (node (lf 11208417415) (lf 3539315) (lf 11208417415) (lf 11208417415)) (lf 11342766245) (lf 7315628109) (lf 69826438291535)) (node (node (lf 14161191059) (lf 117658213859356) (lf 14161191059) (lf 14161191059)) (lf 92484965266054652776169490) (lf 119311307415701) (lf 17114783959)) (node (node (lf 118208171532435) (lf 138550545711156) (lf 118208171532435) (lf 118208171532435)) (lf 16980074653) (lf 6241869851) (lf 3383707)) (node (node (lf 8191210140077751713934) (lf 126458199326806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 55531042021381) (lf 1144036915261587614) (lf 3375433))) (node (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (lf 3020201997) (lf 7449862223) (lf 958563)) (node (node (lf 46731190509573) (lf 117658348077086) (lf 46731190509573) (lf 46731190509573)) (lf 12148170917) (lf 122610110882003) (lf 2072701)) (node (node (lf 84628054252200188107194376) (lf 12885450816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738356211759) (lf 51133398294557) (lf 3490073)) (node (node (lf 53328528744465) (lf 139653278580836) (lf 53328528744465) (lf 53328528744465)) (lf 56630687948871) (lf 13134568224772871192612) (lf 3391829)))) (node (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (lf 55528894341157) (lf 99135164195684672269221896) (lf 1876169)) (node (node (lf 25840603766799) (lf 85772107743256) (lf 25840603766799) (lf 25840603766799)) (lf 11745419407) (lf 14027448521) (lf 1728691)) (node (node (lf 1237015) (lf 12215189558) (lf 1237015) (lf 1237015)) (lf 1107989974220062870) (lf 66526426882121) (lf 1148555360443547838)) (node (node (lf 120407060603027) (lf 15301640259) (lf 120407060603027) (lf 120407060603027)) (lf 140200551833759) (lf 1135028616763637916) (lf 3211569))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (lf 10847144907794593103878) (lf 1794255) (lf 2056427)) (node (node (lf 82209907429036952849072136) (lf 136349643374616) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751766673) (lf 14430134419) (lf 8121147447)) (node (node (lf 47832446984199) (lf 105565196386356) (lf 47832446984199) (lf 47832446984199)) (lf 8254873627) (lf 136903762043081) (lf 3195139)) (node (node (lf 52228882915351) (lf 139651399532616) (lf 52228882915351) (lf 52228882915351)) (lf 1614019) (lf 105785658223678075989245982) (lf 3162431))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (lf 483373) (lf 14832771277) (lf 17114718415)) (node (node (lf 29138736029715) (lf 10469859356) (lf 29138736029715) (lf 29138736029715)) (lf 12550856883) (lf 972894631594852500) (lf 16577650871)) (node (node (lf 118209782210711) (lf 13087719478) (lf 118209782210711) (lf 118209782210711)) (lf 12953428125) (lf 6107586587) (lf 3326217)) (node (node (lf 35736342749213) (lf 138552827412566) (lf 35736342749213) (lf 35736342749213)) (lf 125908377215173) (lf 6510338129) (lf 3490121))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (lf 1417381) (lf 16040730831) (lf 974931)) (node (node (lf 86321931657363) (lf 15771877406) (lf 86321931657363) (lf 86321931657363)) (lf 34638441930791) (lf 122609976631447) (lf 16980599021)) (node (node (lf 88520954912905) (lf 117660629778496) (lf 88520954912905) (lf 88520954912905)) (lf 34638307647519) (lf 53332555767837) (lf 3375389)) (node (node (lf 106113677910173) (lf 138553901154406) (lf 106113677910173) (lf 106113677910173)) (lf 127008023060679) (lf 15906676901) (lf 3539285))))) (node (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 106113677893785) (lf 16913358972) (lf 106113677893785) (lf 106113677893785)) (lf 8486466157489772093634) (lf 13208400242012121219142)) (node (node (lf 24740957888517) (lf 86871082516496) (lf 24740957888517) (lf 24740957888517)) (lf 3288719399) (lf 16040845519) (lf 811059)) (node (node (lf 86321931657349) (lf 12080021539) (lf 86321931657349) (lf 86321931657349)) (lf 93696104730989123407855654) (lf 9076770979996205891734) (lf 8523833439)) (node (node (lf 972861642219094152) (lf 15772155968) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200686117051) (lf 51132995575837) (lf 3490079))) (node (node (node (lf 10000343173) (lf 3391845) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 13490495625) (lf 2039977)) (node (node (lf 113811198713999) (lf 105563317338136) (lf 113811198713999) (lf 113811198713999)) (lf 8781505959783715618958) (lf 1728595) (lf 8121131061)) (node (node (lf 30238650343447) (lf 14228455508) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558553) (lf 53332287332377) (lf 8523849825)) (node (node (lf 981886983818403986) (lf 16912449603) (lf 981886983818403986) (lf 981886983818403986)) (lf 11806208975238511067168) (lf 69825498701911) (lf 3424565))) (node (node (node (lf 79187223900077411688054791) (lf 3285391) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 127005875314855) (lf 1679437) (lf 16980484325)) (node (node (lf 7674638256168252833928) (lf 98966515908636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 102762974726248130400632900) (lf 7986798647)) (node (node (lf 87421443301511) (lf 117659824472116) (lf 87421443301511) (lf 87421443301511)) (lf 12819325107) (lf 136903762026649) (lf 3326211)) (node (node (lf 86441664369572614550765582) (lf 14227955796) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 46734412161093) (lf 122609976598687) (lf 3522881))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (lf 1532079) (lf 15906611405) (lf 9372022478413690945710)) (node (node (lf 15944596496389) (lf 11275583518) (lf 15944596496389) (lf 15944596496389)) (lf 31339638464533) (lf 52232641372183) (lf 8523849851)) (node (node (lf 1253401) (lf 125356540198966) (lf 1253401) (lf 1253401)) (lf 16980025501) (lf 14967070875) (lf 3490067)) (node (node (lf 53328528793617) (lf 1925216) (lf 53328528793617) (lf 53328528793617)) (lf 8412634141899923931268) (lf 106389051217826615441096736) (lf 3260747)))) (node (node (node (node (lf 106662426886276) (lf 3277149) (lf 106662426886276) (lf 106662426886276)) (node (lf 864779649745649816) (lf 139654620758136) (lf 864779649745649816) (lf 864779649745649816)) (lf 1646665) (lf 16040911047)) (node (node (lf 112711552868493) (lf 105562780467216) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 53331750412361) (lf 2023651)) (node (node (lf 117108257235077) (lf 786467) (lf 117108257235077) (lf 117108257235077)) (lf 93696104730988573316399126) (lf 53332287348821) (lf 69826438225983)) (node (node (lf 17044376608787) (lf 13422362691) (lf 17044376608787) (lf 17044376608787)) (lf 106115691307167) (lf 139103053766869) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3539301) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 745551) (lf 893035)) (node (node (lf 927837190414786694) (lf 116558433779736) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783081) (lf 6107619411) (lf 7852564565)) (node (node (lf 47832447000599) (lf 15436415078) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023605) (lf 66526963769417) (lf 8389599329)) (node (node (lf 10478164982626875768844) (lf 116561655005256) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12953460897) (lf 69825498701855) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3359091) (lf 10134610055) (lf 10134610055)) (lf 1035923583082487942) (lf 6241755205) (lf 16980484269)) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 102762974726246480931749908) (lf 16712130775)) (node (node (lf 118207768879239) (lf 12080472116) (lf 118207768879239) (lf 118207768879239)) (lf 16980123835) (lf 1117012018962432152) (lf 3416479)) (node (node (lf 7010483411371519295630) (lf 139652204838996) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 55530236715013) (lf 1004422578034032798) (lf 3211591))) (node (node (node (lf 92919001325703) (lf 3309947) (lf 92919001325703) (lf 92919001325703)) (lf 3288703013) (lf 6376005711) (lf 1941713)) (node (node (lf 46730922074117) (lf 10603749406) (lf 46730922074117) (lf 46730922074117)) (lf 93091568007182266614972436) (lf 103367511405016791359471638) (lf 16980599003)) (node (node (lf 84628054252200188107210772) (lf 136351656640566) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1135009372759752860) (lf 68725987057755) (lf 3375385)) (node (node (lf 53328528777241) (lf 15301697636) (lf 53328528777241) (lf 53328528777241)) (lf 56630687899719) (lf 55531981545509) (lf 3342673)))) (node (node (node (node (lf 2483101701) (lf 3342687) (lf 2483101701) (lf 2483101701)) (lf 417827) (lf 44535120453641) (lf 1892521)) (node (node (lf 918828892453707908) (lf 136349106503696) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 53331750395921) (lf 2056403)) (node (node (lf 117110136283269) (lf 16912449571) (lf 117110136283269) (lf 117110136283269)) (lf 1107989974220161190) (lf 53332287348809) (lf 140203773386943)) (node (node (lf 10404369013426501148690) (lf 14362894422) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200551866551) (lf 121510330736797) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 3506535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 1794253) (lf 1941739)) (node (node (lf 26939175837705) (lf 126454038577176) (lf 26939175837705) (lf 26939175837705)) (lf 11879702673) (lf 14698586323) (lf 8523817079)) (node (node (lf 30238650327047) (lf 16912810108) (lf 30238650327047) (lf 30238650327047)) (lf 1531963) (lf 119311441764553) (lf 1729451534465302592)) (node (node (lf 1302559) (lf 15772221512) (lf 1302559) (lf 1302559)) (lf 581699) (lf 52232641437727) (lf 3522871))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (lf 11342766217) (lf 7315496973) (lf 69826438291503)) (node (node (lf 7748434236364146507923) (lf 10469769244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 121510330671253) (lf 17114783927)) (node (node (lf 118209782145171) (lf 139650057355316) (lf 118209782145171) (lf 118209782145171)) (lf 12953493677) (lf 6376087635) (lf 3522823)) (node (node (lf 1318945) (lf 14362173526) (lf 1318945) (lf 1318945)) (lf 97926681079912863791333380) (lf 6510338141) (lf 3408201))) (node (node (node (lf 110511187370117) (lf 3441021) (lf 110511187370117) (lf 110511187370117)) (lf 7315234853) (lf 7449731087) (lf 958547)) (node (node (lf 46732801187861) (lf 10603986974) (lf 46732801187861) (lf 46732801187861)) (lf 12148056213) (lf 122610110881991) (lf 8389615725)) (node (node (lf 88520954929301) (lf 13087801408) (lf 88520954929301) (lf 88520954929301)) (lf 35738356211743) (lf 68725718605853) (lf 3522841)) (node (node (lf 53330676293657) (lf 15435915366) (lf 53330676293657) (lf 53330676293657)) (lf 56630687883271) (lf 13134604253569890156580) (lf 3424597)))) (node (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (lf 55528894275589) (lf 12101460469257547055112) (lf 1876137)) (node (node (lf 43432789811215) (lf 86871619387416) (lf 43432789811215) (lf 43432789811215)) (lf 16040452263) (lf 14027448465) (lf 1126035161941164210)) (node (node (lf 17044108140563) (lf 12886278208) (lf 17044108140563) (lf 17044108140563)) (lf 9076653868811560468630) (lf 48934106505241) (lf 1148555359906676926)) (node (node (lf 120409073901723) (lf 15435874371) (lf 120409073901723) (lf 120409073901723)) (lf 140200551768223) (lf 1826911) (lf 3244337))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (lf 100617059377319) (lf 1925327) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 138548666662936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953460909) (lf 14698569875) (lf 8523800679)) (node (node (lf 84023517546408279781031942) (lf 12080144436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11585104751532957909018) (lf 119311441666201) (lf 3227907)) (node (node (lf 52231030431767) (lf 117661971955796) (lf 52231030431767) (lf 52231030431767)) (lf 1630403) (lf 140202699612375) (lf 3211583))) (node (node (node (lf 40133315338247) (lf 3449251) (lf 40133315338247) (lf 40133315338247)) (lf 876603) (lf 14027432077) (lf 17114718383)) (node (node (lf 46730922074131) (lf 15771861020) (lf 46730922074131) (lf 46730922074131)) (lf 12282388627) (lf 990909030104334484) (lf 2039929)) (node (node (lf 118209782145159) (lf 109963377180726) (lf 118209782145159) (lf 118209782145159)) (lf 16980123821) (lf 104576584825608357357961242) (lf 3178765)) (node (node (lf 53328528793629) (lf 139652339056726) (lf 53328528793629) (lf 53328528793629)) (lf 117111478853765) (lf 6510338081) (lf 3539273))) (node (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (lf 11611185293) (lf 14027448463) (lf 974899)) (node (node (lf 99516071190675) (lf 136350046027806) (lf 99516071190675) (lf 99516071190675)) (lf 31339772698647) (lf 122609976533143) (lf 16980484317)) (node (node (lf 119307817394325) (lf 12885688384) (lf 119307817394325) (lf 119307817394325)) (lf 69823216672799) (lf 68725987057741) (lf 3391773)) (node (node (lf 88521357598865) (lf 139653412798566) (lf 88521357598865) (lf 88521357598865)) (lf 118210990497927) (lf 15369543845) (lf 3359063))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2472375c6350dd5 0x14944d74a138652 0x145c2744a158a5e 0x16942744a1787de) (w 0x14644e04a1987ea 0x144c4e84a1b937e 0xc7250dca1b0a4a 0xc6218ac3150d26)) (q (w 0x12a4276431d85ae 0xe1c1c8826a943b 0x287e43a8826870f 0x13ae278867d09d5) (w 0x13c63b787550ffe 0x146c2754a2182e6 0x3c41764a238b52 0x1402512c2cb0d66))) (q (q (w 0x1ffa513c6d50b8a 0x28ae3ea8a2990fa 0x1dbc516c87d0f5d 0x28be165816f0612) (w 0x21d44394a3181e2 0x2be15280ae90e7 0x28ce097851502dd 0x28d634886970e31)) (q (w 0x136c323803307cd 0x12dc377870109b2 0x28e606881a0946f 0x13b451dca290edd) (w 0x19fc34484ec947b 0x1c0434b84da947f 0x290e16583089483 0x1bb43804a458276)))) (q (q (q (w 0x12a428884ca948f 0x292e36a85049493 0x21f443d4a4d8296 0x293e09d84ee90f7) (w 0x140e28186910a11 0x142608b83df09b9 0xcb4528c0e905d9 0x288a529c6890cee)) (q (w 0xe3c1354a238252 0x8040c44385870a 0x295e2f4860694ab 0x29662a38549135d) (w 0x29644dc85451395 0x22b42a188ae94b3 0x1dfa2a1ca59117a 0x44426d477f90ea))) (q (q (w 0x1ffc43e87f294b7 0x1e9c42f878094bb 0x298643a87c494bf 0x291a531c65f054d) (w 0x80447b4a658c8e 0x29a643e881894cf 0x13a4535ca5d0999 0x29b625486a50a26)) (q (w 0x213e3aa884f0d15 0x2702537c39f04d5 0x1e9a538c9b30a8a 0x14fc4e847a790be) (w 0x18ac4f44a739366 0x29de4d98a759256 0x200a53cc3930e39 0x1c6a53dc835109a))))) (q (q (q (q (w 0x1b6c376838d0cb6 0x23ec480890314fb 0xe7418a4a7f91d6 0x2a0e34285f69503) (w 0x2a1636b839d0631 0x206c543c8750fe9 0x143c2f384c91513 0x20642f34a8b8952)) (q (w 0x25e43118980951b 0x15144bd4a8f923e 0x29a43ff4a9192f2 0x2a4e19282ee94d3) (w 0x297e0d78a5f05e1 0x1e9240fc821103d 0xc62530c3a714c2 0x2a144ac4a958dba))) (q (q (w 0xff42834a97931a 0x1fde42f87f687fb 0x6bc2678a998f02 0x2a2654485e69537) (w 0x2a76352852509a2 0x258254fc3d909b1 0x29b2550c95f0a8a 0x81c4614a6d8d76)) (q (w 0x156c2aa85e69547 0xae615c826a8aab 0x2a4a2adc3d909c1 0x19e41744a938596) (w 0x4444e542e985e6 0x1d443c142f392a6 0x255c08889ce8ea3 0x1e5c40a87e88f07)))) (q (q (q (w 0x9aa552c2610862 0xd3c1af86390cbe 0x2aa636786e2954f 0x3a555c6d10dc5) (w 0x19dc2684aad87fe 0xe4c1d844c98992 0x1d243cc44d18402 0x21d442d479984c2)) (q (w 0x12d426d4aaf8f4a 0x2ace36b83189563 0x283a55ac2450629 0x17245264ab78d82) (w 0x2ae609d88e6949b 0x1e9255dc59909b5 0x26940074abd90ea 0x2afe41087aa934b))) (q (q (w 0x13341778ac18ff6 0x2b0e35982cb0642 0x2b1629f854913b5 0x2b144dc85411361) (w 0x20ac42687f8958b 0x2b262fb84cd158f 0x9aa565c23f0629 0x20843fd4397872e)) (q (w 0x2ab61df8aac8ff7 0x23da566c20712fd 0x217c42e4acf83f2 0x2b46543885a90bb) (w 0xc6a418c87d1061 0x15a2569c6910d3a 0xb2418d4ad58dde 0x2b6634484cc95af)))))) (q (q (q (q (q (w 0x1b8a3cbc79704c1 0x120c3334adb8d96 0x12fc0ce85688ccf 0x12fe16183b0833b) (w 0x1e94184874f0f61 0x1a9c54983250596 0x14642754add8d7a 0x2b8642f887695bf)) (q (w 0x249a2adc5970ab5 0x41c0c54ae38a46 0x2b9e34482ec95cb 0x1f62574c56b09b1) (w 0x1bb438c47d990be 0x2bb642b873e95d7 0x9aa577c0010f26 0x1f92578c35306ca))) (q (q (w 0x2bb6218800115da 0x1f92579c2cb05d5 0xb5c17c4af590ae 0x2be62d384e895ef) (w 0x21d43eb4afb8d82 0xb2c1834afd8fea 0xd541b4826a95ff 0x1d1e3a487469603)) (q (w 0x1f823a4c2db01ad 0x2c0e218875f10ce 0x209c26386850be1 0x9aa413c74f0fea) (w 0xc7417c839504fa 0x2084402439585ae 0x9aa583c7b5160b 0x1bbc34f4b0985ba)))) (q (q (q (w 0x15f407b84ca9617 0xf2c4bc4b0d8d66 0x1b242744b0f9302 0x12a42654b118952) (w 0x2c5658384ea9627 0x173a522c6c91489 0x1bcc1354b178de2 0x2c6e39389de9633)) (q (w 0x13ac58ecb070615 0x1f7258fc12f0596 0x1c9c49c4b219042 0x1dde3a987769647) (w 0x7f41d8835d0709 0x2c9e1e584c6964b 0x21da594c0eb118d 0x1cfc00047f78fee))) (q (q (w 0x297457c473f8e82 0x1d0625486c10996 0x2be617786890995 0x92e1258b090631) (w 0x1eb23dbc7530f6d 0x2bbc13047538ea6 0x1e4e3c982608f5b 0x9aa3f2c7e50861)) (q (w 0xd441354aef8696 0x66c2b4435186c6 0x1dc20cdc6f10b86 0x1f5a1b1c7a510ea) (w 0x3c417747a5943e 0xdfc5184b2b8d66 0x1f6a518c6c3024e 0x2cb63b987db909a))))) (q (q (q (q (w 0x5d2594c0f11651 0x1fd42644b2f965a 0x19c444474f8e9e 0x2cce396891e9663) (w 0x2cd60fb81ef1195 0x259bca870ee1 0x2c9239cc73b0e72 0x28ec277473b858e)) (q (w 0x12a4364812f1466 0x2cee58e84ee9673 0x2c6259ec38d0e35 0x2cdc0b74b198c7a) (w 0x2cdc2654b3f8996 0x2474193891e9683 0x1b241bb830c9687 0x2d1e376871a968b))) (q (q (w 0xc16186867f0609 0x24e2186c12911d5 0x1b2458f4b498e5a 0x1d543d7830a963f) (w 0x1dd455f82ec8eab 0x2afe59681728f5f 0x24e25a5c2c90631 0x1a7a5a6c9290b4e)) (q (w 0x1c8a5a7c4b905be 0x15f43a04b518732 0x2cea5a9c0f70d66 0x15044944b3b8d92) (w 0x2d5e25a850496ab 0x13ba5a8c6f316a1 0x2c1e364830f160e 0x2bba5acc7d50835)))) (q (q (q (w 0xc8c58f4aef86ae 0x2d6e25a84dc963f 0x2c243ec87d1049 0x145459c429d853a) (w 0x181c34087109673 0xfbc2dc84ea96bb 0x1a143034b5f8a3e 0xacc5774b6189de)) (q (w 0x3ac4644b638762 0x2d9e2c48a4896cb 0x2da65af8a3b02d9 0x132a5b5c0a50189) (w 0x64c5524b6d8b12 0xc0b14b6f8322 0x9f41184b71800a 0x198c1354b7396e2))) (q (q (w 0x2bf657e842296eb 0x2692570cae11051 0x29742654b7782ae 0x281c5774b79943a) (w 0x208441b4b7b86b6 0xd341ae826a96fb 0x2d065a0816c96ff 0x23b25c0c6af0999)) (q (w 0x29ec2774b83952e 0x2df43ee4b858c1a 0x4740948b828fbb 0x1084596816c96fb) (w 0x2e0e43a8832965b 0x195e32a86571549 0x107a5c3c6850c15 0x29742774b899456))))))) (q (q (q (q (q (q (w 0x1b141f785111492 0x1a242794a498952 0x13ce3d98803061e 0x182a5c5c2b50761) (w 0x20143438821106e 0xec41c48b7e900b 0x2e3415a8b7e971b 0x13bc4028b06971f)) (q (w 0x16e427948058d8a 0x1bea279c37f0276 0x20a23fbc4cf0fee 0x2b1c2f8482990be) (w 0x20d6426883490bf 0xec23facb830fe9 0x2b1e1c6871b0cda 0x63c04d809d0f59))) (q (q (w 0x76c0e181c70322 0x2c1e52e84c68137 0x277450885b91201 0x2e4656084ce9707) (w 0x1382415c84d1055 0xa541d84b938ad6 0x2e5e08e8318972b 0x21625cccb8709dd)) (q (w 0x2e762758b9b9452 0x2e7e36b838d062d 0x132a5d0c3c50bed 0x21f43ff4ba395a2) (w 0xfbc1e584ef0bee 0x44426e47ff8bd2 0x184434a871a90fb 0xf142114ba58da6)))) (q (q (q (w 0x2ea625a887c974f 0xe1c1d882990e35 0x1d1e3a380009757 0x6b40d7808316dd) (w 0xad45774bad83b6 0xe245ca8316975f 0xec41c48aee972b 0x2ece1f7860c9763)) (q (w 0x93a1d1c3410745 0x1c6c18b865f0cb6 0xe6c1cb4bb58dae 0x2ede329871a872f) (w 0x1c6c5dcc29f062d 0x2eee36b86ed0736 0xb5c18e829b0635 0x2efe2f48608977b))) (q (q (w 0xe8e18e8bbd0745 0x5925e0c27d05f1 0x1f1a0b2c0050006 0xa5418a47c78f92) (w 0x2f0e1cb831c852b 0xfbc5e2c5e90c15 0x2ef41ca83a2978f 0xe8e36b8bc2872b)) (q (w 0xc725e1c6c5178d 0x2bc25e3c38d0dae 0x1c6a5ddc2d71776 0x147c4dc4bc99632) (w 0x2f361c283b09797 0x28725e7c055062d 0xd3c1354bd18a22 0x3dc5b64bd386be))))) (q (q (q (q (w 0x99c1b74bd58d66 0xa645a3436f84c6 0x1a6438d4bd797a6 0xe2414a83b097b3) (w 0x2de62548b78852b 0x62c5edc02b09b9 0x13a25eec691021e 0xe2c18a4bdf87de)) (q (w 0x1e263e4878897c3 0x2c6255bc6bb156d 0x2f8e390871d0cbe 0xf5c2188af50f99) (w 0xb5c0a48a848f9b 0x2d445378be295eb 0x25c2537c6d30cb6 0x2ec25a8c9010276))) (q (q (w 0xe6438e4baf975e 0x1c825d8cb1904d6 0x25a238fc71f0d1a 0x27ca390c8fb0276) (w 0x2ba5f2c9bb0796 0x14414e40af8916 0x101e1df8406853b 0x17aa205c3bf0815)) (q (w 0xefc20445eb8786 0xf9e1de83e68813 0x1942206c3bf0819 0x18e433346518c6e) (w 0x2f9e368831c8ccf 0x19125d4c53b1751 0x85411d46458c5e 0x85610a823c8477)))) (q (q (q (w 0x12ca11ec21705a9 0xed41eb42d58772 0xfe61db83f887af 0x1962110c2130441) (w 0x84c11144b38c62 0x19661918a248447 0x285a512c6a71525 0x1b1450c4a178d8a)) (q (w 0x2a4e0948b5e9433 0x2db25a2c13b1689 0x1b0c2794b5f8d56 0x1d06287874089e7) (w 0x92a518c3231461 0x4bc5be424b8db6 0x28de2208a3696db 0x2d725bec6c51709))) (q (q (w 0x1b5c5634b5d8d7e 0x195e3188656958f 0x23ffc6c50ffd 0x1cf400047458e8a) (w 0x63a180008e7b 0x8a3a1c74d0045 0x1d5c02340238e96 0x1d2e3b380cc808f)) (q (w 0x982066c7690199 0x1e6c14942618f2a 0x8f63d0823c8527 0x10c219fc7bb067d) (w 0x1f8c218474d8fc2 0x1d9e3f384308eaf 0x10c23b4c7e90861 0x1fb422c44318fd6)))))) (q (q (q (q (q (w 0xb563f882d488b3 0x1a2a2afc8090abd 0x2154345479590a2 0x1a2e429868a8f37) (w 0x1baa3d0c86d0dd5 0x21bc37547bb90d2 0x1d0e43a87428dd7 0x157a22cc87508b1)) (q (w 0x21d43ca455f90ea 0x1d9642687648f2b 0x1e1a3bac8210ee9 0x20843a547879042) (w 0x1e163e487848e97 0x332023c7c9008d 0x1f2414940cd8f92 0x1ef643387bc8527))) (q (q (w 0x1e2a3a6c8670e99 0x21ac39e478b90d6 0x1d5e43587568e7b 0x1d6a3ddc86b0f75) (w 0x215c3c7475b90ae 0x1f2642b87d08f1f 0x982000c8470001 0x211c3b34261908e)) (q (w 0x1d1640a87448ecf 0x1d8a3b4c8150ed1 0x1f043bd47638f82 0x1d763e0875c8ef7) (w 0x3a3b0c7c10ec1 0xf04007443b8876 0xef61de800e8783 0x3a1d9c3b3001d)))) (q (q (q (w 0xf0c00743bf877e 0x10d621a800e8787 0x3a220c441001d 0x264c00747c19246) (w 0x1f864bb800e8fa3 0x3a3f1c9a9001d 0x265c00747e7935a 0x1fae4ae800e8fd3)) (q (w 0x3a3f6c8ab001d 0x250400747f19336 0x3e467800e9013 0x1112006c00d0889) (w 0x2c2224007800e 0x92e12583148017 0x28da222c50f16a5 0xea45eb4815886e))) (q (q (w 0x5340a187e08753 0xb3c16687ac9043 0x2f040148230908f 0x344d2484d85f2) (w 0x214650180070016 0x214e0a681430779 0x21560a681431349 0x215e1bb813b0611)) (q (w 0x2912433c7b70611 0xdb2434c37f064a 0x21ae34c86f31782 0x2aca436caaf05d9) (w 0xf1426e486f872e 0x40408787c090eb 0x9cc2288aa49157 0x233e2f985f70c5e))))) (q (q (q (q (w 0x248e194832f1275 0x2bac38e82a30741 0xfc439f43a18dda 0x250627684eb0962) (w 0xf24042849508b1 0xbe222cc6410b16 0x162e16b84958452 0x28724aec72b1421)) (q (w 0x27ca4bbc6bb0a26 0xef24c9c6a10d46 0x265e2708a5b0972 0x266e35186a71295) (w 0x1abc1ea80811535 0x26b61e285f09353 0x28de0a681430f81 0xea45a9c3910761))) (q (q (w 0xe241d843a997a6 0x2f5e29389ca970b 0x2fe14b82a1017d 0x2fa625684ab15d9) (w 0x13225f5c0eb0991 0x2fb60ba8b37966e 0xbb25f7c57d01d6 0x2b6655e8a8715b2)) (q (w 0x2fc636785390dc5 0x9aa5f9c6ed0e39 0x1cfa15ec2bd0566 0x1a5c2834bf58242) (w 0x194c2cf871897ef 0x1eb616887ac97f3 0x4fe09f80010ed9 0x4843b6c2d30611)))) (q (q (q (w 0x2fee2b684c68243 0x2ff636a85c917e5 0x23aa5ffc6d517e5 0x240a600c9730726) (w 0x3006600838b071a 0x300e06f811f02dd 0xc22602c5bf10a1 0xe4c5ff4c078d12)) (q (w 0x119404b4c098b92 0x223c0fd88ca88cb 0x302e1fd8a2683f7 0x214254fc595153d) (w 0x1d122e0c5c70b82 0x343f04c0d81b6 0x1f9a607c0070016 0x304650580070016))) (q (q (w 0x1f9a5fac12b17e9 0x14dc26d4c1382be 0x171e2e38502982b 0x305e0aa815b1349) (w 0x131a5bbc15f16ed 0x191260cc3b9076a 0x20ee317874d1076 0x2fca60dc2730c89)) (q (w 0xd5c5f14c1d873a 0x209a610c38d183f 0x182a611c64107a2 0xa1c5df40438086) (w 0x20ac43042878512 0x17a437085f30513 0x2fa2430c6a30d72 0x306426584c907a2)))))))) (q (q (q (q (q (q (q (w 0x309e23a8606984b 0x30a61ad835911c5 0x2192020c0410085 0x1b840b980438eee) (w 0x1b542e4871c9857 0x2564616c6ed073a 0x30be4c588ed131a 0x30c650885c91201)) (q (w 0x17e2619c5e90be1 0x30522fcc44f08aa 0x1e644204c15896a 0x17c23ccc62f1836) (w 0x196c38f484188aa 0x30d625a84de9837 0x1c025e2c6b91789 0xd41de4c378c7e))) (q (q (w 0x30ee24c84229873 0x30f625a853707f9 0xc7261fc6b9177d 0x45c3f14c418dba) (w 0x303e4c38c0e9887 0x311639a872f1315 0x28444808c3114f1 0x126c3b087ee94f3)) (q (w 0x17c224dc44d0112 0xc2a317c62f0c66 0x11842ce4761824e 0x341df47ef89ba) (w 0x26b64d684de988f 0x1fa2610c6d71841 0x276400680070016 0x12841ec84289893)))) (q (q (q (w 0x141c2df804910a2 0x12d436a8c0b0a02 0xe5c38e4c4b87fe 0x142a626c6ed06ca) (w 0x12ac2634c4f896a 0x166c2c9885098a3 0x305c2e0850298a7 0x31561c38be2982f)) (q (w 0xafc15a83871791 0x315e1c9871e9793 0x214262cc3cf083d 0xf9a62dc49d0942) (w 0x317626d84dd08c2 0x2ec262fc005020a 0xd945ff8aeb0546 0x2f9c38a869e98c3))) (q (q (w 0x185427a84f90bd6 0x1c5616b86cf0dc6 0x18f431d84f50d3d 0xb5c36787150dc6) (w 0x1c560058c3889eb 0x2f8a631c7b71071 0x12ac5fd4c65873e 0x282c0068c108957)) (q (w 0xafc15a826a97f7 0x18f438c8a0a9823 0xd941c34c678c72 0x31ae34c82f898d3) (w 0x17c2636c81b0bcd 0xffc6234c6f943e 0x4141df4c4787f6 0x17ae31d85ea98e3))))) (q (q (q (q (w 0x1c6a31dc4bd0781 0x16545234c738cbe 0x2dcc4374c758c9a 0x2dce16b8af71782) (w 0x31de15b80a50185 0x31e632f839f0e35 0x58a63dcbbd15e1 0x15325b9cb73020a)) (q (w 0x19c61d4c7d8c4a 0x31fe0758b5e9877 0x17c2640c3ed184d 0x320e35483c90c82) (w 0x321629985311371 0x321e09383770611 0x71a644c46307cd 0xc1a645c12706ee))) (q (q (w 0xc1e3638375046e 0x2fd4646c2390615 0x323e3cb87930e8a 0x11c6238846d0c0d) (w 0xc5a648c8430965 0x16fc2804c93847e 0x88613b8220992b 0x325e1ea80ef0991)) (q (w 0x2de2647c6c7191d 0x120c2054c998d4a 0x1b3c2a086e29937 0x327e30d892c993b) (w 0x16bc49486d51271 0x207c4314ca18b52 0x31401280969947 0xc8448e40258186)))) (q (q (q (w 0x329e14f871a994b 0x32a6244804f0161 0x13a2655c6d7168d 0x1c02656ca290b3e) (w 0x1b5c1d44caf8c8e 0x141c02688aa9963 0x54425a81850312 0x30445c24cb38dba)) (q (w 0x1fda65ac34f17a6 0x133a340c6810d0a 0x17c4341882d0ff6 0x133e35486810df6) (w 0x1a06369865b1791 0xf9a3fbc3591189 0xbfc3054cb78c36 0x20c427484eb0d0a))) (q (q (w 0x126444442ff9452 0x32e602e806b0842 0x9d465dc4930cad 0x6bc2f381910326) (w 0x1d1a65ec1df035a 0x63c2188b6f0436 0x70c23b85810ae2 0x71c5ae8291197a)) (q (w 0x77c3c4883510fe 0x201c4018b0506fe 0x4740a384eb11ce 0x20641788cb90312) (w 0xbfc3be87a30faa 0x2484482851707de 0xb2c01c892b1262 0x1ac464f421b8d86)))))) (q (q (q (q (q (w 0x24bc31289250436 0x1b8c4948b4d0d9a 0x24d456d893917e2 0x22ac06c892b064a) (w 0x24e210dc10b118a 0xbc649a82918e52 0x12c18d86d10dae 0x22ac0878a370312)) (q (w 0x160637189348ae3 0xcbc2c0477d8e52 0x1df449c838d123e 0x624349804b062a) (w 0x86c48e8a370ae2 0x86e455810f1256 0x13722b8c72f126d 0x206451484ed094e))) (q (q (w 0x12640f3856b0bce 0x249444484e10b52 0xac47386bb0a32 0x524494807700e2) (w 0xc9448e8cb3146e 0x61408e818b1256 0x2f7437140718436 0x109c2308cb68b03)) (q (w 0x1f0425c84dd09b6 0x12403889350b02 0x1c610d818b030a 0x24e210dcadb1699) (w 0x239c2d7842795b6 0x12d436785050296 0x24ac10d859f1256 0x16065f889288437)))) (q (q (q (w 0x106c2f383c515d1 0x126417f87d51032 0x2224492851707de 0xc8448f820b0c4a) (w 0x1b44366891d125e 0x1b8c49486910d6a 0x75c495821b17e2 0x1b5c148407180e2)) (q (w 0xa460a885048437 0x1ad65a3865f17a5 0x24dc10d877d871a 0x24cc394872f1272) (w 0xc9448f891d0437 0x1c449a88ab865e 0x1b5c35a40719256 0x1ca43978939126e))) (q (q (w 0x24d251bc92b1266 0x28de51b8ae99556 0x2aac5eec7291269 0x24ac51b838d1272) (w 0x5445698506946f 0x247c1978ae895a7 0x18944924a37946e 0x231422283ef15d3)) (q (w 0x1b8c366892f06c2 0x2b6c49c8727126e 0xc9449a8321123e 0x24a403889271256) (w 0x2dfa038ca37123a 0x1c2222c35d1756 0x247419289351552 0x1b2c49c4071946e))))) (q (q (q (q (w 0x109e3968426946f 0x24d2554c7351269 0x12042054427884e 0x132a659c5051757) (w 0x1cd4213467d8cfa 0xd6c49b44279256 0x2b6c49c8727196f 0x24d43978cb69973)) (q (w 0x109c48f8cb99972 0x1c649580711236 0x8c601a85ff0461 0x109e0c280490315) (w 0x1cd43978cb7123d 0x1ce43e583d6997b 0x2be057872287af 0x152449a8cbd1255))) (q (q (w 0x2a1c58647cb80e2 0x330636b877c997f 0x24d43e588ab1235 0x1f2e038892b0a92) (w 0x1c7210dc21b1269 0x1a6405748ab8b3e 0x239c15f84d0815f 0x167c5a685a918aa)) (q (w 0x285a661c9291266 0x24b449783cb160e 0x186c30a857b0d56 0x24cc1c686b5126e) (w 0x2c1e59184a90da2 0x126449683cb1515 0x186c48d857d01ee 0x82c1ad88c51112)))) (q (q (q (w 0x24dc65a81d7040e 0x24a44938cc3160e 0x24cc2a086d10a8e 0x2e1c50b4a8b8a1a) (w 0x2494545821a960f 0x86e49580710f96 0x24d41928cbd1235 0x2474038892b0a82)) (q (w 0x2bbc48d4a8b8436 0x134419282b51647 0x16a436588e7126a 0x24cc54589291986) (w 0x2a2e10d891d1256 0x24e45a6854117b9 0x2a2e038892b1516 0x11ec00280970185))) (q (q (w 0x159c2e681a70866 0xe1405281d3039e 0x1c9c49540c38566 0xec22e6c35b126e) (w 0x24e41c389331822 0x24cc1ab834b0b9a 0x3dc09d8b788b9b 0xd7426888c511ce)) (q (w 0xafe35986c9057e 0x231450b8a5d1619 0x3044340834d125e 0x15ec15f83870762) (w 0x24da15fc4a91266 0x24cc36582bf0752 0x12640f885e6857f 0x206c47380c31112))))))) (q (q (q (q (q (q (w 0x2de4543811d0276 0x23142be80f7161a 0xd7c5e9834f06c2 0xafc49c8727126e) (w 0x249c36484a90d66 0x24d42a085471252 0x24cc2e6891b064a 0x2494038850d1256)) (q (w 0x2a2c10d891d0f96 0xafe07b8b788187 0x249c09d86b30afa 0x24d42a085471252) (w 0x1c4286892b064a 0x2314545821b123a 0xd3610088e7040e 0x24a4493813b17a1))) (q (q (w 0x32f449a85410a8e 0x1b245aa89348753 0x28a41d445cd8d7a 0x24dc2c185e71032) (w 0x12641a6891b06b6 0x804462888911ce 0x30c0eb82070416 0x1f2c492850d1256)) (q (w 0x86c48e85cd1516 0x1cd449540c380e2 0x133417385f68437 0xd363578a87143e) (w 0x1c721d4c6af164d 0x1bb436588e7073e 0x138c2cf8b4d0b52 0x246c1ce8ca48b9b)))) (q (q (q (w 0x1b2c4738af10e3a 0x2d342d485cd0dda 0x247c49589330b3e 0x20022e6c4e30186) (w 0x285c1e585e9069a 0x185430d892f125a 0x152c492850d1256 0x138c03887cb0982)) (q (w 0x285c52e83a88d03 0x186c497892d1517 0xd9c462857d0c2a 0x152c2e686811236) (w 0x1c4286892b0982 0x173627187cb124a 0x1a0649385471551 0x247c038892b0b9a))) (q (q (w 0x12a434045cd8186 0x247c038892b0b9a 0x54463d45cd8186 0xcbc509891b0dba) (w 0x17344948541126a 0x30c48f80711266 0x1736399893680e3 0x24ac061891f00e2)) (q (w 0x30e1518bb880e3 0x2872340c4b50a0d 0x2f3c5f347cb8d8a 0x24da509c2d70da2) (w 0x1cb439989391776 0x2aa61968b431236 0x1c44508933074a 0x13e45b9854c964f))))) (q (q (q (q (w 0x2ebc61086250396 0x32e449a8a130c36 0x1c44998cbd063a 0xf9a509c6d7071a) (w 0x173c2a684df0866 0x13e40d881b316e2 0x1bc45f1836f164a 0x98c5ca82b50d2e)) (q (w 0xc6402a824f176a 0x1b8c1c68933173e 0x24d436b86250c36 0x1c4450891b0662) (w 0x58c02480c08363 0x72c27c820d1952 0x20644188bc28367 0x12642e485e71252))) (q (q (w 0x1440608889041a 0xc5411a824f0096 0x231414085830366 0x19ac0eb8b7f04d6) (w 0x1c745638c110cbe 0x1a6416e82df0e36 0x143449689250362 0x24cc371861b0c4a)) (q (w 0x1b5c593891f071a 0x228448d8331126a 0x1854497893700e2 0x284c48d8331126a) (w 0x1c44508b27123e 0x24cc1c686d70d6a 0x1ad2028cb27123e 0xe4457741cb98d2)))) (q (q (q (w 0x14448e83231236 0x2c9c48f80711142 0x12343384ac79266 0x1bec2f3863f16ab) (w 0x1602438c8711032 0xf2c208892705fe 0x20a440f85f10bce 0x24d437d887710f2)) (q (w 0x1b1c03888a10656 0x2faa208c6a90bd2 0xfbc17f48298796 0x20a44938bf11252) (w 0x12342f3881b150e 0x21c4208863f0ce2 0x160c0f7871b0dca 0x2bbc46282b50cbe))) (q (q (w 0x249465c850d06b2 0x185449786c70c4a 0x24cc0e589370d52 0x2c9c48f861b125a) (w 0x24d436583231236 0x2284028891d0656 0xfbc275405180e2 0x14656380508823)) (q (w 0xbc2438c055049d 0xd8446242f180a2 0x15ec2be893710ef 0x20ea43ccb27123e) (w 0x4b43a34ac784ee 0x1f9421889410246 0x13ac53d860696e7 0x10840b484ea970f)))))) (q (q (q (q (q (w 0x58a0b4cb21160a 0x2d3c15381c9009e 0x1c020b1c6690dfa 0xc5c0b186fd8d32) (w 0x20dc3058235062a 0x247465a838902d2 0x2f4c48d8c110646 0x24a41f7835b069e)) (q (w 0x178c43c892717e2 0x1c445089330ad6 0x24942f58b27123e 0x186c49685e90c4a) (w 0x24dc30a892f0d7e 0x14449c82f10e4e 0x2ebe53d860a90f3 0xc5c08e823509d6))) (q (q (w 0xc440b14bb58632 0x123c2ae8b7282c7 0x5a40d68a170926 0x20dc0088785160a) (w 0x92430587c11072 0x1c040b18315046a 0xe245da869905be 0xc8c074891d196a)) (q (w 0x2f4c48d8c11118a 0x24cc1ad834f06c2 0x22844988921120a 0x17a42f58b27123e) (w 0x21e435f861b125a 0xfbc03886e30a9a 0x249430a892f1252 0x24e439389370c4a)))) (q (q (q (w 0x5a20b1c2f100a2 0x182c3388837091a 0x9261f78235053e 0x181c2f3865316a9) (w 0x200c51488351032 0x92418a811d09d6 0xb746088bd30dfe 0x32ea124c3ef176a)) (q (w 0x181c2f381910326 0x1e2441a88190386 0x4a440388031452 0x9ac473826d1526) (w 0xdc41c183890716 0x248448289330492 0x17a4593891f1142 0x21e435f861b125a))) (q (q (w 0x1854497892907de 0x58c2cc88c5124a 0xbc437186250a9a 0x24e4393893700e2) (w 0xd6c48d416380a2 0x2474188c3230493 0x1c445081630a9b 0x1c9c49b8b27123e)) (q (w 0x22820b1c0511272 0x2c9c48f80710622 0x14449c8727126e 0x13240b584228623) (w 0x206c40e8a870fb2 0x9e45b7416b8bce 0x20ac0d781ad0be2 0xa143fe87f90f0a))))) (q (q (q (q (w 0x239c5e980eb1052 0x22241048203118a 0x5ac24c8493091e 0xf2c188891d196a) (w 0x58c5f889270d5e 0x24bc49285e910f2 0x186c30a8625125a 0x24c449089051266)) (q (w 0x2c9c48f80711142 0x14449c8727126e 0x1b442a6416385e2 0x2284393893702c6) (w 0x24e4593891f00e2 0x249a028c2f100a2 0x146c293892917e2 0x58e17880711142))) (q (q (w 0x2de20b5c4b509b1 0x1cec46242f18d82 0x7d40f788e71112 0x247c0b1805103ca) (w 0x1c44508933164e 0x1c7c14c8b7e80a3 0x24da0b1cb250726 0x58c49c872706c2)) (q (w 0xd7462a42999266 0xc8c48e43119266 0x16bc18889388a9b 0x167c14c88e71942) (w 0xd5c48d429980a2 0x22841c6891d0646 0x24cc6508c5500e2 0x1532188c0510b3e)))) (q (q (q (w 0x1a6432d891b0362 0x2fcc38e871f15de 0x328462a82630622 0x167c03888a11266) (w 0x1a640d8431180a2 0x1b5c5098bf30e3a 0x239c1c9871f0cb6 0x6c6028859f0622)) (q (w 0x6c448e83231645 0x239c1c9871f0cbe 0x1c445089330622 0x2fca0d8c0510b3e) (w 0x115c0d743118d96 0x17dc2f882771076 0x1ff43fc87851056 0x24bc1e588290bd2))) (q (q (w 0x3ac30a86af124a 0x1b8c493892d0a7a 0x24d43678bf10c36 0x168c2d587290e4e) (w 0x23140d88939169a 0x1c445089210532 0x1442ed85df0bae 0x144554891e80a3)) (q (w 0x14603888a11266 0x1c7c38e80c31631 0x2f041184071872e 0x17a41e58ac88363) (w 0x24aa14cc6af0463 0x20c45b0405180a2 0x217c266454d9452 0x16ae30a892e8b47))))))))) (q (q (q (q (q (q (q (q (w 0x13222edc52b1051 0x1eb239dc5230796 0xc141848121046e 0x154c2ab84ca8f5b) (w 0x217e09784ee9053 0x136a43cca2d10b1 0x2fba509c4d90066 0x2cdc0b74aa983de)) (q (w 0x7bc2be85271647 0x1d45724b2781d6 0x15ec3558c18966f 0x2dce074816e96c3) (w 0x2ed619381f702dd 0x2ee6075857d0991 0xbb25e7c6271241 0x197c38f4bdd9582))) (q (q (w 0x1ca44d5839117cf 0x44c1ef84e097d7 0xee41db8a4e97df 0x1b4c32d8718949f) (w 0x12d429d8a4c98d3 0x293c52e8c18949b 0x293e35286bd0a26 0xece00680070765)) (q (w 0x17da63dc0f705d9 0x2662144c6e10512 0x141a650c9a70e5e 0xb0c2684ca58db2) (w 0x32ee10081849973 0xff265ec07d030d 0x14ec55843fd8db2 0x1cbc1ad89a69563)))) (q (q (q (w 0x33161a281a49987 0x331e32e85cb0e3d 0x201a24dc0b90935 0x25401b486790ce) (w 0x332e3768c789993 0x141a666c753105d 0x2ce2240c5050902 0xc8c1844b3981d6)) (q (w 0x33461658127199f 0x60a669c5470dc5 0xbb20ffc1ff00f2 0xee435980f71722) (w 0x149c5dc4b91876a 0x2e462be8b909773 0x118626d846109b9 0x33423f7c7ef09b5))) (q (q (w 0x15c2824cd586fe 0x100c2814cd78a02 0x12d429c8cd699b3 0x1542834cdb8d9e) (w 0x1acc07884cc99bb 0x5ca66fc3b50772 0x14dc54f4ce180ce 0x42c55d4a9f896a)) (q (w 0x339625a853b19c7 0x3182673c06f0305 0x1a5c66b4c618daa 0xb2c1764ce98d1a) (w 0xb6c25e80d699d7 0xeca676c14501fe 0x19c21d9c9a10016 0x53c66c4cef852e))))) (q (q (q (q (w 0x1a9428986e099b3 0x2f765ee84cc99e3 0x11f623d847d0e3d 0x335a373c6e7109d) (w 0x14f43714cf38976 0x234063453d8d9e 0x332a67bc4a319eb 0x102c2804cf98daa)) (q (w 0x167421e856119f7 0x11f43384cfd88c2 0x2f4c15a839119ff 0xecc32e89a10dfe) (w 0x26ac4d3858f0b2a 0x1cd4394872f12ea 0xece5e789a31332 0x2e42680c3250dc1))) (q (q (w 0x233449f82cb064a 0x25d44d3836106b6 0x26644ad87350e5e 0xecc4c88bcf1346) (w 0x2f3c65089a28767 0xeec1da85f0919b 0x2e44323899c9723 0x291c400863f143e)) (q (w 0x2f4c5f5859f09d2 0x26ac661893f0d4e 0x146439a872912ea 0x26641dc89a1076e) (w 0x256c5e789a30d7a 0x31ca1d9c8cd0766 0xe1c376895b8daa 0x25d44d58bd306be)))) (q (q (q (w 0x26644d087350e52 0x26544668bcf1346 0x44455843b38766 0x5ae1ee816a919b) (w 0x269a558c4bb0a09 0x1cbc4ba89ab0efa 0xecc4d087350e52 0x268616f831a8efb)) (q (w 0x1ca43be86d71355 0x2f3e4cc8b918766 0x12ca5f5c6dd063d 0x186c4d14ca1851a) (w 0x2a044774bcf979e 0x26ac2d4811d046a 0x17c42b58c3691df 0x1bb43578c19186f))) (q (q (w 0x334c4c88b61134e 0xecc36883bb076a 0x1e52661c8250fe6 0x24fc3728d0385ca) (w 0x18fc10c8af70e02 0x17dc2b580d9134e 0x30642668b610be2 0xee466989910d5e)) (q (w 0xecc36883bb076a 0x330c4d58afb1002 0xee41db87f3104a 0x23bc305493f8d8a) (w 0x20c457d84e909de 0xee41db893f1452 0xeee36283b30776 0xeec28b8625131d)))))) (q (q (q (q (q (w 0xeec30a899e8777 0x2f3c4ce8b911346 0x23be1c683148777 0x26541d986dd0ef9) (w 0x1b74371477d8776 0x1df44d185410766 0xeee4cc83bb132a 0xbe23bec2470635)) (q (w 0xcc0c3493f8222 0x134569402b8056 0x174a4c7c6dd0096 0x1b745ab4995886e) (w 0x8ac07f82f8933b 0x1b5c1ce831e933f 0x2b4e51f830a9357 0x2c003800d0fa1))) (q (q (w 0x101431d47d19392 0x18ee36c85030a0a 0xc5a15cc2af0571 0x1b6461e49c98db6) (w 0x232c1b3893c95ef 0x232a5abc0eb01e2 0xa3411d4b6186ce 0xc225c8c6070c16)) (q (w 0x1d1a339c6790ce6 0x1fb25e7c0e501f2 0x22ec003800b001a 0x12e408287488fdb) (w 0x32ae1cb8caa987b 0x330e19886a70dc1 0x1b24682ca3f0611 0x341e5148a2d025e)))) (q (q (q (w 0x1c04141834104d5 0x342e0ec8b729a13 0x9e018802704b5 0x3252423c84705d9) (w 0x62a64ac6d50976 0x2e52686c07d0a8a 0x1b5c5bf84450d32 0xc2c02284ee888b)) (q (w 0x219442c87b71452 0x2c145e84b95827a 0x1b24522813b0f6a 0x5bc02186e097a3) (w 0x1ffe25487fe9a1f 0xfbc5e18a7b09d5 0x241631389049a23 0x141a649c3891925))) (q (q (w 0x45c24a4d1382a2 0x345639a890a892b 0x5d268bc10d0b15 0xe2456540438086) (w 0x14262a285089a33 0x243a68dc59f09d9 0x20d43044d1d8e5e 0x1a7417c4d1f8f66)) (q (w 0x196c3698b469a43 0x243c1ad8d149a47 0x1c7a68ac905122a 0x2c4a692c6530b3e) (w 0x347448b4b138af6 0x345648289151a2a 0x2e2a693c1eb02e9 0x2e2e1ab8aef070e))))) (q (q (q (q (w 0x2452694c38d097d 0x5346734d1d9a3a 0xf761ee84de99cf 0x340268ec9051a39) (w 0xb7418b4d2b8a26 0x34be42d86e09a5b 0x6140c1807d0a95 0x1b8428c890e80fb)) (q (w 0x24543538abd10b6 0xbac68a8907120a 0x241448a86a70426 0x84e10b8d15120e) (w 0x242c3948cc11231 0x242448789130e6a 0x241448a8213064a 0x34544838d1d122e))) (q (q (w 0x1aec30a89148427 0x84e10986c51222 0x2d1a10bc0d910e9 0xd7c5e983870cbe) (w 0x84c48686d51226 0x1ca439a89191216 0x243c48b8905122a 0x21d608787ee8427)) (q (w 0x22a2109cd1d0425 0x73465443bb8776 0x22a666f83ba839b 0x33c20b5c53702d5) (w 0x163c40a49058d76 0x241e2938aa8902b 0x21aa42bc6c910ad 0xc9c643486b8dda)))) (q (q (q (w 0x242e0f18c8a9213 0x217a486c5311875 0x14443ff485f8d92 0x243e3598ad88fff) (w 0x3132488c111132d 0x1abc41349138dae 0x24563558c22904f 0x326248bc5371895)) (q (w 0x1b142a649198d76 0x111610384448a9b 0x26a24cbc6c91729 0x1b1c17f49a981ea) (w 0x5a628f816885ff 0x2b4a038c6d700e1 0x10f42ea4aa98d92 0xb6c4cf45d18ba2))) (q (q (w 0x267e25c8c5e8bab 0x24523ffc6af0ffd 0x144c48c49158b0a 0x6ce0bd81b29233) (w 0x2b4e2b685790861 0x2b6610980e71819 0x133238ac00d0e29 0x243c42d4b959a06)) (q (w 0x21b2606ccc30662 0x308e3538cc30662 0x14441e58afd098d 0x84c1eb4afd8952) (w 0x30ee313891e87af 0x1a4c43e81b1127d 0x151c08886e30d22 0x28b45148aa88363))))))) (q (q (q (q (q (q (w 0x12c409184ee9553 0x312e36283ef0a3e 0x1ac41778ccd0bed 0x307636b8c1c989b) (w 0x28ee0b78a3b1439 0x118401a85ff07cd 0x21f6088887d0bff 0xa4426806f0781)) (q (w 0x1b144fd484d8d3a 0xfbc3034c5f8d76 0x5c2645c5e9190f 0x27d264cc32b025e) (w 0x1a7a654c9e10e52 0x33363768cc18dae 0x25c45088af51201 0x1f9a66fc955117e))) (q (q (w 0x2842678c14f028a 0xfd45764d038e5e 0x84c3e584e90246 0x1d5c40985ba8f97) (w 0x1b141f784ee95db 0x31c608b8c709a2b 0x347636a84bb0a15 0x34c609a82d30615)) (q (w 0x84c39c876b01f5 0x2bbc1c38be681f7 0x2e6c482476b86ae 0x17424bbc9771737) (w 0x3442699c2010e36 0x60c0c5811d0a1a 0x34ce2cf89d11a66 0x444466853b19f9)))) (q (q (q (w 0x23dc10083b09a6b 0x1c8c41a89ed09e6 0x274469983ef1786 0xa7c14d89e31a6a) (w 0xae412d82350486 0x27844b289b315de 0x1a64349807513ce 0xd641ad82d905ae)) (q (w 0x1a7428481110452 0x90c67e4d33892a 0x110c0b2825b15de 0x61c3f78201075e) (w 0x1d4001818b1426 0xd641ad82d70d26 0x1a7428481110452 0x11a404a4cfd892a))) (q (q (w 0x277269ac4d3006e 0x13cc47c4b1b9636 0x20dc5e189f512ce 0xfbc20d8b210fb6) (w 0x26ec39389bc89e7 0x27f439389fe91f3 0x123458d88f909e6 0x90c14f871b0ce2)) (q (w 0x1c945fd44f3846a 0x10fc2218a030e36 0x13cc5778b7b0c72 0xf141f283e30ca2) (w 0xebc12d8d3509be 0x1d410582010756 0xd5c16b86990d26 0x444114835906b6))))) (q (q (q (q (w 0x143424a869d0a12 0x282a279c5470a76 0xe145038a030e4a 0xa7c12d45098726) (w 0x23e631c8aef0572 0xb5c0b28509097d 0x60c1ab835b092a 0x151c30f8d3309e6)) (q (w 0xc03a8cfd0a76 0x167426f44f38222 0x10d422083bd0a13 0x33f61f384de9637) (w 0x277a699c72f1405 0x240a69ac5af0b52 0x23d669a88f50b4e 0x34d635b86bd12e5))) (q (q (w 0x2e2c69bc727141d 0x34e61ad8a03141a 0x2e2c69dc7291421 0x34e43978d3d940e) (w 0x34e60bd835b0a8e 0x9045778d3316f5 0x1bc0c183af04b6 0x8ac17c869d1636)) (q (w 0x151c27981110baa 0x34ce69c835906b6 0x10fc31b84a50ce1 0x96c1208aef0872) (w 0x60c47c820b075e 0x1a7416d8b1b00de 0x1514279811105f2 0x23e61ac834b06b6)))) (q (q (q (w 0x21340c183ab0e35 0x1c9434884b91416 0x280c1f3859d09be 0x18e421c8443140e) (w 0x151c2a281110c7a 0x34ea69fc35906b6 0x35061ad8d3b8e5e 0x35066a08d371419)) (q (w 0x101a6a1c35b0e36 0xa9402d860f0906 0x1a5c1e082411a86 0x101c02d460f8d22) (w 0x33f2203c2a50cc2 0x350e2e784370ac2 0x2a46a1871f1a81 0x9041ad8407054e))) (q (q (w 0x15143078b1b0c2e 0xd641ad85470a76 0x13cc69f82b915de 0x80469988f90696) (w 0x44469c81830756 0x10dc2b18cfc8153 0x183e25c8c3d034a 0x4440c182010152)) (q (w 0xd641a5854509e6 0x2c6a054cd331a72 0x1422426c111109a 0x1af44b1450987ce) (w 0x2f343074cfd8d76 0x2a40c0806f109a 0x34cc47c8d3f0572 0xd6c1a583591a72)))))) (q (q (q (q (q (w 0x1514279811106ae 0x25bc36489da8153 0x10f4284484d99fa 0x29a427545098866) (w 0x33f62f489e294d3 0x1c7425b86650b9d 0x350a332c69f0e36 0x1a6c33245098a12)) (q (w 0xd6c60f85090d2e 0x1c7a60fcaef06b2 0x1a443698509080e 0x90439289ed183e) (w 0x23e430782f50fe2 0x14ec2a284f30222 0x2bbc1ac854713d2 0x279c1a5835b13d6))) (q (q (w 0x6040bd83ab0152 0x1426120825a880f 0x101c2ea822b0fe2 0xae457784f30302) (w 0x101e05489e70696 0xe1c307c72513d9 0x151c4f484070762 0xae41ad89eb06ae)) (q (w 0x101e05489e70696 0x8fc47cc17b0629 0xd5c5e64d338712 0x101c100834b0572) (w 0x267a054c0a913ce 0x109c68687f10baa 0x1dac4f644078222 0x1fbc4f485610e4a)))) (q (q (q (w 0x267c1ad862b13d6 0x2425c85d51222 0x101c10389e70222 0x298a213c4f30152) (w 0x279c57783ab075e 0x61c02a804f080e 0x1fc4054811100de 0x27aa2eac4f3084e)) (q (w 0x27b41ad876b8e4a 0x1a4443e45d58baa 0xebc12d8cd30c56 0x1542ea89e91223) (w 0x109c3f8806f030e 0x2a42798111080e 0x109e31483e6880f 0x1a6c25a86651a6d))) (q (q (w 0x18a443e86910d2e 0x24445018a0d04d6 0x9640c582010756 0xd6c1ab811104aa) (w 0x2a420382f50696 0xae4284826a8bab 0x1fbc58d844300de 0xbe4284c69d05b6)) (q (w 0xd6c1a583590baa 0x2a4279811106ae 0xd2c1ac85088bab 0x44417c835706b6) (w 0x2c6a284c0a909e6 0x307c50846658782 0x1a44394872f140e 0x13cc0a7862910fa))))) (q (q (q (q (w 0x17541ad82f5080e 0x62c1d582010456 0x4442848259030e 0x18a44cf42598152) (w 0xd6c1ac82590cca 0x13cc05485090456 0x7c446140a98222 0x79c4424259910e)) (q (w 0x2dd20f3c25903be 0x96636986110c72 0x15602a80590a05 0x101e09485b309d9) (w 0x1d1c279c7d307f1 0x5cc0b7803f01de 0x1332284c2131806 0x1d5c39e80ef07a6))) (q (q (w 0x48402283f90f9e 0x217c28481b9060a 0x1edc3bb8a871452 0x219442d88590b66) (w 0x1a94254890512ee 0xf4e109832b0252 0x142609481e302e5 0x2dba04dc2130135)) (q (w 0x84c5d645d58426 0x195e10986568c23 0x1ce2332c213119d 0x84c000469b8426) (w 0x1ce6109873c8003 0x1d1a39ec21317d1 0x84c39f47478426 0x1d1610987448e7f)))) (q (q (q (w 0x1e4a3cbc2130f2d 0x84c13047938426 0x1f3e109894084c3 0x4fa43ec2131849) (w 0x84c552413f8426 0x1e661098798910f 0x323a467c21317e9 0x84c3d649118426)) (q (w 0x211e10988468f5b 0x173a109c213179d 0x14ec4ed49418ac2 0x151c458499f917a) (w 0x8524cfc99f0a72 0x174a552c7450f22 0x1d143cb4b1b8ac2 0x1d143c8823a96df))) (q (q (w 0x2112064c0c90082 0x126444c423b8e7e 0x1a6c3ac4b759376 0x1b2c575475980d2) (w 0x26940378188975b 0x27fa5e6cb3710aa 0x28ea5e7c6cb0d9a 0x1fc25f4c6c9025e)) (q (w 0x279c00680070016 0x307e3a3843097eb 0x309624783eb0835 0x20c418586870c11) (w 0x323e43288590f6e 0x3402686c7291165 0x14ac4924d018d7a 0x1ae44ff4d39924e)))))))) (q (q (q (q (q (q (q (w 0x35066118d3f8d6e 0x28724cec1511339 0x102c2814d438a2a 0x4a451d463b8c76) (w 0x99c1b54a3b83c6 0x16843f24d4584c6 0x8fc5844d478b4a 0x1c8a584c31510de)) (q (w 0x1acc63d4d49872e 0x35361e38c1e9a97 0xc223bec6db0ef9 0xb2c3648323025e) (w 0x354616189329a9f 0x216c3a98a8715f1 0x1cbc5fa4af990ca 0x280c221843f0872))) (q (q (w 0x1f943e483f89aa7 0x355e07881709aab 0x1b3c66d84b519f5 0x33ee365871a99b7) (w 0x21c618b88710631 0x342a6acc70f0609 0x237a6adc7ab0eea 0x2dea6aecc2301d2)) (q (w 0xfbc20d426984d2 0x358607482e89abf 0x2aa26b1c6d30e35 0x1d1c2794d65825e) (w 0x359e3948a0a89e7 0x35a6185868910bd 0x61a6b5c13509d9 0x6226b6c1450202)))) (q (q (q (w 0x3441df4d6f82a2 0x161c3f240338066 0x34639f80fb0aea 0x217a07dc7351405) (w 0x21943db812f180e 0x279a2bac8591452 0x35c64c38c078e6a 0x137a6b9c11d1a1d)) (q (w 0xdd44434ba19742 0x2c1e1f78b069aeb 0x2e661fb813d1731 0x35466a88735130d) (w 0x24cc6a886271405 0x54418a4d5193ce 0x337602c8cdc9aef 0x2c1e5148831160d))) (q (q (w 0x1e962f887a50835 0x6126bcc6271265 0x1ac0c44d7b8216 0x3641e28b9280d7) (w 0x35f6029840a9727 0x35726bfc6171265 0x35766bc8a0306c2 0x5bc36b838d172d)) (q (w 0xb2c0f780e912da 0xd846ae88df0592 0x1ddc1988a0713ce 0x9a44a88cc310ca) (w 0x35e450189b70a6a 0x237c6bc8d5291bf 0x35fc4fc86b90c52 0x2cf246fcd791406))))) (q (q (q (q (w 0x27e631c863d0dae 0x280c6b388df1265 0x22ec4c389e71af2 0x17dc11085f09177) (w 0xf2c2b98c508443 0x280c60388ba91bf 0x3c460648bb9af2 0x48c0968746940f)) (q (w 0x2e5e36a871a967b 0x173a603c6390c7a 0x18f438d8c67073a 0x1b5c221843f0c72) (w 0xf2420d463d9416 0xfc01e8d68981b 0x1143a34c51825e 0x354e19c819498cf))) (q (q (w 0x23f26aec38b0761 0xc941b88393148a 0x280a47ecd791406 0x359e4f38d791ace) (w 0x359c38184e30c79 0x4ec51f88568c7b 0x35c45014d698b52 0x1cbc1344d719af2)) (q (w 0x279c4a88d7104d3 0x3ea6bfcd791406 0x1c7a07dc9e71af2 0x10fc31c84d10b9e) (w 0x23f445d8d510886 0x359c27180fb130e 0x25b468088650f6e 0x14646bf86a70c7a)))) (q (q (q (w 0x3ee6bc8a0313ce 0x1822221c2391731 0x61a304c28b051e 0x27e4505463d821e) (w 0x279c6bc8a030e52 0x1ca46038a0a91fb 0xdc44f38d791406 0x32f207dc0fb13b2)) (q (w 0x1d412d49878a7e 0x35e41348a0293b3 0x96a134cd7113ce 0x2bfc17582350432) (w 0x340443287b70ea6 0x26dc252852f00f2 0x1af419282cb0c52 0x24cc47e896d0ce2))) (q (q (w 0x3ec13489510d4e 0x10fc21c86391ae2 0x35e45018d510c6e 0x35ea07dc9e71176) (w 0xf2c5414269840e 0x352c3448b0c8873 0x1cfa21fc753150e 0x4a4687463781f2)) (q (w 0x13ba31cc6bb03c6 0x22ee59e874707ee 0x21061e88841098d 0x18d412f823d109d) (w 0x1f2c1fa8c26847b 0x439f823d0fca 0x8f64188a290952 0x97e3b3880f0b19)))))) (q (q (q (q (q (w 0x2cf441488110b19 0x216451484ef09d2 0x132c266844f076a 0x203e42d8a870952) (w 0x23f632d86d315d5 0xfe2217c42f0b19 0x1d1c3e9843111be 0x24ce1ad8b608fa7)) (q (w 0x203c40584730e99 0x133422788290b1a 0x216c54384a90996 0x343c59e8ad28b1b) (w 0x132c35d85d90b4a 0x2a1c25485130d4a 0x32da3a6c90510b6 0x13341ea823d0ae6))) (q (q (w 0x248417184a90996 0x24bc2f4812d0246 0x239c1c5831d0db6 0x8f648e811d0252) (w 0x8f43fbc0eb0fed 0x1b6c49785e91082 0x4a4473838b063a 0x1aec3528977023a)) (q (w 0x86c48f85130952 0x216442d8a1f150e 0x8f648e8051120a 0x167c4958c211699) (w 0x247c271891d047a 0x354c3a5423d8436 0x48416981eb03c2 0x1dec3ae874700d2)))) (q (q (q (w 0xf2c1ea8c510862 0x28cc64c8829089e 0x11cc35284cb099a 0x350c28984a910be) (w 0x1fdc169c6bb025e 0x1ddc5438a29047a 0x216c42c88630f6e 0x14448f890510ca)) (q (w 0x8f610d89211262 0xf5a18ec35b12e1 0x24aa36dc019082a 0x4b436d817503ee) (w 0x1aec4bb84e90246 0x21943bb8921047a 0x133422788591452 0x12a428986a50996))) (q (q (w 0x144482885b150e 0x6420a87cc847b 0x1f36277817108e6 0x1d342ec801902e9) (w 0x133426588650eee 0x241442d8a870952 0x24ac2ecc6a50a26 0x1444988921047a)) (q (w 0x350c41487cc847b 0x12a426584cd089e 0x23145af8cb68e9b 0x12a411e891f06b2) (w 0x241442d8a870a26 0x86c48f423d80a2 0x8f407588c506b2 0x8f61ae8be28437))))) (q (q (q (q (w 0x2cf41eb83eb0861 0x1f361db812d0246 0x16323fbc21d05d1 0x7ac16785e90dce) (w 0xfc034874707f2 0x1f2427781711a1e 0x10c43f2875d167a 0x21943bb86bb0b6a)) (q (w 0x132c22788591452 0x13341e583d51052 0x216c54384a901e2 0xfe63528513120a) (w 0xe2c3948d231271 0x1f2c4978735123e 0x15b4266844f07aa 0x24dc42c8a290d76))) (q (q (w 0x144c35284cb0af6 0x241442d8a870952 0x239c097891d025a 0x24ac2ec89770252) (w 0x2484498891b01e2 0x5d22c6c21b00a2 0x4b42c686db0bca 0x17644bb84e90246)) (q (w 0x132c266844f1256 0x246c490893101e2 0x21643bb8a871452 0x144482886510b6) (w 0x12a435d86a50436 0xa3c5df41238a26 0x255c532894a8437 0xfac60f458d92aa)))) (q (q (q (w 0x2d844c546db879a 0x29941b388d88dcf 0x228c1ad88be8ebb 0x202e1c683188f93) (w 0x203e5088bc712e1 0xc641c1838904d5 0x18cc427482981f6 0x1b9c49e46338c6a)) (q (w 0x1b9e36b880a8c6b 0xe5a4a8c0fb1955 0x15cc3f2439781f6 0x10ac21745738b0a) (w 0x25b61ad89ea885f 0x29944c049b79292 0xb3c17649e79316 0x2b4c10984cd0db6))) (q (q (w 0xfac254856d0af2 0xfae1b088c6859f 0x23944b98207171d 0x1b6a4fcc0fb1182) (w 0x23da36dc3c707e2 0x2782501c965183a 0x16a44804a0b94ca 0x280e50189ec9507)) (q (w 0x2d8636b838d17e5 0x23b25ccc9671302 0x1d2a603c959183a 0x196c6b1474b826a) (w 0x1b5c1c6871c984f 0x32de0a687f09957 0x27aa19dc33b0359 0x16942da85b71406))))))) (q (q (q (q (q (q (w 0x2d8449e4cbd8b3e 0x23b26a1c9571276 0x2bd6453898d15ea 0xe1a3b6c1350ed9) (w 0x3ec135438781f6 0xe1607d838484d7 0x2c92125c0fb0495 0x3ec5804b2581f6)) (q (w 0xd4607d83509603 0x2dfa577c0fb15dd 0x3ec5c64b7f81f6 0x29be07d8a6e971b) (w 0x2bc25e9c0fb17a5 0x3ec5d84af181f6 0xe5607d83949763 0xe8a5ddc0fb1775))) (q (q (w 0x3ec5b143a381f6 0x21be07d886e96c7 0xaf2003c0fb000d 0x3ec00542bd81f6) (w 0x3607d800c8017 0x3182489c0fb1225 0x3ec5e44c6181f6 0x315607d8c549793)) (q (w 0x1ad20e5c0fb0395 0x3ec60846b581f6 0x2e2e07d8b8a9823 0x32c265ac0fb1969) (w 0x3ec5c74cb181f6 0x311e07d8c46971f 0x58a038c0fb00e1 0x3ec222416381f6)))) (q (q (q (w 0x342607d8d08888b 0x1c5215cc0fb0571 0x3ec6a4471581f6 0x3ee07d8b089a93) (w 0x2a5e47682d7152d 0x2562584c143196d 0x299c4594af595ea 0x359e61089649aa3)) (q (w 0x20226b8c20711ad 0x359c4f64809800e 0x35e64a48d6792fe 0xbe26bdc0c31a91) (w 0x259446b82d70212 0x22da6bfc8b31292 0x22de460889f14de 0x25524dbc9b712fd))) (q (q (w 0x343f54d439a86 0x30c5784d81800e 0x1b5c3768bc11a92 0x25944f68d4985ae) (w 0x361632d894c9b07 0x22826c3c00d0fc5 0x1cbc45f41238246 0xf4445d84309b13)) (q (w 0x132c2638c1901be 0x1aec35284a9192e 0x30844b848bb8a26 0x221260cc72f188a) (w 0x7ee0fd820303fa 0x30622efc5df02e5 0x2bba6c5cd030b3e 0xfc2ef4d8d8cbe))))) (q (q (q (q (w 0x22ec42f83d11aaa 0x2a1c51483a9098e 0x219442d88590eee 0x3624195812f120a) (w 0x16846c582fb0766 0x144c35284a90b4a 0x177c2cf8d668bbf 0x362e1a582b89aab)) (q (w 0x35441c98d8f8762 0x364645388c1113e 0x1eb43cb83010435 0x1d1416886fb0c86) (w 0xecc2f483f70f2a 0x86e439812f05f6 0xc140eb83711b1d 0x1f4c628804502e6))) (q (q (w 0xecc35d89eb0436 0x1ddc3db812f05f6 0x217c64b883110ca 0x132c06f88591452) (w 0x216c54384c707a2 0x1a94254832b120a 0x2bb42ac897f0a26 0x131c42f83d108e6)) (q (w 0x216c42c8a871452 0xecc6c8832b120a 0x12a42ef8d5505f6 0x177e09185130d4a) (w 0x28a41d488bb07a5 0x241442d8859150e 0x1aec2548a4f0656 0x22cc6b383d38a26)))) (q (q (q (w 0x16cc2db85a90b3e 0xcc42ec45df8bbe 0x190e39789a712aa 0x1eb6078872f12a9) (w 0x190e2ef8d890c86 0x32ac1d886f30571 0x23a23e9c8a51aa2 0x22ee0788b2902c6)) (q (w 0x2a1c42d8cc31291 0x30043e988bb0996 0x144c35d86a50952 0x86c6c247d38246) (w 0x2bb41c985590e3e 0xf44239895511d2 0x131c42f80f101be 0x28a44188c970996))) (q (q (w 0x216c42c87b7150e 0x22cc195890510ca 0x12a43e982fb0766 0x167c28986bb0d4a) (w 0x330a10dc6430bbe 0x229c321c0f11746 0x23023e9c6a5127a 0x22ee35289570c86)) (q (w 0x2522527c2af16fd 0x8d45df4ba381e2 0x196c3298b9f129a 0xe34655871f0d32) (w 0x20c442d8cc31276 0x2e8c26587f3150e 0x16dc2d988b307a6 0x1f4c45d821b0b52)))))) (q (q (q (q (q (w 0x1aec35284a90bbe 0x240210dc59f0a26 0x15c41e9c72f1972 0x35445c545df8436) (w 0x325e10d85df02ce 0x265e1658325132d 0x246c07b81631189 0x134447b4d5591ce)) (q (w 0x325c2cf8d550586 0x23a26aac21b0bbe 0x300425f4d679972 0x1aec3528d671a56) (w 0x216c6c2c90500a2 0x35446aa84cb150e 0x1a942548c970bbe 0x177e10d81670a26))) (q (q (w 0x325e239846f0835 0x177c6aacc4512fd 0x363e4cb82128bbf 0x28446c9c72f13d9) (w 0x26ca2efc5df1b2b 0x2a1c1d48d978c52 0x345430b89e29b33 0x366440086291366)) (q (w 0xb8c2548d790276 0xe1a6ccc5131256 0x362c1d88d9b86ae 0x11144cb891c9b3b) (w 0x2f5421888c50426 0x216c54389150996 0x14449b891b120a 0xeec28986a50952)))) (q (q (q (w 0xfdc4f1444582ce 0x13bc21887470c2e 0x6bc0de818f010a 0x26a43c28a29035a) (w 0x2f5444887fd0fe6 0x25246b8820b01ee 0x144c35d84a903ae 0x16dc2d481670776)) (q (w 0xd741c349158b66 0xb0c6cfc3b11353 0x3dc6d1c8d71b43 0x369e1c683b09b4b) (w 0x216c69582c312ca 0x25246d284cb150e 0x144c35d86a50952 0x36a652e8d149b4b))) (q (q (w 0x27ac2d489151b49 0x16cc2cf8d99088a 0x86c2ef85a90b6e 0x25fc2ef85a913da) (w 0x30a210dc5df0b52 0x111639788bf01d6 0x22fc2ec832b1831 0x167c222872f134e)) (q (w 0xd6446b44459a06 0x177e22288b301d6 0xb8c459832b1af1 0x306611f8aee922b) (w 0x2a1c42d89151209 0x12a422285df0996 0x11162cf85130d4a 0x22cc2efc7ad1b11))))) (q (q (q (q (w 0x2c40447ad888a 0x2e8c3d64809801a 0x22d22efc4450bbe 0x252a3d6c1230c3e) (w 0x216c3d68cc30c3e 0x11142ef84cb150e 0x1aec35284a90246 0x24aa222c21b0a26)) (q (w 0x16a449545df8e5e 0x23142cf816311ce 0x24da48ac91b01ee 0x3dc6b845df8bbe) (w 0xf4a681c9491297 0x187c4f043d38b52 0x369630f89669b33 0x177c6ca83d31b31))) (q (q (w 0x86e6aa821b088a 0xf4e36b839717c5 0x2a140ff80af03a5 0x1b5c6738149073a) (w 0x10ac21685ba815f 0xcac1ad8d4283ff 0x177e37a87c9088b 0x330c5f1cd2b1149)) (q (w 0x2a1c42d89050bbe 0x3c445945df8996 0x35561ad88ba9a87 0x227c07b81631139) (w 0x16a42cf86f50f92 0x3c41ad83ea82c7 0x12a42ef816301d6 0x32ac28986bb0d4a)))) (q (q (q (w 0x58e2cf821b0dda 0x177e459835b1745 0x1aec3528be30f91 0x2f8c661844497c7) (w 0x132c543885b120a 0x1bb465581630bbe 0x144c35d86a50952 0x355410d86f50b3e)) (q (w 0x86c28986bb0952 0x13441a782b882c7 0x23aa2efc8e9088b 0x2f8e6c28d2b0402) (w 0x3556003800d0f81 0xe1c6c2c2b90761 0x340c6ccc35f069e 0x34ac4b24dab86b6))) (q (q (w 0x2a1c42d835b1292 0x36ae4958dab0996 0x2a1c265835b1229 0x12a4028890510b6) (w 0x2a8a48ac5130d4a 0x36b66cc8aa38402 0x2c34543885b17c5 0x24541ad85df1b5a)) (q (w 0x1aec35284a90b52 0x1bb465581630a26 0x32ac6d5859f0436 0x1aec35284a90dda) (w 0x58c10d859f0a26 0x122b 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(17,124521868339641412000743429),(18,515044718053547161499015979150),(19,792726454291046533),(21,972885831676248197),(25,896324638145159302),(32,13208400238163494363143),(33,113944505377854945593819144),(35,130868802688602808906743815),(40,1376313),(42,999917878961823879),(53,7969714099905612619911),(56,1148539963052540076),(62,614082944839078682571887001748),(77,389300641935207681905832873525591345864708),(84,959372835650085017),(87,631416522170802079404072837268),(95,7047444454062500708488),(97,1108016912255041711),(100,487303957633052552561768236385245218381828),(102,130869245464505973024653331),(104,144295177574126863061208438789530416365572),(125,9408695262137929769110),(144,93696104730989123407650835),(145,756688308402839637),(159,212945636025492529259076435972),(177,32070708636568314304805593292972138560),(178,963870386419851397),(180,1062180966673711016581578301465),(181,1031445275377049801),(205,9408830389920510238877),(206,9224371956933029240979),(216,1121513417351692441),(217,37056632180424777868648959363538632844),(229,1148557009710751925),(230,122607224676495),(243,711654512695975969),(253,725166955476254736),(255,12913288357932668919838),(265,15089819494550180372486),(266,1324114368627269638),(267,972894631593811989),(269,5111479217584038043642688837427264),(272,881501563836122166201543983108),(273,1315106069726666756),(280,2353014560200310512591923113656340),(285,1652857348336697348),(286,9408947485158948716701),(292,139101174300724),(293,1040435979809554582),(300,77077544414117043620905126),(303,2515281263158786803703400460992540),(304,1806001728584532012),(308,7969952812676565639318),(309,12483674284),(323,13208400238163695902767),(324,2454463750953698923570775552622628),(328,74357129233564152391721113),(329,130870278536229392593764366),(330,869295345141809302),(332,255046176716743414041964478484),(334,113260906135695),(348,106115355779241),(350,106115355779217),(351,19608465930102068645621777045601361942),(359,2084424419136878323623521711053612798311774277058452430854),(361,2630018293968935261291329570106953346507667368187053416468),(362,15052948535398095282194),(372,1387139475112755220),(376,2576153250166027710283027342082068),(377,9150274193224595308596),(383,1022569605757963434225983496247),(386,11437260579666835849238),(387,93695551342177711003418671),(390,6715326459403781218327),(392,1148557009912316094),(394,104465886920854),(398,869294795788353590),(413,85837127659288651670724628),(415,15643388447749059264538),(422,8458014898232611803967973937848373),(424,12148129949),(433,2531609),(439,138550546129052),(450,106115691282591),(451,140200686117036),(458,76775866208404963610247316),(459,140200551833772),(464,631425893670432554441829171358),(465,1148518522441531542),(468,102762421323925919114084425),(473,1491011),(477,548888),(478,108311694327940),(479,109411205955716),(480,116008275722372),(481,124804368744580),(489,140202632208556),(491,247610980104290664207699984388),(494,8449599694789079015572),(499,1026932878649892996),(501,1139516820676837404),(508,1416262034386604008937141259436601457500397593),(510,8523368657784919367830),(515,846786653540582525608260788249),(516,963883583378350214),(517,1035941177416278150),(518,1035945575462789254),(520,103366958029716727928528918),(531,1026932878448337028),(535,12839492374438441771036),(536,15053020595190753755202),(538,112709740839044),(540,107598678045237394344058916),(541,113809252466820),(543,1072182108116898856953969025053),(544,120406322233476),(545,886468435639804848163634208775),(546,9408978994411810840729),(556,126035128835749417312296977),(560,972894631594926228),(562,887303695062114436),(568,13208400238163494838351),(574,140201759989950),(576,9076770979996205965462),(586,959366238378991749),(589,24483625863555102776827908),(597,102762974748767778006278212),(601,1648386740299874350),(607,106115624149152),(612,12544200349672429617172),(615,940872212773703600151911235604),(616,1148524019664019609),(629,12617996333166656798742),(632,10367493556174091501590),(633,252563344724350999821138575364),(634,77078208505924642261098677),(641,999917878962077846),(644,693273021577870709375000322056),(670,16711868617),(673,977347095474798616),(678,124825649622825824359596054),(682,106389051204313616998465563),(685,7969952819276588228756),(687,126035018123768025208995866),(696,138549740380257),(697,119688268305299409180672066),(698,7646760601025529179849719768604697),(704,136903493222486),(709,824258248953725061),(710,8117378109642684268596),(721,2353026939601072314788595049725972),(725,16711483494),(736,9150589481488032718968),(739,7969961827575153287318),(742,138549740183617),(744,139652943757470),(746,2150128559605231334346751075393563),(748,20106723611853922474430952050136391700),(749,102762421323924269040902169),(751,631425891714888518797667762206),(757,15436906723),(764,13134604253569554685988),(767,65289853518031261835501716),(772,13208400238163494690863),(775,139646366326880),(776,386578382959305069783817477890380000296977),(791,1603345246199783492),(793,15237542093418975084594),(794,864759302471450652),(795,119989023840511190087385094),(796,2454458790730544387276825493184532),(797,549710667369995835210221011076),(798,7969952790685863182469),(801,2454463750953366837139804179046425),(802,1639378441399271468),(808,1135037413527748780),(811,314470321470415540720478142508),(812,1387155418165714969),(818,484581366350121286672230124211884259655716),(819,1144045712428294318),(825,11437508280944943357974),(830,102763085514801162939441172),(832,9076770979996407218326),(837,129359564235807841105625138),(845,1751936540138848260),(858,1148557009710751934),(877,2150158273491421285300415744196626),(883,1148524020133937302),(885,14905536733288342437946),(894,139104060407987),(906,981897982156251301),(911,140203706269886),(912,8486322015906839584791),(924,1769950938648330244),(925,102762421346446116274118676),(926,262468981064678267941168398340),(927,1787965337157812228),(928,314471832406338143370275766292),(929,126033025614159698469126149),(930,1823994134176776196),(931,1842008532686258180),(932,7748447747163028619411),(933,1062178850868946647605405974547),(934,2096708343687157076980366556645598685327418915267044098068),(935,15384998937023700566036),(936,3514653),(937,3547445),(938,124825944559043676800860182),(939,14499618272979467206722),(940,21763099804354644795244548),(941,3252489),(942,9408979009256022638620),(944,767558489734897463723427094553),(945,3350799),(946,3481873),(947,14794766178158820032578),(948,14942340130748496445506),(949,138546988916832),(950,93696104843582412694151187),(954,3514649),(955,3547417),(957,3350811),(958,1040432131183288470),(959,3416349),(961,9371635122109512581172),(962,3547421),(963,3514655),(964,3547423),(965,3219749),(967,3252519),(969,1783483730447679532),(970,126035018231867610875183154),(971,1819512527466643500),(972,37480722140567033904218156),(973,130568490055422470280331314),(976,14757962780698666025018),(978,2353026939601072314785845666693188),(979,3449141),(982,5608355188944036077592),(983,10367592617771425742868),(987,3547447),(989,14499708363666732302394),(990,3187007),(992,92368775725188),(995,3547457),(996,869278299288141848),(997,2096542207671053905721006649448592403062715895584928088068),(998,17614299407966004495187798652459606020),(999,65969876167093161339265914265216925700),(1000,981901280825409620),(1001,31905123108936984553012606999217193024),(1004,3449161),(1005,3481929),(1006,2941257),(1008,864771401797632064),(1009,1134987379439861884),(1010,14610298737421724516418),(1011,1143994578694602878),(1012,963850593599782998),(1013,819735405523927094),(1014,981897982155882520),(1015,76170370389032406965518484),(1016,80273342496864),(1018,2941269),(1019,11363649243757330931732),(1021,3514709),(1023,31133566489239492302766102),(1026,2089306092920198438527284512342038),(1028,981897982156111924),(1029,9408947469215358926998),(1031,76169447894168094276288566),(1034,1139531116745236680),(1039,3514721),(1040,7084373967159050666048),(1043,126034501646459158531842116),(1044,9076667379610442629270),(1045,3481957),(1048,3383655),(1050,3481959),(1053,37480722203628425615786028),(1056,7221379653189284182040435957055565),(1059,419247152002633911266214393359402937663492),(1062,136353804632183),(1063,124826092412252981700476978),(1064,1117012568181407864),(1065,887309742174822532),(1066,9150409303414520447096),(1067,93694961046367352297766943),(1070,3449209),(1071,103366404595866019574505497),(1072,36573991003988746660413476),(1075,103669742742809814099181590),(1076,93696437038111870624899103),(1077,9408969986663605567636),(1078,13909367479923659653140),(1079,1148518522240204950),(1080,74357424264358147099312296),(1081,3416445),(1082,623987674226953477861527462021),(1083,139101174300700),(1084,3088695),(1085,3383679),(1086,462803294968600701273900144005811613515780),(1091,262470492037476332793191841836),(1108,1531272257522393141),(1109,1148555360443285599),(1115,67101729353189694720163864),(1117,42206640076271593836089190234651795538),(1126,990910129817165977),(1127,14647012062339038109700),(1135,841837009926021082789779775561),(1143,1148524020133838998),(1146,1144031963700273247),(1148,8006742712535601127577),(1150,140204712976606),(1154,1693419986183954488),(1155,29319587378422851043532808),(1156,93696104744499372198453273),(1157,86441664383096057816621070),(1158,12101501001654058819601),(1159,126033763704625419824570388),(1160,28317776302989068642133190450579977017154502541316),(1161,1148557008100057269),(1162,42373057182695162038297479847447535680),(1163,77078171553884201188122744),(1164,36573474445607390108893204),(1169,819754096348635193),(1177,139100368142364),(1183,959366238378950809),(1184,1004424227301474462),(1189,58336611337101117405700117),(1192,1148557009173799084),(1197,1148555358362910895),(1198,1144052852139696193),(1206,106115019800672),(1211,4464535452037144838166),(1219,7933005268139210096788),(1223,7969961814377993674887),(1225,138553766912117),(1226,1144036914724708510),(1227,933443362874238885030605004807),(1229,125356406153333),(1230,8191327264458348617881),(1231,977398225181523992),(1232,1107986124788383891),(1234,1116972980930379896),(1236,140200686117021),(1237,9408663734191356371094),(1238,7221082576900328431832662411092066),(1243,68176163897396),(1252,1040435979809603750),(1260,6494015113553259995269),(1267,9408830375071331418176),(1276,9371815253445391384600),(1281,9335052369689984811038),(1283,36574359871307429005664281),(1285,1148557007965159520),(1289,990910679573217413),(1290,954873080286290009),(1291,103366958043230825345597513),(1292,103366958043227526810714191),(1293,117661972242521),(1294,103367511432038939215175702),(1295,3416421),(1296,1906764406486890619787100750528520),(1297,12618009843414641926169),(1298,11363739315200122454036),(1299,9408812373322977894598),(1300,3383639),(1301,2810185),(1302,3383607),(1303,19607897943394122334570776875350802452),(1304,314463369482712331315556114457),(1305,693272719272588296476533399572),(1306,140203706269907),(1307,136905774923902),(1308,837756402579759253),(1309,19608019702233996569393809042360705044),(1310,84931392682915844300881942),(1311,12617996333166656643094),(1312,9335115471769868869780),(1313,93696104730989123407880214),(1314,93694961032856553415680031),(1315,140204713017564),(1316,287233222348656069942127542292),(1317,9408839395470833500310),(1318,1148536116774953113),(1319,106114751733917),(1320,93091568007182266614915097),(1321,11363568183911840456729),(1322,7969862721992052097160),(1323,13208400242012121243718),(1324,977365239832674376),(1325,8117540287063797440665),(1326,2810197),(1327,2352987311010934225596850825756684),(1328,11400380605616900931616),(1329,9408695258289840373902),(1330,140204712960220),(1331,869283249036984350),(1332,13023824702788266934294),(1333,103669669072943054303297556),(1334,36573474423088291454156820),(1335,1148544913472061599),(1336,977365238222061640),(1337,977365238222078024),(1338,13489864800),(1339,8053850184),(1340,623997346740324037168890609694),(1341,2941271),(1342,1148557008704118967),(1343,58336500535054879513034782),(1344,1148518521434792086),(1345,9297870650066969813079),(1346,1148518522240098454),(1347,3416405),(1348,103064505213886385210654752),(1349,17115859209289541455071325853751853129),(1350,124522938512046053061689376),(1351,105559827742784),(1352,8006751703236677795904),(1353,103367843513964111937658905),(1354,968378385771675798),(1355,475424290120230358746497728542),(1356,2793757),(1357,2352987320683521518249789710565388),(1358,2454411750822624829774249354067988),(1359,1139528917520589001),(1360,8006706667240404090934),(1361,869283249036443676),(1362,30830043577577798159613956),(1363,140204713042113),(1364,1022566885453503851782761398294),(1365,16711876791),(1366,968384434159108228),(1367,3088693),(1368,9076798003793396162710),(1369,1148522370866495638),(1370,855784545856962695),(1371,139654620700759),(1372,756691604655759383),(1373,9335025395928627650708),(1374,3416373),(1375,99437395542479395497361416),(1376,2793781),(1377,1785062519713513864012229450694676),(1378,977365239832690760),(1379,37480722203628425615786021),(1380,2353009607533459006359851300585492),(1381,855784546259771542),(1382,725165861937872960),(1383,725165861937872926),(1384,3088725),(1385,123314344747336099095494722),(1386,9335052421375286984858),(1387,1107986124788383795),(1388,14942159953224739758086),(1389,17114800344),(1390,36572293687334791498874900),(1391,103367622126017478889357334),(1392,3121509),(1393,954855486489567305),(1394,7969714102104837128325),(1395,11363716812595349856276),(1396,16711483464),(1397,1148557009711120606),(1398,2555846082366163931527589801771038),(1399,12953493678),(1400,16980025518),(1401,11363716797751875772452),(1402,58035117630345624288477208),(1403,1040449725718405270),(1404,7646755650474334818982092440109076),(1405,103367843486943064869191750),(1406,287232617885746262628010369032),(1407,93696104730989123407880230),(1408,16979968157),(1409,9924825742699498405954),(1410,3514711),(1411,1022574139561868918658238586918),(1412,824242854582845536),(1413,9335160511064878760114),(1414,102762273731957281459183645),(1415,8412616123095850721344),(1416,103366625961301253502320695),(1417,841837009926003066741935742996),(1418,11474298200596664598550),(1419,9408970003708250800286),(1420,140204578291884),(1421,1144036915731349662),(1422,103669742715787666243502102),(1423,232759326963731764562383650841),(1424,3514697),(1425,1866199586675050582155596822396948),(1426,106114684543133),(1427,29319587378422851043532822),(1428,810733700538114069),(1429,93090424309049696622772249),(1430,1785050137593111554417577196421128),(1431,99437395542479395497345032),(1432,756683907134595081),(1433,105564391596129),(1434,864776896871931929),(1435,7969754636151019479173),(1436,215427259092119380839597580313),(1437,1785067471473744751977227037753366),(1438,15089828501747556081668),(1439,19275672138467955724196192034754838548),(1440,19275672138467955724088101795205906440),(1441,864791195288018969),(1442,93694961046367352297668639),(1443,1148557009711120574),(1444,139649251811393),(1445,1107989974219931699),(1446,1144031964371361887),(1447,9224480046622218576019),(1448,9297978755151536250903),(1449,1148524019664150688),(1450,130857722839121),(1451,9334917239159027605525),(1452,15200513477489243766852),(1453,972895731307806868),(1454,945894393560854486646461612094),(1455,102763306749625409193877524),(1456,1148557008100139191),(1457,869299193835159697),(1458,6715317451105014849557),(1459,841837009925958029095454613524),(1460,172880557991349938983517529779463591723016),(1461,62870636662092569238446216),(1462,58035006949893827085934615),(1463,262463237744553761983627837444),(1464,963857191877664901),(1465,693273020434118520415205924886),(1466,9298059812248247607377),(1467,9150553435095270719608),(1468,2393611563733162676467502080507924),(1469,106115020210300),(1470,272377941729657552404193001494),(1471,12953436317),(1472,102762421305909871135719444),(1473,9372081014208897974367),(1474,869295345209041056),(1475,2393596711172995733988151103373334),(1476,12654862791468833603592),(1477,140200686035104),(1478,869295345208918173),(1479,106115154313373),(1480,886453928529969478109955014662),(1481,972894623742074901),(1482,4650168178185767948605416452004964240816775205),(1483,1148555359906619582),(1484,77078356079876674463203382),(1485,1544801198480728120),(1486,13909268418326325411862),(1487,1148524020133937318),(1488,7221082576900328431832661941305380),(1489,810700715189280789),(1490,9408911461310067622054),(1491,12101951369863938777096),(1492,968391031027835033),(1493,1035950523265114246),(1494,1148557009912447198),(1495,12654997915952208199718),(1496,9408947485157673500831),(1497,108203214782563296289038374),(1498,693275741697858329887904022548),(1499,1148555360443285615),(1500,12544222866020157857817),(1501,140204712583349),(1502,1107986125795221654),(1503,13208400242012121243686),(1504,99517749108884),(1505,13208332683068834390054),(1506,13208413748962578186278),(1507,1148524020133961878),(1508,1148553160883183793),(1509,9150485846462082768921),(1510,5030572427117177516946135622762616),(1511,136905774579814),(1512,1906761930002459846718472539512863),(1513,16980123822),(1514,102763306749625409194074141),(1515,9150539889658148102169),(1516,1148553160883159219),(1517,7969952822021810364549),(1518,2352977417163207235220786267963412),(1519,846786653983331405525146026057),(1520,869295344537821334),(1522,9298185943824139460677),(1523,140202632265903),(1524,1906764406487444022121956890583060),(1525,7932955736241568268438),(1526,1866199586675050582155596822380552),(1527,8117540287063193264261),(1528,16711868629),(1529,1148557009710989502),(1530,119860593524832),(1531,9261373529272213880982),(1532,1148555360442638431),(1533,1144034165945630846),(1534,1148557007630352543),(1535,1148557008100319422),(1536,869299739899117598),(1537,693273021504043187489376247827),(1538,77078171589914098054824056),(1539,77078356052838581608562718),(1540,1148557007630377119),(1541,9408812373322977894601),(1542,99135643847063234497028166),(1543,981897982156210240),(1544,12953534641),(1545,76774722469722402436710526),(1546,990910129817329812),(1547,614083549412826601206813065336),(1548,869295345544536231),(1549,140203236507838),(1550,1148557008100057247),(1551,262470492037476332790507159556),(1552,1148539963723669685),(1553,36574359871289835611430932),(1554,99135496273114493245530180),(1555,140204511649982),(1556,106115019800604),(1557,2454463750953219119042885543182344),(1558,1148557007630295199),(1559,64986846921532349673291806),(1560,9298163434072474353694),(1561,13134604257418516668484),(1562,990910129817288852),(1563,881489781753175890966942031940),(1564,108312969494662),(1565,16711680064),(1566,959366236768223379),(1567,13208413752811003355174),(1568,968378385771700374),(1569,76170185763930494244798588),(1570,138551350992993),(1571,8043748802220925706372),(1572,981902380337037398),(1573,12618036865012607426579),(1574,250093509127236798688449036308),(1575,9076798001594171441302),(1576,56830784658962734433836142835762536455),(1577,9335169515514481582200),(1578,1148553159809441964),(1579,1148548761762930847),(1580,99135643847059385736036357),(1581,1117012568382709880),(1582,68916741670855888258367620),(1583,136354877857879),(1584,9408979010357816631455),(1585,2941239),(1586,9408947485157740609695),(1587,15089756444154457636868),(1588,140204511650014),(1589,138000857333908),(1590,125731864331660682236395552),(1591,15385107034410947723332),(1592,959376134184804486),(1593,1148555360443285679),(1594,140204712829133),(1595,7674633752569565028492),(1596,1148555360443162783),(1597,93091568137788305277599773),(1598,1121515618589900952),(1599,102763306749625409193877529),(1600,108203214751035350655295561),(1601,13134644785966536564809),(1602,1117002665260949529),(1603,108203214782563297027350601),(1604,1067478469435760772),(1605,108203214782563297228677193),(1606,767558491468895913001336619015),(1607,933442456991602956602330890262),(1608,1765480330611507246),(1609,9076667379610442653865),(1610,1148538315999994054),(1611,12101492002701879877700),(1612,693282995252875096854754394120),(1613,1076486768202145926),(1614,16711868569),(1615,16711483492),(1616,1648386740299874343),(1617,3088737),(1618,8523368657784919343254),(1619,9408965512751396282535),(1620,139653278539876),(1621,1148555358832697527),(1622,124829818654540477128917062),(1623,139105000005852),(1624,1148557006153900192),(1625,4990042280206309504225034221305990),(1626,139101174423712),(1627,6752197464743610450016),(1628,1148524019194257561),(1629,7969862721992052097172),(1630,558498586435379254),(1631,126034095759538893072277533),(1632,9408965501757622247602),(1633,13872496543861586698265),(1634,119857371906203),(1635,140201625632927),(1636,4138096883630202113681146359382149),(1637,1148557009710604447),(1638,9408979012556504359090),(1639,767558489956258394258014412822),(1640,93696104730988573517668377),(1641,136905708183705),(1642,93696437024583479422345241),(1643,9076798002144061571207),(1644,8191327264457945718919),(1645,616563660990074482535658275016),(1646,9076770979996205637767),(1647,76166975773704256911294488),(1648,693273021061321329719944331281),(1649,9335025395928627650713),(1650,1139528917520195737),(1651,6752269527285920596103),(1652,1130525566757953671),(1653,11363716797751875772436),(1654,968373436022988947),(1655,1071986467646464175),(1656,9371914347487110922366),(1657,9076798003793396162695),(1658,62871706577752443885592712),(1659,7563957791726800871560),(1660,1148557007630229663),(1661,1148555360645005502),(1662,126450616000608),(1663,9408911464059450671280),(1664,13872496542762075086901),(1665,58337312349436052207476757),(1666,56830784658964547859598668365763633174),(1667,1022566885453503855081363529753),(1668,1139548159443722414),(1669,693273020434118519865450110998),(1670,83571407527960),(1671,2454463750953219119042885543182356),(1672,255046176938117856474140295190),(1673,74356907868128918665355417),(1674,103366958002694580072947734),(1675,824258248953766021),(1676,869295345141883030),(1677,103371385356380809277882390),(1678,9408839397120100843670),(1679,11474406299083423367206),(1680,116010624778388),(1681,140204712976574),(1682,140200484135007),(1683,693273020434010430175254290440),(1684,1148524020133863584),(1685,930967483902603376043365949493),(1686,1107989974488637606),(1687,15348236069760230162488),(1688,93696104843579114092019731),(1689,65591346981561035033682073),(1690,139650191532151),(1691,1144050653183541345),(1692,954873083440341017),(1693,139654889152609),(1694,76169447894173591700185185),(1695,139653412757623),(1696,628943057656109432571634589716),(1697,684599925623136277),(1698,105565197295772),(1699,119687567288493311217205314),(1700,9408979010355669147796),(1701,11363577186163293044765),(1702,17614096571487847391846150224063021060),(1703,11437373172956055117849),(1704,869283245211238424),(1705,10404369016175280226331),(1706,981897982156013702),(1707,693273021504043199033845661704),(1708,767561211847313592031891472406),(1709,765073542712670575809599315990),(1710,869295345208918175),(1711,99135717634043377827258436),(1712,11363446580123690835993),(1713,1148555359906750654),(1714,1022566885453503851782761398297),(1715,77076142254385913701761054),(1716,6937351636592926365221033232228383),(1717,846786653651262990050518294547),(1718,7969961830870668173448),(1719,7969961814378463568008),(1720,869283249036984348),(1721,3062943467308501015646777483927572),(1722,17614096554156082120668585983862038572),(1723,968378385771577497),(1724,8190921875060943142964),(1725,631424986976067838521608888492),(1726,1035941177416278159),(1727,6050964431431264337944),(1728,8043708269823003770934),(1729,76472749260226927212101686),(1730,869299194170777760),(1731,76170370343991457789018236),(1732,1134990677102043160),(1733,106115020234921),(1734,140203773141173),(1735,556764594606346156172630690334260349804565),(1736,448185376945564082337720025112),(1737,139646433468537),(1738,139654889193593),(1739,11342184520),(1740,1148557006153785504),(1741,140200686117045),(1742,1148524019999645856),(1743,1148524019664027805),(1744,1148524019194265757),(1745,9408708765239424581660),(1746,100066900344886),(1747,1148524020133920928),(1748,103064726547790922779271190),(1750,77078355922221554003591196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720930,get4 s2720930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dc5f1c36111c9 0x25ca6d5c35b12ae 0x2a1c42d8d2b196a 0xd6c4ab8dab0996) (w 0x12a427188f50402 0x34ae28986bb0d4a 0xd3c5e982b91709 0x245469589ec970b)) (q (w 0x24ca0b1c21b02c6 0x144c3e988a701d6 0x301a48ac4a90d76 0x25d42cf85d90656) (w 0x25fc45389150b52 0x176610d8163131a 0x2f9a48acc791761 0x34ae5788c79873e))) (q (q (w 0xf1c5474dab931a 0x84c263843107a2 0x340442d8997150e 0x232c0fc80af12b2) (w 0x3646d5893d01ee 0x25d428986a50952 0x24f2057c98d123e 0x216c6038d011a56)) (q (w 0x12a405784cb150e 0x23b44c685130d4a 0x167c2d485a50b42 0x2be2ec81630436) (w 0x86e34982d90741 0x2be0b180af12fd 0x58e28984a91b1d 0x13ba1e3c0411721)))) (q (q (q (w 0x2ba2ecc747007e 0x17642844a8f8e6a 0x12a419980df0252 0x13ba06fc5130d76) (w 0x4ec5a2876d18ce 0x1766576843106ee 0x2d16003800b1b0d 0x2bc633c73113d5)) (q (w 0x2e8c4594d87951e 0xc5c11f83509747 0x363e16b86d7073a 0x22da6d7c65f15e1) (w 0x11cc23a85b714ae 0x34ac44f48b78b3e 0x22dc2ec85b3113f 0x7c1e8873506ca))) (q (q (w 0x28a441884cb098e 0x216c42c87b7150e 0x2304194890510ca 0x1aec35284a9114a) (w 0x361c057859f0a26 0xd9c46b401f8766 0x2a1c26580eb116f 0x12a4199890510b6)) (q (w 0x7c39a85130d4a 0x7e3d68d87015e 0x1eb64f086231365 0x36c64f0861d1365) (w 0x3ac39a88b71b0d 0x241442d8a870996 0x1a9425480af0666 0x230200fc01f0a26))))) (q (q (q (q (w 0x1c44724db39226 0x36407583671782 0x241442d8a870996 0x7c16b8db30666) (w 0x167c28986a50952 0x13ba00fcd87015e 0x16cc2ec407187e2 0x34ac47b4db38b6e)) (q (w 0x16dc6dbc9ed1b6b 0x16cc6db4db98b3e 0x1edc5148db90bb2 0xca4482886510b2) (w 0x1aec25480d91b06 0x361c057859f0a26 0xf5454781670776 0x259200fc01f07a2))) (q (q (w 0x2a1c42d89050652 0x12a400f84cb0bb3 0x2a3c05785130d4a 0x360e2f485f6803f) (w 0x12a400f85d9098d 0x2a3c05785130d4a 0x17661cf8bf2803f 0xbe457886930436)) (q (w 0x369448e4db78456 0x34541cf8ab89b4b 0x23f432f892f0e3e 0x24b430e8af1124a) (w 0x36dc4f04ab99272 0x36dc30f89f49b6f 0x28a426580d91572 0x241442d8859150e)))) (q (q (q (w 0x2a3c00f8da50652 0x167c28986a50952 0x7e6c380af074a 0x2ae637686d71af5) (w 0x7c39a891313d9 0x7e6c380af0b3e 0x2ca444e80f71145 0x35ee54789649147)) (q (w 0x295c47ec8fd13c5 0x36962cf847308ea 0x15643ca85e911f9 0x215c2cf8da515da) (w 0x21644188d870d76 0xecc0b1881703fe 0x1a9442d8a870996 0xb2c42b84a90a26))) (q (q (w 0x241443287b71af6 0x2a3c057801f1246 0x2a3c00f894913c2 0x1566329871e83ff) (w 0x235a038c13d00e1 0x187c49548fd959e 0x27b20ffca8f03fe 0x235a0ffc1ff151e)) (q (w 0x132c07b839b1602 0xcbc482885b150e 0x1a942548bf31292 0x7fc39a86d70a26) (w 0x167c0578d87003e 0x5240fc807c9247 0x3dc47289ed11ea 0x216c54384cb01b2)))))) (q (q (q (q (q (w 0x22ec4ab832f120a 0x7c0ff89231272 0x12a427184c1015e 0x144c35d86a50dbe) (w 0xccc19488a4803f 0x7fe2eb801e815f 0x248e4808d8f11c5 0x2e6a547cab915e1)) (q (w 0x144c254885f0656 0x48c6c889651573 0x154c57684730e62 0x2b3e00f85850766) (w 0x300c0778c510e8d 0x144c35d8a3302e6 0x1d32519c32b0276 0x11439f80ef05a6))) (q (q (w 0x28cc0dc876d060a 0x1edc3bb8a871452 0x219442d885910c6 0x1a9455c832b120a) (w 0xc1609d85130d76 0x10c43f289651166 0x154c2c283b30b6e 0x28ce4f58acf003e)) (q (w 0x28cc2cf8d2b11d5 0x11cc55c889e91d7 0xd9c46b858715da 0x7c2a9859f11d6) (w 0x227e0ff8a330766 0x215c34388410eb9 0x2a1c50f84cd16ae 0x2414432885b0f6e)))) (q (q (q (w 0x22cc12f832b089e 0x154c28986a50952 0x15ac1ad86f503fe 0x13323aec5b7003e) (w 0x299407a88b507aa 0x1edc5438a291b66 0x2414432885b10b2 0x10c418288a7015e)) (q (w 0x25943ae85870fca 0x28cc1ad889f0b6e 0x144c35d86a50952 0x7fc00f85530ad6) (w 0x7fc4b2475d8766 0x22d649989ea913f 0x2bb42c288b713d5 0x7fc1d9801f0aa6))) (q (q (w 0x23ae1ac897e916f 0x23ac4628d9d1195 0x1f44954a3391fa 0x1f0603b87c0959f) (w 0x2b3a519c7311465 0x1b7c27184c10212 0x11cc28984ef023a 0x28a446b84a90d76)) (q (w 0x22d4194890510b2 0x7fc47e88b71466 0x27aa44fc89f0eba 0x227c2c4859f1b6a) (w 0x27aa44fc1ff003e 0x22d6566873106ce 0x368c45bc73112fd 0x235c45a836713d6))))) (q (q (q (q (w 0xf543d648b59256 0x13bc07a84cd0db6 0x2a1c5148db30eda 0x219442d88590f6e) (w 0x26dc1948377120a 0x4ec45a85890b0e 0x1a94254892b12ca 0x7c2a985130d76)) (q (w 0x227c3ae83b303fe 0x91c5be89e28db7 0x11d418b811d046a 0x2bb41ce8a8508e6) (w 0x1d764cc86d711ee 0x37a3d6c2fb1af1 0x219442c87771452 0xccc31c890501de))) (q (q (w 0x1d742db84310f5a 0x144c35284a90b0a 0xb5c00f85530b3e 0x22cc49589990db6) (w 0x161c3ae40df83fe 0xccc06c88d70c72 0x27ac4db8d4906ce 0x1a9425488b301be)) (q (w 0x7c2a9859f0a26 0x7fc49586db05ae 0x8a458483a281bf 0xd9454740ef844a) (w 0x3bc6bf858913d6 0x167c49580df02ce 0xb5c17d81ff003e 0xc1457640df8db6)))) (q (q (q (w 0x15ec2c285730862 0x2ae4239801f0aa6 0x7c2eb8948860b 0xfc03440df81be) (w 0x5c40f083cb07aa 0x4a40b7874d09de 0x154c2b98aed0eb6 0x12a426685850af6)) (q (w 0x181c12389e280d3 0xbb416486871356 0x16dc27788f7023a 0x20c4034847308ea) (w 0x1ddc3a98a871452 0x219442d885912ca 0x2e8c66183050662 0x1aec35284a91166))) (q (q (w 0x266406f82e30a26 0x1a600f857b1256 0x2ad2182c7311599 0x41c3f84573829a) (w 0x3684495410781fa 0x162446b8069060a 0x15ec45b801f0af6 0xaec1354069803e)) (q (w 0x354c3a543058562 0x1334010873f0eda 0x265c165816305de 0x1aec35284a9064a) (w 0x1d4c3db88630a26 0x1dec42d8a8710ca 0xb4c097874c82c7 0xb4e28986bb0d4a))))))) (q (q (q (q (q (q (w 0x113c2a98cbd04bd 0xb4c35284a9099a 0x216c54388591452 0x218c43287b70eee) (w 0xcc428986bb1986 0x167c50145859332 0x4a4685463993d6 0xb4c2c286390db7)) (q (w 0x1edc3bb8a871452 0x219442d885910c6 0x22cc5d18cc30662 0x144c35d81ff1332) (w 0x1a406f82e3003e 0x2a8c0fc88ec85a7 0x25fc5668cb08b0b 0x21046348cfc8c73))) (q (q (w 0x287c54386ed1416 0x18e4197890510b6 0x1a9425488d704be 0x7c2a9856b0a26) (w 0x25940b383bb01be 0x1a44f58a030b6e 0x97e2cf82d303fe 0xe9c1668287110d)) (q (w 0xdc46a587f713c6 0x1d4c41889e10cb6 0x29945758bf30f8e 0x774482886510b2) (w 0x161c5b0897f065e 0x280c2db825f01ee 0x167c35d89650dae 0x37c00f85530ad6)))) (q (q (q (w 0x27ac16981670776 0x133212fc06903fe 0x16ec22788170426 0x2032166c55315da) (w 0xb34217881102c6 0x144c4cb85530d4a 0x58e42d8a870952 0x215c4bf8acd1b31)) (q (w 0x59c1dd88d702c6 0x1edc165832513d6 0x21943a98c7b10ca 0x97c68083250596) (w 0x1a416981ff1256 0x37c00f85130d4a 0x4a40ec8d0e803f 0x25c2034c6bb0662))) (q (q (w 0x2e4206fc9591b32 0x7fc4f641638bd2 0x248c4b8401f803e 0x47448c41ff9266) (w 0x262c40780eb04bf 0x1f2445342cd9b12 0xd6c54b895885a7 0xb340758919023a)) (q (w 0x1cbc169812303fe 0x1b5c1c686b483ff 0x24ec3e98955059b 0x144c35d84a903fe) (w 0x30a44c541ff8e5e 0xd84594442f9266 0x3ac21787d312aa 0xb4c0ff81291232))))) (q (q (q (q (w 0x1cbc28986bb0952 0x2f1c5b641ff8e6a 0x161e6cc89548aa7 0x16de2be857b085d) (w 0x24f41f5c3eb12a9 0x16de2bd857d0b6e 0x7fe00f873503fe 0xd7c451825f01f5)) (q (w 0x229445f838d06c2 0x16ee352864284bf 0x12a43e9872f04be 0xb8c09185130d76) (w 0x22fc1b0889c84bf 0x185c46d4643914e 0x260a3a5ca7f03fa 0x643e5874b0c2e))) (q (q (w 0x4b409481d702ea 0x1d2e25486bb0a26 0x366407d835d11c5 0x843e5475b9802) (w 0xb241238b2b1306 0x1d6c4768b6d1502 0x22a4266874b01be 0x28a408e8129025a)) (q (w 0x25dc3bb8753150e 0xcc4432885b10b2 0x12a432180f11986 0x48c28986bb0d4a) (w 0x15e42be857b0ada 0x4b600f81ff04be 0x7fe28986a5059d 0xb4a096c7350259)))) (q (q (q (w 0xcac4bb425f8e5e 0xd8445f42cf825e 0x144c586889d0e5e 0x216c54388a70952) (w 0x144c352825f1a02 0x7c0968735059e 0x25dc08e8bc6825b 0x14448d891d123e)) (q (w 0x18d421783ea84bf 0x59c1ad8af485a7 0xfac2ef893c87d7 0x2dd21f5c16719be) (w 0xb3449d442f8c52 0x177e105842f06b6 0x262c4ac8bbb1279 0x177c6ce85868c6b))) (q (q (w 0x18d40ef85878bce 0x28a440c82d307d6 0x97c28986bb143a 0x207c2c346438e5e) (w 0x1ee419a890510c6 0x18d407a81df0002 0x97c1dd851305a6 0x2552000c1670e5e)) (q (w 0x177c2f342d3901e 0x18d41698d9903ae 0x42658a871036 0x4741f581390266) (w 0x1a94254872f0c86 0x62db825f0a26 0xb4e46482cd11c5 0xb4c1038b8f01bd)))))) (q (q (q (q (q (w 0x18a44bc42d38e5e 0x179c4478499066b 0xfae46581d7040a 0x161e0c28b371041) (w 0x161c2dbc6290a95 0xb4c4ac88cb07d6 0x28a406c80f71032 0x25dc50e891900a2)) (q (w 0x1aec36f84e30982 0x1f042a543eb8a26 0x81c0c181850096 0x132c58680d9118a) (w 0x216c18a82df150e 0x241436b838d1016 0x1304028891d123e 0x1a9436f84a909c6))) (q (q (w 0x1cbc21745878a26 0x1264314895e885f 0x179c21782cd111a 0x37a217c1d70416) (w 0x2a1c40d842f1a52 0x144c25482d3161a 0x121c2e740df8e5e 0x3ea217cbf3168e)) (q (w 0x2a2c4bc40fb872e 0x12a430f86291302 0x18d62c98c0e8bbf 0x37c30b85df1305) (w 0x144c1f5811d0b0e 0x23141038cb081bf 0xfae48e891f126e 0x193c52342d385a6)))) (q (q (q (w 0x177e3148b0e8b0f 0x185c4c185e9069a 0x3ea1a6c5ed0952 0xd3440045ed8b0e) (w 0x144c35d8977143a 0x25644f385ed023a 0x15f41f582d31316 0x406f856b0af6)) (q (w 0x246c58688768003 0x12a4397893706b6 0x216c543891f0a26 0x2f9206fc051120a) (w 0xb4e397861f0c52 0x222c24c86291285 0x36640eb820b0bce 0x206426382d306b6))) (q (q (w 0xc944008a29150e 0x1a942548977143a 0x2d42169c5130d76 0x2c321a6c72f1972) (w 0x36b46b38d0115a2 0xb4c09d834d06b6 0xbec28986a50952 0x25541038d9c85a7)) (q (w 0x81c6cc43eb91c6 0xfae1f5835b118e 0x25dc09d8dad0699 0x15ec2be83eb064a) (w 0x4b400082fb05a6 0x177a169c0df003e 0x200454384c70c3e 0x1aec35284a9143a))))) (q (q (q (q (w 0x172c607434d8a26 0x23b46d583eb8b86 0x41a6813b188a 0x4b406f82d3003e) (w 0xc1432f86708bbf 0x1c0422e835315e2 0x177c2f6c6ed0c9a 0x177e16980df188a)) (q (w 0x364465858500f9 0x216c54384cb161a 0x13042ef893d1a02 0x1a9436f84a909c6) (w 0xd3409d811d0a26 0x4b400080df05a6 0x7fc19a434d803e 0x1d4c5438a2909d2))) (q (q (w 0x265c432885b10b2 0x24cc49e8d01064a 0xd342bd857d1316 0x12a400080df05a6) (w 0x7c28986bb0d4a 0x609681670776 0x1c006800b001d 0x639a8000801f)) (q (w 0x2e7a06fcb651149 0xb5c465812d9832 0xb4e475894883ff 0x7fc075812d114d) (w 0xb4c45180df05ae 0x7c48c81230002 0x47416b855281bf 0x37c4b288b31292)))) (q (q (q (w 0x162418e40df8002 0x7fe4ac88c91276 0x262a096c2d70259 0x4b446585891776) (w 0x48c16981ff1292 0x22ca06fc00101be 0x400f80df059e 0x2594096897e81bf)) (q (w 0x26ca091c94904be 0x187c31489e10796 0x28744008a87098e 0x144c35d86a50952) (w 0x25fc5338d9c83ff 0x35c20ffc1ff0276 0xd6c4f58d9d0b12 0x1b4c3318b4684bf))) (q (q (w 0x7fc12f897e85a7 0x406f81231256 0x37e0008949003e 0x2592091c6e90abd) (w 0x7fe4bb83291776 0x2fd212fc3650745 0x17b418ec5c30b96 0x4ec1a6c8f71b6a)) (q (w 0x7fc08e825f12ca 0x37c398892b13d6 0x44a4801f0002 0xbe40678cb681bf) (w 0xb5c077825f1a2e 0x7fe5db8c3e81df 0x1aec54282c91845 0x278212fc8f70a26)))))))) (q (q (q (q (q (q (q (w 0xfbc1e589e30c26 0x4a412f43a39366 0xb3c4bb8965023a 0x7c4598ba30662) (w 0x97e00080df05c6 0x154e5ea8d711b45 0x27841af822d1991 0xf1431489b30796)) (q (w 0x82c0bb8437099a 0x32c431c842f1a06 0x1fc403a855313d6 0x5241c685730286) (w 0x20044b28a870dae 0x4744bb8a1d064a 0x1aec35284a909c6 0x24ac4bf82e30a26))) (q (q (w 0x98c5e989ea8293 0x2a1c07d8553045b 0x2874192880112ca 0x144c35d84a912ee) (w 0x154e0a4892b12fe 0x35c446b810700f9 0x13a41f789b2820f 0x2f543f98a290c52)) (q (w 0x24ac28986bb0952 0x91c4f18107045a 0xe3407d8573062a 0x25fc36f84e30982) (w 0xbb2083c1491256 0x1f43a9822d81b2 0x4ec6808a6710ca 0x41c4b283250596)))) (q (q (q (w 0x13044bf81490aa6 0x144c35286df09c6 0xda446b41079256 0x259408e80fb01ee) (w 0x18a449541499256 0x52426683a30002 0x216c543892b0d4a 0x28a4274873113d6)) (q (w 0x1aec289890510b2 0x41c19789770952 0x406f825f003e 0x1304116807c8293) (w 0x8b635286df09c6 0x8b21d1c21d05d5 0xb2c09d8d4b11fa 0x219408e87530292))) (q (q (w 0x41c197890512ee 0x400f892b04be 0x3004559400181be 0x37e094811d16da) (w 0x1df2083cb19176d 0x2c6aa414985be 0x97e0058d80845b 0x28421c1c38304d5)) (q (w 0x28422a9c72f06b6 0x22ec2bd857d17c6 0x1aec25489ed0aa6 0x44c680010a26) (w 0x42a9898c8abf 0x154e000895713da 0xc944008cbf13f1 0x1aec2548977143a))))) (q (q (q (q (w 0x18a44de45858a26 0x2a1c40d85e70932 0x239444d857d161a 0x12a40eb82070416) (w 0x177e49c898d0a26 0x177c3978cb51421 0x263400f855313da 0x340231cc55f0002)) (q (w 0x25cc19282cb10da 0x177c03e80d90c72 0x13044f68585023a 0x144c35286df09c6) (w 0x24e42af8167003e 0x7e2a98001131a 0x27b214ac29517a5 0x600f80010e6a))) (q (q (w 0x24aa00fc1490fcd 0x1ca400041498e52 0x157e12389c88aa7 0x25b42c2c7250001) (w 0x25242a9897f0aa6 0xe241c145df8aa6 0x904037825a8707 0x96c30f82328c73)) (q (w 0x133400a841e8c87 0xf346a646e9879a 0x216c54386e8879b 0x2102374c8631642) (w 0x1d2e50f8a870bd2 0x177e000872b0bbd 0x25fc4f58a671969 0x16e42d3872b0e4a)))) (q (q (q (w 0x330c459475b8002 0x1d762668a8710b6 0x1aec35284a91a86 0x42d385df0a26) (w 0x1d6e3ad89648ef7 0x1dee00085a70ef6 0xb8c3528ba30eb9 0x42d3875a8ebb)) (q (w 0x2cf401082e88eb7 0x1a9419883f90e9a 0x169c2ef85130d76 0x16c42278431098a) (w 0x1ddc1da80010b6a 0x216c54388650ea6 0x1aec66188591452 0x169c45985df0a26))) (q (q (w 0xed63ad877b0002 0x16ec00085a71165 0x1aec28985df076a 0x13a21dac75b0952) (w 0x365a1fcc3ef1712 0x29b430b89e307de 0x25fc4f58cb51a06 0xb8c000872b0e52)) (q (w 0xed62c283b50bbe 0xed42c2c72912c9 0x154c3ae43b58002 0x144c35d84a9076a) (w 0xf2c6cb43b58bbe 0x1c0c394861f1952 0x34321dac3b50002 0xed40a445539986)))))) (q (q (q (q (q (w 0x23f403e43b58002 0x16ee06c84c11166 0x106c3a3844b0861 0x218c59083cd0dd2) (w 0x842f783d68897 0x8626682ef089e 0xbbe07b85bb1255 0x1b7c271844b0042)) (q (w 0x1d4c17d83b3132e 0x16c43948869150e 0x12a438387950b6a 0x4746a7876d10b6) (w 0x4386830909ce 0x1edc35d82cb064a 0x144c1da8d0110ca 0x132a010c5df0d4a))) (q (q (w 0x353c08e802105de 0x1b7c271870d0612 0x12a416583250d76 0x1edc434885b150e) (w 0x1a942898d0110ca 0x439483b50bbe 0xbb407b85ba8043 0x1b7c49582cb09c6)) (q (w 0x21943db88690ea6 0x340416780010e52 0x25dc08e85130d4a 0xed42ef83250042) (w 0x8639489e48003 0xb3e000872f13c9 0xbbe000873513c9 0x2814177835b1309)))) (q (q (q (w 0xb3e000894f059e 0xed61038a4f1719 0xb2c680863310b1 0x112e4f2800087af) (w 0x112c39786b51409 0x8450486d7071a 0xf5c4b582ef130a 0x1a9435d8513059e)) (q (w 0x2692000c0010952 0x22f2167c15902a6 0xe5a177c8e101d6 0x1b5c18b825b04f6) (w 0x235c07588b287af 0x2f0441483948897 0x324c577439585ae 0x16a450e444f85ae))) (q (q (w 0x2ebc42f45138276 0x16d6097816e8b63 0x19c22ddcd8d0e3d 0x1bfc15885df8cc2) (w 0x170c42845ef95e2 0x15f41b388e08c67 0x12a46d483a88dd3 0x1d360fa88968e0f)) (q (w 0x17621e6c1350799 0x176617c8af10d26 0x1d1a3adc06f0fcd 0x1b2450c84310886) (w 0x1d403787e28ebb 0x1eb639f8d468ef7 0xd4c1ad85d90741 0xf322ecc2f90d26))))) (q (q (q (q (w 0x286468a841b0b42 0x1b2403883ef142e 0x5406843cd8952 0x2c4420f83a9192e) (w 0x20b45148b210ff6 0x17dc09a813d104a 0x17a41f782310ffe 0x3461e586af0952)) (q (w 0x322a118c6af0b45 0xfbc3d245a394f6 0x13ce02284f28f73 0x20123e0c7b10611) (w 0x1d723e5c3f70472 0x2b4a3aeca291062 0x2a1c3ed83a9184a 0x5c40088030e8e))) (q (q (w 0x12a40688a1707f2 0x30dc26340d18d92 0x297403843f98d5e 0x2e223e9c4a90752) (w 0x1c6364807107e2 0x2ec2402c7db0841 0x189c4f4480b98ca 0x44f4480d8002)) (q (w 0x26240968a0e901f 0x2622096c7330e4e 0x2eec507481186b6 0x40968a0d0e5a) (w 0x25bc0968a0d1022 0x4b640686270002 0x27ea406c6f918dd 0x20862cf881798d2)))) (q (q (q (w 0x26e2015c1650055 0x179c24c81658c52 0x287451488191083 0x23fc44b813b0b52) (w 0x143c36482010416 0x27ea42fcd9d03ae 0x27c4383886d8c2e 0x187c0b280010a1e)) (q (w 0x283c42f88bd025e 0x1ccc393857b1312 0x208450e485f8002 0xea43f98a290e0e) (w 0x172c31948218952 0x3442ee83cc8c67 0x23fc3198a6f13f6 0x1f6c410813b026a))) (q (q (w 0x1f4c3f987f91452 0x1b2425483cb0752 0x143c00082fb0766 0x59c30f89f102ca) (w 0x1bb437483650bda 0x217c506872d141e 0x346000812d101e 0x187c4f8882102c9)) (q (w 0x1ba406888bd025e 0x1b243968a0f0dda 0x203c42f8a0d0a1e 0x27c2068c001025a) (w 0x34440845ed8c3e 0x4407885f141a 0x203440040d1825a 0x34631380d0825b))))))) (q (q (q (q (q (q (w 0x4068862712a5 0x1c1c0968d1481a3 0x2a1c5ca412d8bd2 0x12a468a87ff1002) (w 0x17a41e585110d66 0x133417285f68dd3 0x1acc5438a1f0f2a 0x1f4e10f8ac285cb)) (q (w 0x5060a381410fcd 0x8d41238bc313f5 0xc2c23984f2828f 0xb2c25484ef143a) (w 0x168c50b44738642 0x168e2548a8a89e7 0xfc4038803d1675 0x30945158a1c807b))) (q (q (w 0x84c39f8ad31a8e 0x1c62bc80e501f2 0xc2461283731ae9 0x1fe410e87b70fb6) (w 0x1c42668ac30ffa 0xf435985790ada 0x12a419082cb0796 0x2c345608d4a807b)) (q (w 0x285a3ffc2cb0642 0x203625483cb14d6 0x54e0a981590fc5 0x5662d4837717a1) (w 0x1fe451487db0799 0xc840ac43cd8fe6 0x20463598bdc82b3 0x28344c48733101d)))) (q (q (q (w 0x1264544485f8002 0x82c4708897161a 0x238243bc1d7040e 0x21345bf813b057e) (w 0xec4694839112de 0x134447f85a910ee 0x27a42bd8727141e 0x22f435984a909c6)) (q (w 0x40b282c30002 0x217c0008a0d01a2 0x357432c896e857f 0x1f3421048878586) (w 0x2042aa816d15fa 0x19c24c890d010a 0x238444b81af035a 0x221c0eb81fd0406))) (q (q (w 0x1ff43c287530eee 0x2a1c40d87f90fb6 0x15ec25480f10996 0x406886b313d2) (w 0x2d0420b85e68aab 0x4a42d481e51446 0x28a440d855511fe 0x15ec26587f3150e)) (q (w 0x1acc00084a913d2 0x28340b280d101e2 0xafe15f885f0002 0xafc2aac50f13d1) (w 0x78c0b742bf8002 0x1b14364896883c7 0xafe31382be8f9b 0x351a42fc5a91475))))) (q (q (q (q (w 0x81c6d048878f1e 0xfdc1fa8c1e9117 0x227611c8b6e87eb 0xdcc3e5821305d9) (w 0x1e5421887670f42 0x1acc2548abd0e96 0xc8416582bf0dea 0xb2c3e085e901a2)) (q (w 0x1f4a3a5c0d10642 0x1f06109874707aa 0x2cea3e5c8671439 0x205c3e9c23907ee) (w 0x12a4569821310cf 0x25bc16586ed1346 0xdd45b7489f983a 0xe8c239844306e6))) (q (q (w 0x1d4c51488310612 0x131c3fe87f30f6e 0x21344d186b3113e 0x25bc19082cb09c6) (w 0x425482bf183a 0x11ce06880f901ca 0x268c068803d1041 0x3074426896f0dda)) (q (w 0x23fc15f85a7141e 0x138c2cf80010b52 0x351c433873e807b 0x3e401e847307a2) (w 0x1bb42d289a301ca 0x30744b783210596 0x23fc15f85a7141e 0x12a4068859f0b52)))) (q (q (q (w 0x12a4408403d8002 0x30744b783210596 0xafc2cf85a911fe 0x406885a7141e) (w 0x654066879a88e7 0x1f4c1b9873f0dd6 0x1acc25485e90e96 0xc8416582bf0dea)) (q (w 0x1d9c3bc881701a2 0xf441ea8d470ed2 0x12a43ff803d08e6 0x1bb42d085a51346) (w 0x30744b784e3109a 0x23fc15f85a7141e 0x344000859f0b52 0x22f42228988807b))) (q (q (w 0x295c18384b2819b 0x6565078c6913f6 0x1ff43f987b71062 0x2b4c21883d1098e) (w 0xb2c4d186b31096 0x4f409a87c10642 0x2134066803d09ce 0x283c3768c1d12de)) (q (w 0x169c2d285a111fe 0x138c2cf880f0b52 0x268c15f80d10952 0x1d442a403d8002) (w 0x18fc37e877d07ae 0x317c56482310432 0x20c450e81470cf6 0xf2c26687f31452)))))) (q (q (q (q (q (w 0x238209ac0010952 0x1cb4507413d86c2 0x16dc5e641478002 0x138c260807d0286) (w 0x34407b88e101b2 0xfc20d43d18002 0xea424c80710846 0x1f6c0b284a90796)) (q (w 0x28744008803150e 0x238410288971346 0xf4400080d101ee 0x8161098ad280e3) (w 0x1c41e8c61718bd 0x15ac09a816480e3 0xf4400086b316f2 0x1c415f814701a2))) (q (q (w 0x1f4c69189fa80e3 0x12a407280f90e8a 0x1e5c17682cb1346 0xdcc1ba87530746) (w 0x28743e5880706e2 0x25bc42682cb0642 0x4271814700e2 0x1c615f80d10d66)) (q (w 0x20045438b0d0279 0x3e62548ab7143a 0x2de44dc861918bd 0x238407b857d10ee) (w 0x262407c888b1b32 0x34435984a900e2 0xf400088bd057e 0xe7c5a34071901e)))) (q (q (q (w 0x1f207cc6d30cc6 0x36408e84e30982 0x25bc1b480fa80fb 0x1f40fc88ff0276) (w 0xafc06880f711c2 0x1f60a3811d0002 0x185c4fd880d02c9 0x1f406886b30002)) (q (w 0x15f443b816480fb 0x25bc1da829511c2 0x361209ac0010952 0x8041af834f070a) (w 0x4d409d88ff028f 0x1c408e807d1312 0xafc068803d101e 0x42f68001117a))) (q (q (w 0x1c6396880e807b 0x166c03ec64d148d 0x1c45078c1d0c66 0x1c6000896f057e) (w 0x179c23684170935 0x167c009867f09d2 0x5d43fb8d4b035e 0x1e14514881b183a)) (q (w 0x2a1c50787770ea6 0x15f439687fd0fe6 0x12a403888e1161a 0x34419680f1057e) (w 0x44b7880f03ee 0xf4442f4071807a 0x3c4407807111fe 0x4068803d065a))))) (q (q (q (q (w 0x169c60e8a0e80e3 0x1c42f641358b3e 0x2af432c40718002 0x4bc4f48bb50ee2) (w 0xf4078800100e2 0x4d447f407181a2 0x206c42041358b52 0x2384586857d150e)) (q (w 0x12a410181fd112e 0x59609a8b8503ae 0x2de45078a7d18bd 0xd84470857d05e2) (w 0x4d40b288ff0252 0x2cfa0b2c0f10d66 0xc8c09e857d03de 0x203c0b2896f025e))) (q (q (w 0xf407880711312 0x34435980010952 0x1264210403d857e 0x7e6313803c82cb) (w 0x1b945438a1f07f1 0x12a468a86e91002 0xa562f483cb0d8a 0x287c17286e507f1)) (q (w 0x4a40f142bf950e 0x170c2e5825e83c7 0xb9607b88e484bf 0x322c2cf865315d5) (w 0xafc40088331622 0x1b2425485e90796 0xafa1e8c3ef0d96 0x221a15fc5e90796)))) (q (q (q (w 0x106c50b83c70926 0xafc3eb88011066 0xf562cd8634878f 0x2ba21ebcb1d09d9) (w 0xafc64f43f98c4e 0x1b042548afb1002 0x189c1fc892b07de 0x111431385aa888b)) (q (w 0x10260298408888b 0x1b8c236c5491249 0x126e31388a088e7 0x11ca266c66d1791) (w 0x32b43f94473946e 0x23141c38b0d17e6 0xfbc1af83611256 0x12a449c85ab0d8a))) (q (q (w 0x126c51b862708e6 0x2fca222c4450c4e 0x11ce376871b090e 0x247a1a3c3470d3d) (w 0x922222c627088a 0x189c48f84450c4e 0x2fa42f282f0888b 0x3c435985a7025e)) (q (w 0x189c48e42f18646 0x1b8a178c44505e2 0x59c27184c118fa 0xd3c15e4445888a) (w 0xaf61c582030762 0x92422286d105e1 0x189c49542498c4e 0x1112124c24905e3))))))))) (q (q (q (q (q (q (q (q (w 0x9261248627146e 0x11165f9839f15e1 0x9263138249123d 0x8c224dc6271261) (w 0x1b1464342318796 0x11b623688a089cf 0x24d22a4c57d11c1 0x16de1248001007a)) (q (w 0x16dc12480011401 0x6bc04286108493 0xd7c1c382d2810b 0x347c18542d397a6) (w 0x25422dbc6790cea 0xc9467546118cbe 0xade15b8b6a8c6b 0xda658083690c21))) (q (q (w 0x24d2308c6331839 0x17a41e3466d95d2 0x24bc36283ef052a 0x248449884a90c2a) (w 0xa5649582fb0796 0x1b345808ccb1691 0x239c25487ff118a 0xa5448e824902b2)) (q (w 0x200457d893882b3 0x12a41f782bf07a2 0x56449742bf8d92 0x24ac14a891d057e) (w 0x24d43368c9f1236 0xa5618e8c1c82b3 0x2f7a15fc1f717d1 0xb2c6a5431d8d8a)))) (q (q (q (w 0xbe0178464878f 0x12521e8c5bf1a39 0x14ec4ce446585ae 0x19d63648d308cdb) (w 0x35b233dc6a71a01 0x1b243b646c18a76 0x18d635386348d9b 0x3182372c3b90e79)) (q (w 0x9cc3cc46e98b92 0x101e257840684e7 0x3262375c6c51915 0x14e466d473d8a42) (w 0x1d9e35788de8e97 0x1c1a1d1c6b10745 0x14b450347078a22 0x1e663598af88edb))) (q (q (w 0x15d23cdc6c5160d 0x1b2422145758d92 0x86e16b821a8887 0xfd22d1c50f0b45) (w 0x1b1c2db43f5876e 0x1f063628b868b6f 0x8f23e5c6c918a1 0x3a4034423d8726)) (q (w 0x37e17d80de80d3 0x21f21ebc6c907ad 0x148403447d38d5e 0x37e38180de80d3) (w 0x2e022a9c6b70aa5 0x2eec49c47ff8796 0x170c3f6481182b2 0x111447348178b96))))) (q (q (q (q (w 0x92415f885f0b3e 0x2474450892b00a2 0x204449c86cb0f9a 0x2b6a15fc1590c2a) (w 0x24e415f816708da 0x1684249883a857f 0xf3411882770b4a 0x1ffc2f48299101a)) (q (w 0x24ac64f84a90d5e 0xafc498892f123a 0x1bd430a88110766 0x924396892a8463) (w 0x8d43cd42318462 0xa663a7883284ef 0x8c431589b503f1 0xf3631781f8857f))) (q (q (w 0xf320fcc9ef03f1 0x1abc3ff87f91056 0xafc11884a90796 0xafc31081f8857f) (w 0x144457441f98462 0xc7a0fcc62703f2 0x182a118c68d0d32 0x36bc4a842bf98c6)) (q (w 0x3e607c8af0879b 0x7e450080711269 0x7b40b740718492 0x18ae3aa876e888b) (w 0x1c60fc855500e1 0x2cea0fcc0eb1189 0x4bc36485b10d0e 0x1d3e5a482488b63)))) (q (q (q (w 0x1d5628785111365 0x24d4312892b0e9e 0x3ac1b388c48e9f 0x143c0ac80711142) (w 0x35a466588e680e3 0x1ff43f987b71452 0xd9c462857d0752 0x2eec496891d15e2)) (q (w 0x14428782490952 0x59c56d846d0c36 0x143c0ac86cb00e2 0x1c649589350e9e) (w 0x1c20acc1f91141 0xf403841f98c4e 0x7e42aa81f91402 0x3e447b40718002))) (q (q (w 0x7e603783bc81f3 0x9260f181291479 0x5ba1d4c071124d 0x1654116446d89e2) (w 0xaf447b44f18b1e 0x15560f581d91122 0xc7a3a7c2091719 0x165442847cd8592)) (q (w 0xa5c135480d8b1e 0x201640287729023 0x2692410c46309b1 0x14845e548418206) (w 0x2c00683bc9097 0x26221f0c3e507c2 0x2882196c331065a 0x13b21f8c06107e2)))))) (q (q (q (q (q (w 0x112420f485f894e 0xc36097830c90cf 0x173a43bc5cb1759 0x1f3a43ec433086e) (w 0x35aa09cc73f0272 0x43c3f848878962 0x36431a489f8202 0x92e1c1824a9147)) (q (w 0x24d2454c6330e3d 0x22ee4dc88b58c52 0x2f4a46fc5190a2e 0x177a475c3b10536) (w 0x23f65e986ff075e 0x237a482c691085d 0x189c49249198c4a 0x237e28b88df1232))) (q (q (w 0x24662c784b709b1 0x15ac48c890509b1 0x206420d85e7078a 0x24164018a290fb6) (w 0x18d242ec85d0cf5 0x248e0b78771157a 0x3a4499c331025e 0x161c1c38904929f)) (q (w 0x28a440c85e70ad6 0xfbc44b84eb0932 0x22d46cc89b90416 0x23fc0ef85a909c6) (w 0x4ec49a836111c2 0x24d2482c8ff13f6 0xb344b78905019a 0xbb2066c3a502ce)))) (q (q (q (w 0x28a427689058cee 0x257e3b8876f157a 0x3a416583230db6 0x88a4b6c5a90252) (w 0xba40d586b10036 0xe0412e833905da 0x353c185828b12da 0x1dbc3bf8abd145a)) (q (w 0xb2c191816f0ee2 0x7bc166896f025e 0x1ef406688bd01d2 0x238444188810f16) (w 0x1bd41d283610e6e 0x33662f870311be 0x36447084a71575 0x78c36d81ab89da))) (q (q (w 0x341c3da876f160a 0x4bc2d483771212 0x1ac42f642238596 0x1dc449a8abd05da) (w 0xb2c09780e9088a 0xe7c32688a88673 0x16645808a470cbe 0x88c47f833911c2)) (q (w 0x1dc455e8a528447 0x92607486db0492 0x2382066c2d30199 0x18441b488ff0492) (w 0xcb4111896f026a 0x4d662f898918ea 0x2c1427583ef1175 0x16a409d88570f6a))))) (q (q (q (q (w 0x106a111c3210596 0x1d4c3ec82ed042e 0x179c3588823103a 0x19c430f848d13e2) (w 0xc14135856b0c9e 0x28d41cf83991a12 0x21441f7865d0e3e 0x1bb431488151372)) (q (w 0x23fc31983210596 0x214210bcc750446 0x1a4432e880d0ad2 0x31d43768bf30e3e) (w 0xcf413087a0888b 0xe9c2728271109e 0x63422283710612 0x1f1418381af035a))) (q (q (w 0x1eac55e8a2d0ea2 0x1c0c37a82ed0f46 0xb2c62f89fb1402 0x203426d47378642) (w 0x2fcc38f86910cba 0x110c11d81948f17 0x1edc3d0ca291062 0xfbc20d87df0faa)) (q (w 0x316c26e89b9078a 0x193c32e8671146a 0xc14135858f101a 0x1e2c1cf83991a12) (w 0x1cdc06c80e101e6 0x187c4f886b10bd2 0x17742d285a10bae 0x268c3768703042e)))) (q (q (q (w 0x23fc31983210596 0x237c4fd8c5f0446 0x3344c481f318ea 0x197c51a4217926a) (w 0x85c4708ce31602 0x31d411188ff0c66 0x4d445e89fb1312 0x19c2066c8df019a)) (q (w 0xaec327813588f6 0x10bc32e839715d6 0x1b5c314881510a2 0x2baa10bcc750c22) (w 0x9ec406865d026a 0x1bb41cb8d090c9e 0x85c49a42238dae 0x33627180cd12de))) (q (q (w 0x33410bc6171269 0x3a40f78d0e819b 0x177619286a70d76 0x248a3c5c2fb061a) (w 0x87448847bd864a 0x341c175860906f6 0x21643db87531062 0x23642f48cc310ca)) (q (w 0x1ef407680dd0c3e 0x237446185a903ca 0xb2c35386bb0f16 0xc341b083b3064a) (w 0x3a43de488185f6 0xc3447d88db03be 0x220446247bd85f6 0x1e2e1b087bd0f16))))))) (q (q (q (q (q (q (w 0x1ef655e885b0cf5 0x163c37f8cff0fd9 0x1a4431a80d909b6 0x2f4c1c3865f0d6a) (w 0x1ef463a82c306be 0x17723c5c78b1142 0x11ac25945dd825e 0x2054468800f0dd6)) (q (w 0x3743a288490c52 0x31d43818d0f01da 0x110c17d83b30d4e 0x216441886091452) (w 0x21943db85e91a9e 0xd8430f88d91986 0x1826192812f0d76 0x22145e980a514c5))) (q (q (w 0xc2c11a860903ea 0xb0c66188650f6e 0xd8419282cb0d76 0x236c462812f0726) (w 0x1c7a304c3610bba 0xe4c3048aa7102e 0x2b2304cc750f16 0x86438f84890c72)) (q (w 0x2f4c175865f054e 0x2aa4522823506e2 0xb2c43288590f6e 0x366410582c30276) (w 0xc94353867b0f17 0x87430e892c902f 0xfbc4988797124a 0x13ac11b837b0e8a)))) (q (q (q (w 0x20c45548a450886 0x219442c87b71452 0xc9435386bb0dc2 0x3cc09d82fb0766) (w 0x205c31a82eb01c2 0xb2c35385a90f7a 0xac2134881864a 0x18d406c84dd0c3e)) (q (w 0x1ad434887bd05f6 0x239c63a8d990756 0x205a213c4e31102 0x16a449788178f7a) (w 0x2312213c42711f6 0x109c46185a9102e 0x2a9c38f442786c2 0x331c63a822d0b86))) (q (q (w 0x109c0a388178726 0x217c55d44278c12 0x216446580d91452 0x1aec66180691a1e) (w 0xcd2304c1e50d4e 0x216451484eb07de 0x4ec2d486bb0dc2 0x217e19286a7123e)) (q (w 0x15a42c3819f06d5 0x1c7460786910b1e 0xfac63c8b01198e 0x25e20cfc6ed18ea) (w 0xf14246849d1abe 0x36426e827b0ce2 0x218c3a98b210c6a 0x197451a86e110ca))))) (q (q (q (q (w 0x163c1358c0f0c9e 0x31e40cf8d090732 0x260c42f88ed07d6 0x1bb41718325084e) (w 0x109e35386bb18ea 0x1b5c45280e91191 0x229242fc6b505da 0x217c4a88a3f061a)) (q (w 0xd7c5e983870cbe 0x216451488650ea6 0x1bfc5aa85e6861b 0x33fc2e7485f8ad6) (w 0x220638f858f0dfe 0x136450986291911 0x1a444408a65148e 0xeac5e986b50cbe))) (q (q (w 0x2474441c2c31b32 0x221621384e3059a 0x1ad463c86d704bd 0x31d412fc39317a6) (w 0x1822442c427110a 0x18262d483310252 0x161c509885301f5 0x214e2c784b71232)) (q (w 0x2bac37f827b0269 0x10bc32e8d09072e 0x4d636b86ed181e 0x4d2429c853123d) (w 0x229c429842f0736 0x31d427188ed0c12 0x109c44289590dae 0x18241ce819e8c13)))) (q (q (q (w 0xb8c213888512b2 0x28b442c867a884f 0x214e1928a450c13 0xfac4768d2306e2) (w 0x1bb463482d318ea 0x163c09a4885884e 0x25641cb839b0b0e 0x31a416983eb110a)) (q (w 0x33439a84271a46 0x237c27186ed18ea 0x1b6c0d5816e819b 0x341c3da876f160a) (w 0x4ec19181e51a9e 0x217c1f78a688357 0x203445a86611372 0x136a213c9fb0b4e))) (q (q (w 0x1bbc25b85691472 0x269412086428db7 0x284c26d810102fa 0x26433082a6910b) (w 0x1e2418781c7046a 0x193440388510f6e 0x1a5c253870109da 0xec421386db110a)) (q (w 0x22f409d82cb05c6 0xd7c2d3837f0356 0x77c1a78c1117a6 0x24d447f836111c2) (w 0x190c08081f88db7 0x7e626c8a1309b6 0x17a427987050d15 0x129c65789f10d62)))))) (q (q (q (q (q (w 0x13ac58281f90d2e 0x109c31489b907de 0xd7c5e986db0536 0x138c2e882cb05c6) (w 0xd8447081df0276 0x22f44fd89350586 0x283c2d3837f0356 0x23fc46f80cd156e)) (q (w 0x3a44af816e8357 0xb2c097832303de 0x13ce0a3893483f3 0xd8447081f9117a) (w 0x6ac50785a7156e 0x2da20d5c0cd11be 0x18a432189b900ba 0x138c45e8b7101d2))) (q (q (w 0x47447088ff05c6 0x96c01a84e08ba3 0x5e40bb8855084e 0x8fc565811d0ba2) (w 0xe0c5e989fb170a 0x77c1a78c1106be 0x109e47f836111c2 0x28a42768a3f1209)) (q (w 0x17463b8876f157a 0x206415382771371 0x23f442f847f093a 0x30445e9880d0cc2) (w 0x109c49a4277869e 0x19a45204427941e 0x72416782a7004e 0x8fc56581d704ee)))) (q (q (q (w 0x30445e9838b170a 0x17440b74027869e 0x9e01389348393 0x109a143c28704e5) (w 0x27ec0d5896f004e 0x33450785a711be 0x3a40e44027842e 0x20720d5c3310252)) (q (w 0x2fec330885f10ba 0xf02167c58f0b2a 0x136c27084b90056 0x36410c8639059e) (w 0xc943de82ed05d6 0x23d435382fb0596 0x1a7418b402b89c6 0x30e426e82cf8d22))) (q (q (w 0x50c0bc817704b6 0xe0c11f85731596 0x23040158973170a 0x2f4c47281df0356) (w 0x138c47a836106be 0x237c49c82c31206 0x35cc565402b8e52 0x7bc4a78973084f)) (q (w 0x2f4c472838501d2 0xcc4353836106be 0x174649c81471182 0x237c01387290056) (w 0x2622013c0cd156e 0x2632015ca0f0e5a 0xae01587350e52 0x1e92013c0cd004e))))) (q (q (q (q (w 0x137c35885e9078a 0x1a444f8863f0932 0x1ad45328a47112e 0xeac13b820b02fe) (w 0x22f42a18d9907de 0x1c42d481df12da 0x138c426836111c2 0xb4c4fd82cd12de)) (q (w 0x18cc63c8bd2819b 0x33449a427798ea 0x9c46f827711fe 0x9de3de8634819b) (w 0x138c334c6290a9d 0x1c843cd88f08d17 0x21643a98aa90f16 0x1a9c192867b10ca))) (q (q (w 0x17a424c87b88db7 0x25a44b3888d1542 0xd412d82350db6 0x137c31f83c51912) (w 0x2204523859f14ca 0x1ad432f86910e3e 0x1514353807109c6 0xd3c15c838717a6)) (q (w 0x3ec0c0817f0416 0x1a2c1af8d9902f6 0xc3406c827681f7 0x10942cf86e109be) (w 0x1ad438f88810d22 0x2f4c1c38c110cbe 0xd84271835f069e 0x153c02886a70d76)))) (q (q (q (w 0xec213bc0fb09c6 0x2994316430d8416 0xe1c608865f1102 0x138c1af834f17a6) (w 0xb4c07d82770a8a 0x3c2ee87ec81f7 0x2f4c12f8c790b86 0xd840a38393198e)) (q (w 0x33407d881718ea 0x19ea007c02711be 0x23e2066c13b173a 0x25cc5c2823f0706) (w 0xfbc1af8bd3019a 0x138c47a8545137a 0x138c49c86691206 0x9c46f85d113fe))) (q (q (w 0x3ee0078729156e 0x185c394800f1271 0x7406440fb81f6 0x1a1409d82eb05da) (w 0x285c27586890cee 0x1d4c51488310f36 0x3261f7886510b2 0xdfc09d8b151489)) (q (w 0x9de6998b8484bf 0x3cc1e780630045 0x1d1c043821d0142 0x63c21885d50ec6) (w 0x124c60640238326 0x2d7432a85ed0046 0x28a41428a011346 0x21fc40188350fb6)))))))) (q (q (q (q (q (w 0x1e240e381c3160a 0x169c1f784eb100e 0x8e41b088e103be 0x13ac40387b7061e) (w 0x25bc165837f0276 0xfbc2d38bd304ee 0x19a449a807114b2 0x8e47f84e3126a)) (q (w 0x8c043c21713f5 0x2e82011cab7141e 0x8a050c4a70d0a 0x22d42a7402389e6) (w 0x138c00780fb0046 0x3332007c02711be 0x17ac1b580238686 0x163c25b8a650b0e))) (q (q (w 0xda46a2813501f7 0x260c1f780cd12b2 0x23b463a82e309c6 0x16a448f83350c2e) (w 0x16843ae413591da 0x179c272801d0792 0x1b3417586350836 0x1d4c590881f0612)) (q (w 0x218c4c081f10f6e 0x1804447886510b2 0x1a3c246849f0dc2 0x2a44575867107de) (w 0x229c32e827b04fa 0x134c32785dd181e 0x9ac465856b0b1e 0xb2c1928b011a12)))) (q (q (q (w 0x31e41b883991306 0xfac0cf8c69180e 0x25d463a8135036e 0x1aec3538735130a) (w 0x9c17188df00e2 0x76007802b0dda 0xc8409d8b1510ad 0x8c13541358596)) (q (w 0x12dc53285870bd6 0x3514111842f0b1e 0x4d44b786d706d2 0xb8c27189fb07de) (w 0xab2011c8ff1312 0xe8c3ce890b016a 0x1ce43c383a70a12 0x1ed43e1876f0f46))) (q (q (w 0x4d45228d0707ee 0xa144f882cb06ee 0xda45808a6512de 0x37407688e10b32) (w 0xcb409481c90492 0x27ec62f80230a86 0x26244d18071042e 0x23fc2d481e911fe)) (q (w 0xd1422240239312 0x1bb42c38d0904d6 0x67e1e7823a816b 0x106c0ca86cd0886) (w 0x1edc51488310fb2 0x268c4118819103a 0x28b43d0419587de 0xf243d641c99346))))) (q (q (q (q (w 0x1f54210841b00be 0x1cdc07080f30392 0x17a40ca885f0b42 0x127c4f888970d62) (w 0x9f43388601091a 0xe64347826b04f6 0x19746638aeb06e2 0x203426986ff08d6)) (q (w 0x268c38180b50ad6 0x150c1f782cb1402 0xc84271884d0672 0x23840f9861112de) (w 0x27ec0388c791602 0x1bb463a863318d2 0xac00e89890046 0x3e46f8027001e))) (q (q (w 0x26437082fd038d 0x28a4153878910b2 0x34442758235100e 0x7609d86bb07de) (w 0x744a186291235 0x24ec532858d1336 0x1ad432f86d71102 0x304413585a903be)) (q (w 0x23a4463894d070e 0x1bd41ad835f069e 0x237c27182d306c2 0x255a011c729001e) (w 0x3c011802786b6 0x7419a40238e52 0x247c15886a30cbe 0x341205acaf111da)))) (q (q (w 0x219442c87b71452 0x17c20cac6bb0dc2 0x63c31f84b3033e 0x71c0e18a4708ee) (w 0x2064412878910be 0x1f0417f8239100e 0x16a41f78d1109d6 0xcd42f4813b03be)) (q (w 0xac405a8371032a 0x16a44ba86a3123e 0x4ec1b388cb03be 0x2bc432f828511da) (w 0xb5927a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,9335169511109119631413),(14,1459077945862075233953774239084417591537057156791919706143),(15,628943362175325446270681645182),(16,8523817067),(17,626472621138400783105679695959),(18,515044718053547161499015979150),(19,1144053406526062644),(21,139654621298785),(23,108313439338637),(25,896324638145159302),(30,9150346227176985780309),(32,13208400238163494363143),(33,113944505377854945593819144),(35,130868802688602808906743815),(40,1376313),(42,999917878961823879),(52,36574286079809939870818329),(53,7969714099905612619911),(56,16979255381),(62,140204712886477),(66,386578382959305066760764996040463898279953),(67,16643981414),(77,389300641935207681905832873525591345864708),(80,881479806750249132256358195236),(84,959372835650085017),(87,819738703185846329),(90,190836765905649598355696402442836943352246176942841908),(95,7047444454062500708488),(97,1108016912255041711),(100,34437948213788567284579620017126147127201466007583),(102,299609902510841778938254368799),(104,761166616981053492),(111,77075773310452154306338839),(119,77078355877192155874402400),(124,9408979015303336558622),(125,5172640916112369621643396392583324),(131,9408947467565487456367),(144,93696104730989123407650835),(145,126035128804232467466305562),(150,170160459355746392675480257242075184529430),(154,232759326963731770060076130335),(156,540425225560827177691266369660657659428868),(158,1139547058119573532),(159,212945636025492529259076435972),(160,9371662145907978174590),(163,1139516819939516569),(164,11275329657),(169,9297983259302731743356),(172,756690509506453525),(177,886453928529969479759222456326),(178,99135496273106796059697160),(180,1062180966673711016581578301465),(181,1031445275377049801),(202,2454458792543970109269408689348630),(205,9408830389920510238877),(206,9224371956933029240979),(213,20106966993339410438435298285250125849),(216,1121513417351692441),(217,37056632180424777868648959363538632844),(229,1148557009710751925),(230,122607224676495),(241,693273021577870709375000322068),(243,711654512695975969),(252,2393564522011522253543272276533273),(253,725166955476254736),(255,7261734063094273935462359599194150),(258,2150175606465360032561456377667590),(265,15089819494550180372486),(266,1324114368627269638),(269,77078356052838589461323934),(272,881501563836122166201543983108),(278,119860593524904),(280,1130507972356915350),(286,9408947485158948462749),(293,1040437629076996246),(300,77077544414117043620905126),(303,2576098778990725875606413187129375),(304,1806001728584532012),(308,7969952812676565639318),(309,12483674284),(313,4575283464424686755886),(315,76472564846848630387450009),(323,7261409682904374318847212336398385),(324,2454463750953698923570775552622628),(328,74357129233564152391721113),(329,130870278536229392593764366),(330,9408979000460064317536),(332,13245176624473392578580),(334,113260906135695),(347,7674633752569565028488),(348,106115355779241),(350,1139516820879040657),(351,11474406295234796896294),(358,140204712665271),(359,116011228913830),(361,140204712976577),(362,15052948535398095282194),(370,9371648620261259255829),(372,1387139475112755220),(375,9150287705672744869909),(376,2039904),(377,9150274193224595308596),(383,1022569605757963434225983496247),(386,12483698857),(387,93695551342177711003418671),(390,869299193499558033),(392,1148557009912316094),(394,104465886920854),(398,103366958029716727928602697),(406,1116998264529788953),(413,85837127659288651670724628),(415,15643388447749059264538),(419,9224480046622017315003),(422,9408978987814740557854),(424,12148129949),(433,2531609),(436,140204712583325),(439,138550546129052),(449,106115691372716),(450,106115691282591),(451,140200686117036),(458,9372053975570247237780),(459,140200551833772),(464,631425893670432554441829171358),(465,11363649243757330972717),(468,139102449369175),(473,1491011),(474,869295344739131545),(477,548888),(478,108311694327940),(479,109411205955716),(480,116008275722372),(481,124804368744580),(483,11363577186163427287069),(486,1148557005482795180),(488,1148538315932745878),(489,140202632208556),(490,9335047910077265846336),(491,1906764406487333341657515841339414),(494,8449599694789079015572),(496,1031444175731146949),(499,1026932878649892996),(501,9408843892471847182400),(504,1906764406487001300251543007838215),(506,262474421489161483201370275844),(508,2039880),(510,8523368657784919367830),(515,103367511418528140332621849),(516,963883583378350223),(517,1035941177416278150),(518,1035945575462789254),(520,103366958029716727928528918),(531,2118819909633285760036357376968291669038538772),(535,77078356160939276384059550),(536,15053020595190753755202),(538,112709740839044),(540,107598678045237394344058916),(541,113809252466820),(543,1072182108116898856953969025053),(544,120406322233476),(549,702645111196655637),(551,1107991623487627433),(556,126035128835749417312296977),(560,972894631594926228),(562,959367338091946117),(566,1906764406486890619787100750528532),(568,13208400238163494838351),(569,1148557009710866622),(574,140201759989950),(576,9076770979996205965462),(586,959366238378991749),(589,2039915),(597,102762974748767778006278212),(601,1648386740299874350),(607,106115624149152),(612,12544200349672429617172),(614,140204242903217),(615,940872212773703600151911235604),(616,1148524019664019609),(627,13208364209366475923529),(629,12617996333166656798742),(632,1139532216055480488),(634,77078208505924642261098677),(641,999917878962077846),(649,846786653761943454492976930847),(670,16711868617),(676,9150287688079015387221),(678,124825649622825824359596054),(681,13872636160400052387893),(682,76471679358049257768853529),(684,140202632265839),(685,7969952819276588228756),(687,1040435979809603753),(696,138549740380257),(697,855784545856987271),(698,933433389199257004003780124697),(704,136903493222486),(706,100064081944630),(707,140204712886445),(709,824258248953725061),(721,255046177048825345263880806473),(725,16711483494),(728,2089306092920198438523985977458713),(730,693273021577830176428665282580),(731,35365138971325671097548822),(733,1148539963723727029),(736,9150589481488032718968),(739,7969961827575153287318),(742,138549740183617),(746,2150128559605231334346751075393563),(748,77078356052833091903062164),(749,102762421323924269040902169),(751,1062963875161702575),(757,15436906723),(759,9335047911177784303785),(764,13134604253569554685988),(767,65289853518031261835501716),(772,1400686010471735349),(775,139646366326880),(789,84931392511760914035556374),(791,1603345246199783492),(793,9408956492908697215096),(794,1387175209375014932),(795,119989023840511190087385094),(796,6494042136800291659911),(797,549710667369995835210221011076),(798,7969952790685863182469),(801,54408155911284314405404804),(802,1639378441399271468),(808,1135037413527748780),(811,314470321470415540720478142508),(812,1387155418165714969),(818,484581366350121286672230124211884259655716),(819,1144045712428294318),(820,1117012018962178200),(822,999917329071923353),(825,11437508280944943357974),(826,11437373169657520111635),(829,1693419986250817589),(830,102763085514801162939441172),(832,9076770979996407218326),(845,1751936540138848260),(858,1148557009710751934),(864,968391028141875336),(882,32039670540121858879045636),(883,1148524020133937302),(884,1148557007630278815),(885,13208364209366677250121),(894,139104060407987),(899,31133566511758590756855830),(906,981897982156251301),(911,140203706269886),(924,1769950938648330244),(925,102762421346446116274118676),(926,84629271876933285769805832),(927,1787965337157812228),(928,314471832406338143370275766292),(929,126033025614159698469126149),(930,1823994134176776196),(931,1842008532686258180),(932,7748447747163028619411),(933,75264118773201901591314632),(934,9150233644883486449689),(935,869295345208893585),(936,3514653),(937,3547445),(938,109957136179285),(939,14499618272979467206722),(940,21763099804354644795244548),(941,76773025234156882953797758),(944,767558489734897463723427094553),(946,3481873),(947,102763306808175503287689289),(948,14942340130748496445506),(949,138546988916832),(950,4464643537327549227033),(954,3514649),(955,3547417),(957,9297920205609078169724),(958,1040432131183288470),(959,3416349),(961,9371635122109512581172),(962,3547421),(963,3514655),(964,3547423),(967,3252519),(969,1783483730447679532),(970,126035018231867610875183154),(971,1819512527466643500),(972,933434598162037657476048125972),(973,124825391341390493196558374),(978,2353026939601072314785845666693188),(979,3449141),(983,10367592617771425742868),(987,3547447),(989,14499708363666732302394),(992,272377942098623962375451623446),(995,3547457),(996,869278299288141848),(997,6937351633872806237982882082660359),(998,9076653868810755031091),(999,65969876167093161339265914265216925700),(1000,981901280825409620),(1001,56494340006368608151984496294695583748),(1004,3449161),(1005,3481929),(1006,2941257),(1008,864771401797632064),(1009,1134987379439861884),(1010,14610298737421724516418),(1011,1143994578694602878),(1012,963850593599782998),(1013,819735405523927094),(1015,76170370389032406965518484),(1016,80273342496864),(1018,2941269),(1019,11363649243757330931732),(1021,3514709),(1023,102762421305909871135760404),(1026,10367466530177341243400),(1028,981897982156111924),(1029,1148553159809269919),(1030,9335169515514951745656),(1031,136345885007957),(1032,105015844151468),(1034,1139531116745236680),(1039,3514721),(1040,8744747601617900683469),(1043,126034501646459158531842116),(1044,9076667379610442629270),(1045,3481957),(1048,3383655),(1050,3481959),(1053,37480722203628425615786028),(1056,74961259836229473207877752),(1059,419247152002633911266214393359402937663492),(1061,1117002664724062233),(1062,136353804632183),(1063,124826092412252981700476978),(1064,1117012568181407864),(1065,36573253062146761549062175),(1066,9150409303414520447096),(1067,93694961046367352297766943),(1071,7140034650084506912286413966475296),(1072,36573991003988746660413476),(1075,99135164200190471121190920),(1076,93696437038111870624899103),(1077,9408969986663605567636),(1078,136350784225382),(1079,1148518522240204950),(1080,74357424264358147099312296),(1081,3416445),(1082,623987674226953477861527462021),(1083,9408979025202767323295),(1084,3088695),(1085,3383679),(1086,122609909473438),(1088,5172640918530295052364094549393566),(1089,631425892563591892767578857630),(1091,103367511432038939214929939),(1093,1148524019194241177),(1102,17614360195764928077432756408097587204),(1103,959350843269759072),(1105,1387190606967005237),(1109,1148555360443285599),(1115,105561505865824),(1117,16643981384),(1126,990910129817165977),(1127,14647012062339038109700),(1135,6510288983),(1141,1139516820409344160),(1143,1148524020133838998),(1146,1144031963700273247),(1150,9335047911177784402081),(1155,29319587378422851043532808),(1156,93696104744499372198453273),(1158,12101501001654058819601),(1159,126033763704625419824570388),(1160,28317776302989068642133190450579977017154502541316),(1161,1148557008100057269),(1162,9408965512753543741599),(1163,77078171553884201188122744),(1164,1139531116745236676),(1177,299608089085074744311604781076),(1183,959366238378950809),(1184,1004424227301474462),(1189,58336611337101117405700117),(1192,1148557009173799084),(1197,1148555358362910895),(1198,1144052852139696193),(1219,7933005268139210096788),(1223,7969961814377993674887),(1225,138553766912117),(1226,1144036914724708510),(1229,125356406153333),(1231,977398225181523992),(1232,1107986124788383891),(1234,1116972980930379896),(1236,140200686117021),(1238,7221082576900328431832662411092066),(1252,1040435979809603750),(1260,6494015113553259995269),(1267,9408830375071331418176),(1289,990910679573217413),(1290,954873080286290009),(1293,117661972242521),(1295,3416421),(1296,1906764406486890619787100750528520),(1297,12618009843414641926169),(1298,11363739315200122454036),(1299,9408812373322977894598),(1300,3383639),(1302,3383607),(1303,19607897943394122334570776875350802452),(1304,314463369482712331315556114457),(1306,140203706269907),(1312,9335115471769868869780),(1313,93696104730989123407880214),(1314,93694961032856553415680031),(1315,140204713017564),(1316,287233222348656069942127542292),(1317,9408839395470833500310),(1318,1148536116774953113),(1320,93091568007182266614915097),(1322,7969862721992052097160),(1323,13208400242012121243718),(1324,977365239832674376),(1325,8117540287063797440665),(1327,2352987311010934225596850825756684),(1328,11400380605616900931616),(1330,140204712960220),(1331,869283249036984350),(1336,977365238222061640),(1337,977365238222078024),(1338,13489864800),(1339,8053850184),(1340,623997346740324037168890609694),(1345,9297870650066969813079),(1347,3416405),(1350,124522938512046053061689376),(1353,103367843513964111937658905),(1354,968378385771675798),(1356,2793757),(1357,2352987320683521518249789710565388),(1358,2454411750822624829774249354067988),(1359,1139528917520589001),(1362,30830043577577798159613956),(1365,16711876791),(1366,968384434159108228),(1367,3088693),(1368,9076798003793396162710),(1369,1148522370866495638),(1374,3416373),(1375,99437395542479395497361416),(1378,977365239832690760),(1379,37480722203628425615786021),(1382,725165861937872960),(1385,123314344747336099095494722),(1386,9335052421375286984858),(1387,1107986124788383795),(1388,14942159953224739758086),(1389,17114800344),(1390,36572293687334791498874900),(1391,103367622126017478889357334),(1392,3121509),(1393,954855486489567305),(1394,7969714102104837128325),(1395,11363716812595349856276),(1397,1148557009711120606),(1399,12953493678),(1400,16980025518),(1401,11363716797751875772452),(1403,1040449725718405270),(1407,93696104730989123407880230),(1408,16979968157),(1409,9924825742699498405954),(1410,3514711),(1413,9335160511064878760114),(1414,102762273731957281459183645),(1415,8412616123095850721344),(1417,841837009926003066741935742996),(1419,9408970003708250800286),(1420,140204578291884),(1421,1144036915731349662),(1423,232759326963731764562383650841),(1424,3514697),(1425,1866199586675050582155596822396948),(1426,106114684543133),(1427,29319587378422851043532822),(1430,1785050137593111554417577196421128),(1431,99437395542479395497345032),(1432,756683907134595081),(1433,105564391596129),(1434,864776896871931929),(1436,215427259092119380839597580313),(1437,1785067471473744751977227037753366),(1439,19275672138467955724196192034754838548),(1441,864791195288018969),(1442,1135026966690889852),(1443,1148557009711120574),(1445,1107989974219931699),(1446,1144031964371361887),(1447,9224480046622218576019),(1449,1148524019664150688),(1452,15200513477489243766852),(1453,972895731307806868),(1455,102763306749625409193877524),(1457,869299193835159697),(1459,841837009925958029095454613524),(1463,262463237744553761983627837444),(1465,693273020434118520415205924886),(1466,9298059812248247607377),(1467,9150553435095270719608),(1469,106115020210300),(1471,12953436317),(1473,9372081014208897974367),(1474,1139516820879122592),(1477,140200686035104),(1478,869295345208918173),(1479,106115154313373),(1481,972894623742074901),(1483,1148555359906619582),(1484,77078356079876674463203382),(1487,1148524020133937318),(1490,9408911461310067622054),(1491,12101951369863938777096),(1492,968391031027835033),(1493,1035950523265114246),(1494,1148557009912447198),(1497,108203214782563296289038374),(1498,693275741697858329887904022548),(1500,12544222866020157857817),(1501,140204712583349),(1502,1107986125795221654),(1503,13208400242012121243686),(1505,13208332683068834390054),(1506,13208413748962578186278),(1511,136905774579814),(1513,16980123822),(1515,9150539889658148102169),(1516,1148553160883159219),(1517,7969952822021810364549),(1520,869295344537821334),(1521,1144053406526062620),(1522,9298185943824139460677),(1523,140202632265903),(1525,7932955736241568268438),(1526,1866199586675050582155596822380552),(1527,8117540287063193264261),(1528,16711868629),(1530,119860593524832),(1531,9261373529272213880982),(1532,1148555360442638431),(1533,1144034165945630846),(1534,1148557007630352543),(1535,1148557008100319422),(1537,693273021504043187489376247827),(1538,77078171589914098054824056),(1540,1148557007630377119),(1541,9408812373322977894601),(1543,981897982156210240),(1544,12953534641),(1545,76774722469722402436710526),(1546,990910129817329812),(1547,614083549412826601206813065336),(1548,869295345544536231),(1549,140203236507838),(1550,1148557008100057247),(1551,262470492037476332790507159556),(1552,1148539963723669685),(1553,36574359871289835611430932),(1555,140204511649982),(1556,106115019800604),(1557,2454463750953219119042885543182344),(1558,1148557007630295199),(1559,64986846921532349673291806),(1560,9298163434072474353694),(1561,13134604257418516668484),(1562,990910129817288852),(1564,108312969494662),(1565,16711680064),(1566,959366236768223379),(1567,13208413752811003355174),(1568,968378385771700374),(1569,76170185763930494244798588),(1570,138551350992993),(1571,8043748802220925706372),(1572,981902380337037398),(1573,12618036865012607426579),(1574,250093509127236798688449036308),(1575,9076798001594171441302),(1577,9335169515514481582200),(1578,1148553159809441964),(1579,1148548761762930847),(1580,99135643847059385736036357),(1582,68916741670855888258367620),(1583,136354877857879),(1587,138546586058817),(1588,140204511650014),(1589,138000857333908),(1590,125731864331660682236395552),(1592,959376134184804486),(1593,1148555360443285679),(1594,140204712829133),(1595,7674633752569565028492),(1596,140202632143007),(1599,102763306749625409193877529),(1600,108203214751035350655295561),(1601,13134644785966536564809),(1602,1117002665260949529),(1604,1067478469435760772),(1606,767558491468895913001336619015),(1607,933442456991602956602330890262),(1608,1765480330611507246),(1609,9076667379610442653865),(1610,1148538315999994054),(1613,1076486768202145926),(1614,16711868569),(1615,16711483492),(1616,1648386740299874343),(1617,3088737),(1618,8523368657784919343254),(1619,9408965512751396282535),(1621,1148555358832697527),(1623,139105000005852),(1625,4990042280206309504225034221305990),(1626,139101174423712),(1629,7969862721992052097172),(1632,9408965501757622247602),(1633,13872496543861586698265),(1634,119857371906203),(1635,140201625632927),(1637,1148557009710604447),(1639,767558489956258394258014412822),(1640,93696104730988573517668377),(1641,136905708183705),(1642,93696437024583479422345241),(1643,9076798002144061571207),(1644,8191327264457945718919),(1646,9076770979996205637767),(1648,693273021061321329719944331281),(1650,1139528917520195737),(1651,6752269527285920596103),(1652,1130525566757953671),(1654,968373436022988947),(1655,1071986467646464175),(1656,9371914347487110922366),(1657,9076798003793396162695),(1658,62871706577752443885592712),(1659,7563957791726800871560),(1660,1148557007630229663),(1661,1148555360645005502),(1667,1022566885453503855081363529753),(1668,1139548159443722414),(1669,693273020434118519865450110998),(1671,2454463750953219119042885543182356),(1672,255046176938117856474140295190),(1673,74356907868128918665355417),(1674,103366958002694580072947734),(1676,869295345141883030),(1677,103371385356380809277882390),(1680,116010624778388),(1681,140204712976574),(1682,140200484135007),(1683,693273020434010430175254290440),(1685,1148557008100040863),(1686,1107989974488637606),(1687,15348236069760230162488),(1690,139650191532151),(1691,1144050653183541345),(1692,954873083440341017),(1693,139654889152609),(1694,76169447894173591700185185),(1695,139653412757623),(1696,628943057656109432571634589716),(1698,105565197295772),(1701,11363577186163293044765),(1703,11437373172956055117849),(1704,869283245211238424),(1707,693273021504043199033845661704),(1708,767561211847313592031891472406),(1709,765073542712670575809599315990),(1712,11363446580123690835993),(1713,1148555359906750654),(1714,1022566885453503851782761398297),(1719,7969961814378463568008),(1720,869283249036984348),(1723,968378385771577497),(1726,1035941177416278159),(1729,13134604254669603110948),(1733,106115020234921),(1737,139646433468537),(1738,139654889193593),(1739,11342184520),(1740,1148557006153785504),(1741,140200686117045),(1743,1148524019664027805),(1747,1148524020133920928),(1752,6711672904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138c44082b1123d 0x10444bc419f8cbe 0x217c40c861d1452 0x26044f3819f052e) (w 0x77c2d486f5016a 0x23b409d83671196 0x2d649e8af10cbe 0x67e4c18617123d)) (q (w 0xf344ac40b5816a 0x24f40158365016a 0x1cd400788df0046 0x170c63c40238e52) (w 0xd7c1a7880904d6 0x31d41c98cc706b6 0x16dc64786e0816b 0x3c05a80268393))) (q (q (w 0x34aa05ac0230e52 0x24f40158c7507d6 0x3c39a8023016a 0x137c2a28c888047) (w 0x2d60888a5b092a 0x3640f8c66909b5 0xc9c683876f03c6 0x299452380b5117a)) (q (w 0x2d1c44086910d26 0x25bc47f837709c6 0x197c1a983051776 0x296a10bc95315e2) (w 0x13ac25383ef14b2 0x2764644422389da 0x137c05a854505ea 0x307a05ac11114b6)))) (q (q (q (w 0x17d44dc83c9079e 0x86401c846b0c52 0x24fc24a89a510a2 0x2d434e84b9096e) (w 0x287c0e1818f0326 0x88c40388010f12 0x268c0388a470c7e 0x31d41b388e11402)) (q (w 0x25bc09d84e3109a 0x17a41a983051776 0x2d64a9861f13e2 0x127451484111371) (w 0x203442f85ef1032 0xd9c47081df0b52 0x26e20e1c353060a 0x18a4111c89700ce))) (q (q (w 0x28d4428847b004a 0x5cc06c81f1096e 0xc9c683876f03c6 0x70c05a88bd041e) (w 0xd9c47081df09c6 0xddc09d836518ea 0xd4c1828bbb12de 0x85c150829b0cbe)) (q (w 0x23fc2d48989126a 0x24d4436895315e2 0x3c4a988df06b6 0xd6c01540258046) (w 0x8c4a98025016b 0x18cc6954025801e 0x3c011895318ea 0x8c4a980b5004a))))) (q (q (q (q (w 0xe1c35a400f801e 0x12dc34f402386be 0x2d63658022804b 0xf041a341c3801e) (w 0x34003800b0742 0x78e21786ed0b9e 0x239c49283ef0269 0x40c64484de826b)) (q (w 0xd0c170836b000a 0x12dc2c38a470d3e 0x186c2f581e30b1e 0x1b2c37686150c4a) (w 0x3ec21741e398ea 0x13c468440fb9a46 0x78c1b48d4501f6 0x3ee37686cb09c6))) (q (q (w 0xdac0f1c3430d3d 0x12dc53285870bd6 0x1bb4691842f0b1e 0x3ee31380fa842f) (w 0x8ee327827b0ce1 0x189c4978135123d 0x189c48e86250c2a 0xd0411d836b06d2)) (q (w 0x11ec2cf86cb08e6 0x70c07d865d175a 0x85a07dc8df001e 0x4d65a3865f1602) (w 0x246a0e1c47b0475 0x3c07d82178c4e 0x23140fc88a081f7 0x9ac1e081e283f3)))) (q (q (q (w 0x17ac00680070016 0xc446918cc70b86 0x34243658ccb0dda 0x31d43768a650b0e) (w 0x8b20f1c6cb1996 0x78c2c78c75198e 0x92632e88768477 0xa5e1cc839d05c1)) (q (w 0x1a7c14b86270475 0x2c1e186cb0782 0x92400686ed000e 0x3c63a81e30b1e) (w 0xe7c68440fb81f6 0xfbc12f41e38dda 0x14449c88e7124a 0x247427188f5125e))) (q (q (w 0x151c3128aab0c2a 0x30441c283b08477 0x8041af834f0493 0x249211dc23b04bf) (w 0x1894514892f1526 0x4a4685876f0c2a 0x239c02888c51142 0x47468842979272)) (q (w 0xb8618b8319046a 0xa5e11d8361052d 0x1b242718b4d03f1 0x20140ba41f986c2) (w 0x24bc033849907de 0x189430a8889124a 0x228407481ef057a 0x7e402888c5123a)))))) (q (q (q (q (q (w 0x246c11d829706c2 0x7e607d800f11be 0x3ec0fc8b331271 0x7e655f842081f7) (w 0x3ee007862701f5 0x2cec1858685057d 0x1b2c66988a08477 0x72a14bc1b11182)) (q (w 0x9411641cb8d96 0x12cc184846b0592 0x1edc5a3884906e2 0x201c329828d15b2) (w 0x13ac3e0846d1a22 0x4bc36486ed07e2 0x17ac1f782fb0766 0x9649685e90c06))) (q (q (w 0x167c2d4891511cd 0xafc30d8024857f 0x31d436586ed118a 0x2d0c1b38b3506ca) (w 0x249417d82970396 0x2472012c5ab0c4a 0x8ea012c0251776 0x24e20e5c5b10d12)) (q (w 0x3c07d88df004a 0x1cb41ad8c3a804b 0x189c07d800f004a 0x14744d9400f801e) (w 0x3ee007892a804b 0x6ae2dc81d90355 0xd3c5e98c110bbd 0xa541cb81348477)))) (q (q (q (w 0x2baa09acc750dae 0x197436b89510386 0x215c07c89e28387 0x287c2f886870bd2) (w 0x1b84432885b0f6e 0x296c26f850d078a 0x3e635186bb0222 0x65214ac5cb18f1)) (q (w 0xa5e09d85b906fe 0x72050c6770141 0x1c7c2868a710b3e 0x220c4f1896503ae) (w 0xb3432f8d99070e 0x1a8c03884e305a6 0x51c47b82c313c2 0xdfc429401d84c6))) (q (q (w 0x51c47b827712ca 0x8fc1c1831e84ef 0x21a42768965023a 0x20bc41287b71452) (w 0x185c4f185e90be2 0x1a74253863f078a 0x136c52084e10d22 0x278435186bb04ee)) (q (w 0x27b42dc82631292 0x9de0a388f7003a 0x9dc15fc51d1b2d 0x43c119863884ef) (w 0x98c1618277113e 0x1a440f8427797a6 0x6aa182c02305fb 0x25920d5c5210d76))))) (q (q (q (q (w 0x90c11f8d410596 0x23dc1c280ab054e 0x3a45fa86610356 0xd8438088d70c9a) (w 0x27b40f88697096e 0x98c16184e3060a 0x22cc290894917a6 0x308a0d5c9e904ee)) (q (w 0xc1629086bb0596 0x25941c18555084d 0x98c4f086a3060a 0x2524290833117a6) (w 0xd8446b43058d76 0x22cc0d580d9060a 0x6ae1ad89e904ee 0x23f213bc325052d))) (q (q (w 0x8fc1c182a708fe 0x198413182c3170a 0x259415f8276852f 0x1a8c00e89ed052e) (w 0x16542c78bf513c2 0x2f4c0a388f71292 0x9de1c98cc6803b 0x259461f870b1a9d)) (q (w 0x8d4121823f13c6 0x19841c780ab054e 0x2f4c13b89ed0586 0x216447b87b71062) (w 0x1484661806910ca 0x1aec4a4801d1166 0x166446b89e10d46 0x3c2ca858f17ea)))) (q (q (q (w 0x27a407d81ab06b6 0x12dc4d6401d801e 0x331c4f18bf50bd2 0x228c47b81e31a46) (w 0x1edc3a98a1f10ae 0x1aec370886510b6 0x291c31f8c750d46 0x259415f82cb065e)) (q (w 0x27842718949026a 0x28d2034c58712fe 0x1a8c07c81950b3e 0x2bc432f8a470c7e) (w 0x4ec1bb82bf0652 0x1a4077834d12ca 0x26ca034c97f13c2 0x210c31484b30dd6))) (q (q (w 0x278c11c82370e72 0x172c1b88c6915fe 0x3cc07088f7198e 0x2664165863510ae) (w 0x27b423586ed0d76 0x21943a987b7065e 0x1b82055c8591062 0x70c4b280ab057e)) (q (w 0x1a8c35d8949065e 0xe9a055c9ed12fe 0x86434382d10cca 0x1edc50f85d910ae) (w 0x216c2cf85b30f8e 0x1aec370819510ca 0x4ec57882850d46 0x77415f832906ee))))))) (q (q (q (q (q (q (w 0x444077834d12ca 0x235c5fa846b0156 0x266403485990b1e 0x27b463a897f13c2) (w 0x23dc17e8cca80d3 0x1edc46b89091602 0x308c43280d901d2 0xccc4f086a30dc2)) (q (w 0x252416589e91166 0x161c4bf813512ca 0x129c68d8a348157 0x216406c8a2903e2) (w 0x1aec27186e11a1e 0x25444b2812f0a42 0x2bc446b865f03da 0x138c2c380ab06ce))) (q (q (w 0x14844f086a30d76 0x27a44bf88b30666 0x3a449989648157 0x7b429089490386) (w 0x9bc3cb40e192fe 0xe9c34382d10cca 0x23dc1bb8909080e 0x27944cc8285052a)) (q (w 0x2b64578846b03da 0x287c51481730f96 0x21643e387b70eee 0x1b84687886510b6) (w 0x148435186bb1332 0x259409781ed0666 0x38432e836512a2 0x16642c788d717ea)))) (q (q (q (w 0x31d403488b30156 0x744bf872b13da 0x3c4f480fb13c2 0x163c2ca8bf4803b) (w 0x3ec30f801c80d3 0x2ae0748634803b 0x386290851d1159 0x72a077c2d116dd)) (q (w 0x28c02d40f9825e 0x15341b885588147 0x3ee09788590aea 0x7209ac0cf0231) (w 0xea4007c00f05e2 0x23cc2d480c8803b 0x251428b8991028e 0x1c416989c506b6))) (q (q (w 0x167c56f40c9801e 0x324457812f01f6 0x20c43758bc3051a 0xc9433d88591452) (w 0x741ad89450d76 0xb4c4e283ef0a2e 0x1ca44e7873512f6 0x2582064c00f00e2)) (q (w 0x1ca44e780c9059a 0x3c038873512f6 0x272c313801c8193 0x26bc4e189c10192) (w 0x7430f800f00e2 0x28a42cf84ea801f 0x326097885901f6 0x3e00e8629001d))))) (q (q (q (q (w 0x9200ec2b517a5 0x18fc43040258a32 0x51e0f785b481f7 0x6ae1db83b909d1) (w 0x4ce3e781330271 0x4e631886eb13ed 0x2f0c3ab828d1921 0x32209cc1390dd6)) (q (w 0x4bc5b941c387de 0x3b406e87468397 0x66e25b819a83bb 0x343a0f1c7831181) (w 0x1d6a0f8c33101d2 0x1284003428d8202 0x19462c4295893a 0x1534181860c852f))) (q (q (w 0x1bc3f842bf9062 0x1cfc22387e485e3 0x27a428b89b885fb 0x20403187428607) (w 0x18e10f83cf01e6 0x1cbc4c282cd1409 0x28244b589e50e6a 0x3cc24d8a0081e7)) (q (w 0x860108a0081e7 0x82446e4305993a 0x1fec4868bb9112a 0xf2c317882d1642) (w 0x27bc4da89c70d5e 0x186c3128cb517e2 0xc7e4f2872d130a 0xc7c502872713c9)))) (q (q (q (w 0x10c370431f9172 0x8618f80208087 0x6e60dc81bf02dd 0x275c07983050041) (w 0x2b9c265402192d6 0x149c078816e81e7 0xc1622b8088837f 0x343a18fc6c319a9)) (q (w 0xcac4ac4335824e 0xf2c61943398666 0xd360338042868f 0x7c21a7c4830ce1) (w 0x1dc455e82ed0cfe 0x24a21a9c33102de 0x344a1b5c92700e2 0x1c43e8438f8dba))) (q (q (w 0x21e457f43999892 0xea636a8aea873f 0x2fda1dbc52d1a1d 0xf0e38083b98d1a) (w 0x3c1e4c7271419 0x66e2c8819a879b 0xef21f5c4fb0819 0x5ba1dec15f02ae)) (q (w 0x3e21f8c173002a 0xfde364823907ee 0xe12203c53317ad 0xe2c54a440d86be) (w 0xec00c86e4884b 0x5bc0ba84c90996 0xec416e8c10884f 0x1e6c40c442f90e2)))))) (q (q (q (q (q (w 0x15345fc84ea8887 0x155c09c44459452 0x28a44188c831a2a 0x1dc43b7846f143e) (w 0x147c510817303f2 0x11be1f785e90c06 0x96a178c07505e1 0x3c4a344738586)) (q (w 0x19b45d5850688ef 0x14ec25a86dd02a2 0x124e1f6841a88ff 0x39431b449588e2) (w 0x8e41f9860c8937 0x102c285449d8d8e 0x1c7438f86970cba 0xc9452144b98daa))) (q (q (w 0x13961658cce89a7 0x3302278c1e5037d 0x3c50644f385ae 0x98c1c8836c89f7) (w 0x43c26e45098682 0x150e06e87388a3b 0x151e4b982cb1899 0x2a1c50f8439098d)) (q (w 0x189c50744398d5e 0x155e2ff84dc8aab 0x2dfa2aac5551271 0xa340c245598566) (w 0x5ca0a0c1410312 0xa3603082390c56 0x1f9a0a3c51b028d 0x24e20aac15502b6)))) (q (q (q (w 0xb74135458d8c4e 0x49c6ad45b19052 0x16d60748331144a 0x15522dbc6dd1051) (w 0x358447245cb9b26 0x17461ad836112ae 0x304a2ecc61f1271 0x164400345dd82ae)) (q (w 0x14d466145df8b2e 0x14cc19586e08bdb 0x1b744b989871182 0x27d435183fb0a0e) (w 0x1f9a2f7c3fd1a7e 0x14141ff869301ae 0x136c2b085630a06 0x287c42d85ef0e2a))) (q (q (w 0xf644ff85e90bee 0x1a8c25a821907fa 0x27b401a83c513ea 0xf6601a84b518ba) (w 0x27b21fec03518b9 0x216c37085ef8a66 0x27fc2f485f7143e 0x18644fa86a30432)) (q (w 0x34d4460832b07fa 0xf641de8cf112e6 0xf6601a83c5096a 0x17dc2f4861713fd) (w 0xcac370885b143e 0xef44b98d3507fb 0x17d628683c50d46 0x1a8c10c86bd07f9))))) (q (q (q (q (w 0xa221fec8c1078a 0x1a8c4ff8d3f0bd2 0x91c5f0802a8513 0x27d436f82190512) (w 0xe544ab45ff878a 0x101400f43958662 0xa242ff85d30a16 0xff44b986dd072a)) (q (w 0x27b421984370bea 0x14ec29b88c107ce 0x12d410c83d90a1a 0x7e01a83c513ea) (w 0x23942da877d12e5 0x40c06989571182 0x10143f38c710202 0x12d410c86d90a0e))) (q (q (w 0x240c00f84d5006a 0xf144fa82190512 0x78c56b8c4c8207 0xfa430582350bde) (w 0x36425a86dd0a0e 0x273c49c801f09aa 0x17dc41288311a7e 0xf1410c89ff0bd2)) (q (w 0x15542ec89f50d46 0x7c2f781e2872b 0x273c2aa85d91272 0xe542f4854687b3) (w 0xf144fa821913fe 0x176449c801f01b2 0xe561ec89cf0aaa 0x17bc3f381011181)))) (q (q (q (w 0x12d436c8507080a 0x40c1cac39509aa 0x176449c801f006a 0x8ca081c9cf0aaa) (w 0x230446683d984fa 0x24e400f84d7006a 0xff64e785550bb2 0x26344ab86dd089d)) (q (w 0xcac199833112e6 0x24e408183fd086f 0x8044c641038aaa 0x23040f18141065e) (w 0x27d20a0c9cf086e 0x78e1e286170512 0x135408181410729 0xd44e785d9003e))) (q (q (w 0x5040f185551272 0x135401a82190206 0x15542ec8939003e 0x17a46264103939e) (w 0x28b43c78761042a 0xdf43d1826d0f26 0x2894165823306f6 0xcac10c82e315ba)) (q (w 0x1a8c2f78d0e8283 0x76400f80d913ea 0x5044ab811511ca 0x240c3f3832b0072) (w 0x33c4b98d351182 0x4741de8cf102aa 0xd400f80d90206 0x15544e78a09078a)))))))) (q (q (q (q (q (q (q (w 0x7e49c85d913ea 0x9a081c6291271 0x1d4c06c821905d2 0x27d435186e110ca) (w 0x14bc01585550bb2 0x172c50884dd13da 0x40c4de84b50dbe 0x9e4e78555003e)) (q (w 0x16542ee848117f5 0x246426e84d90062 0x185c69f4115896a 0x155449c80270283) (w 0x55617183d8804f 0x1b8443287530ba1 0x1cbc0158a110432 0x14ec46089ed0282))) (q (q (w 0x1a8c36f80270a1a 0x15542ec893913ea 0x2ea44ab4027939e 0x50619583251182) (w 0x1b7429d81151b29 0x255a08ac14112e6 0xccc198898d089e 0x25cc36e81151182)) (q (w 0x24e400f80270282 0x365200fc555139e 0x155400f89df001e 0x9e1ef851c803f) (w 0x283c29781031379 0x164426d41038b1a 0x208c21f881a822b 0x78e31389368283)))) (q (q (q (w 0x85662383fb000d 0x462119c2a50161 0x12c06042898006 0x6cc18a824f053a) (w 0x9ac243866b0502 0xb7c38e871b15b6 0x80c438869905ba 0xb1c3a783b106de)) (q (w 0x6ce1c686150d96 0x8f214ec39118e5 0x81c6cf43958b92 0x2c9415a8b7e87b3) (w 0xff62ac8b8c87f7 0x179a21bc3e907a1 0x159434f443f88e2 0x34e06780d30a0a))) (q (q (w 0x11c664a8cf30815 0x121e0ae86dd0a15 0x1cfa119c48b0465 0x1402245c06500c2) (w 0x8a26ac4b50a76 0x255c49e84d78daa 0x252423b87290e6a 0x14fc36e829088ef)) (q (w 0x141636b8c548523 0x2652020c0411919 0x17141d444338866 0x11dc4a943a98cba) (w 0x1b5462a4477842e 0x14762028ca48a17 0x1b7416f81570635 0x15560878bda8a8f))))) (q (q (q (q (w 0x156610582c7018d 0x15a2144c0090511 0x3382019c4d90066 0xa8c575458d83ea) (w 0x16d6376871d1a12 0x2bda2e5c99f09b5 0x150a1dec3df077a 0x52c52a43df81da)) (q (w 0xd0413d88108a87 0x4e630181388ba3 0x2c2a2ecc72713d1 0x14d44d845dd8976) (w 0x38642589db01c2 0xbaa12cc6f304b1 0xe5c69645ef8d4e 0x272c03889da8beb))) (q (q (w 0x404087843a8bef 0x18060748d268bff 0x1ae45e28ca114ad 0x187620585068c23) (w 0xc0a315c3311aad 0x9e41824303804a 0x15e02b83ea860b 0x221a070c16701c1)) (q (w 0x57421243eb8d92 0xd1e3578346884b 0x9622c6c5310b19 0x14b431542598d2a) (w 0x72e19181ca8c57 0x72221cc3cb0871 0x6ac09941c98d8e 0x3e636280f88267)))) (q (q (q (w 0xafa0d5c6a703e1 0x1a941db41f18d8e 0x1063638040857f 0x212095c12b0519) (w 0x3a41a9408583b6 0xd4e1c1855e851b 0x1faa1dbc731117d 0xe3e1df83c1071e)) (q (w 0xb2c19186ad05d9 0xf0629489b2877f 0x1fc22afc6ad14a1 0x352a316c145029e) (w 0x57c5f5462f8ea6 0x18ce00788e28c63 0x28444808c571889 0x194c2cf85a70b52))) (q (q (w 0x19dc33c81c907ae 0x5cc0fa889887af 0x289203dc05d00f6 0x238c1ac895507be) (w 0x269c39c83f103de 0xe941c087bf0656 0x1eec302879482e7 0xe0425887bf09de)) (q (w 0x4bc362830102e6 0x7d61d282370a36 0x1edc27285bb12a9 0x1b840ca88650b3e) (w 0xe4c097832b0d7a 0x4bc0ca85a71422 0x16a40fa43018656 0xf744f941f58b42)))))) (q (q (q (q (q (w 0x125c2f3856b0bf2 0xfc406c875907ea 0x7944dd8d0f1856 0x5cc25384af07de) (w 0x7d41f584ed15be 0x44e689a7140a 0x1d4c11b83f7025e 0x28a442d8a1f10ca)) (q (w 0x1b84431881f10b2 0x7d6394832b0d7a 0x19121c0c61f1325 0x17a42f98d8308a2) (w 0x20fc12d822b13e6 0x51c6158ad900ba 0x25541ac88e303de 0x1d4c50f82b915e6))) (q (q (w 0x219442d833704ba 0x8d41c086e103ea 0xfdc09786bd134e 0x5ca0a3c9370656) (w 0x19d42d385a905a2 0x1edc3a98d650616 0xa3c370886510b2 0x1af40a381c907ae)) (q (w 0x51e19583f7025e 0xe041808a830329 0x24dc097832b028e 0x5ce0f781aa828f) (w 0x1d3c0eb828d11c5 0x65616086a70762 0x9fc38d866b0181 0x1cac12d86431422)))) (q (q (q (w 0xc543f18049009e 0x21943a985ee83eb 0x27f410c86b90bda 0x7d4039861704b6) (w 0xb7c4aa86291376 0x1a4c164869905ae 0x25720fac98b0666 0x262c0fa83170dae)) (q (w 0x33c3f141f5858a 0x96c17c804900e6 0xbdc2a78c5c819f 0x8a400089cd0c52) (w 0xc5436f80cf0456 0x1b744ee86910582 0x6544aa40cf862e 0x14840fa8167019e))) (q (q (w 0x1b445068315023a 0x33e18b86dd13ba 0x1c720cac0011419 0x6520fac6f10b86) (w 0x1a9c579419583c6 0x5143f141e3864a 0x2a4622425d829e 0x283213fc9eb126e)) (q (w 0x9fe49b827f0c4e 0x27340ca8b9713b9 0x34f4622428d84fe 0x284432f828c8583) (w 0x31143948b7b0756 0xa3663589eb0582 0x284428585bf1989 0x31143948201040e))))) (q (q (q (q (w 0x12f412e8749044a 0x277414682290fc6 0xb0413f89cd032a 0x10e4636428d93d6) (w 0x8ac28589f30b3e 0x6544ee8219044a 0xb4431c8b7a85a3 0xb0c5ba88e30afa)) (q (w 0x1ca410582071422 0x60c0eb89eb188a 0x14a4146814f00de 0x9fc4e6819513ba) (w 0x2832146c6291376 0x6544ee828d193a 0x2772146c27f139a 0x9fc4e68195193a))) (q (q (w 0x2f942cf8a9c8603 0xb4412d861f00aa 0x82c1618a1116ea 0x27742be8c450e52) (w 0x42447180d9032a 0x43407f87e30ef6 0x2834294828d02fe 0x18a44dd81d70602)) (q (w 0x1564f5827f139a 0x15044f582c11419 0x9743bd80550312 0x2774146810d01fe) (w 0x15613f89cd032a 0x115437240ff926e 0x9fe1e584c90ffe 0x1d5c24588670841)))) (q (q (q (w 0xa362598843108a 0x21c2160c3e309c1 0x4a427540c38186 0x1cbc23b895485a3) (w 0x85e4a4821712a6 0xc0603381e11855 0x1edc42c8d591ac9 0x35f219bc12f10ca)) (q (w 0x117c04b43d7890a 0x98c15980bf018a 0xace39789d0812f 0x24a21eec62713b5) (w 0x1cbc4ef89dd1b32 0x27421f8c9d10e52 0xfc41fac97d0e6a 0x235407b863487e3))) (q (q (w 0x11565c5821688a3 0x19ea22fcaef042d 0x143426d439f873e 0x216c31a86e101b2) (w 0xc944178a1f0ea6 0x5fc61188b088ef 0x137c26c80d90a1a 0xb2c23b8c33078a)) (q (w 0x254435c869112c6 0x18fc32f89d50046 0x161c5238bd305a6 0x266c4e9821707e2) (w 0x1ca44ef835b14ca 0xd8422842d393a2 0x21943a9835b042e 0x26fc1ad82170cf6))))))) (q (q (q (q (q (q (w 0xb344b184519436 0x274439489df05a6 0x11de37f823a85a7 0x16542c78c4908fa) (w 0x1ca44ef82d308a2 0xb4e1f883ab13a2 0x277c16982cd12c5 0x2772169c9d10e52)) (q (w 0xbb2159c2d30566 0xfc607b82cb14c2 0x85a159c2b307e9 0x1cbc4e6435b86b6) (w 0x362c12d43f5801e 0x1ddc0a3807b0432 0xcac4f586e110ca 0x22fc29086bb025e))) (q (q (w 0xec203dc00f00aa 0x33c1ac82c3041a 0xc540a98055117e 0x119416b83570706) (w 0x3c4fe807b12e2 0x1ec311899280f7 0x3c1c0407b801e 0x2dec04c82a6828f)) (q (w 0x1c2c3c482c3038e 0x2a4c3e088070ca6 0x22644808b8303d6 0xc54067811d02a6) (w 0xd5c3198a110706 0xb5c2328359173e 0x15445f852109c6 0x17a403d89bb07de)))) (q (q (q (w 0x3c4fe861f13e6 0x1c3c257828c8133 0x13ac2778c4b08ea 0x15d4514854d1642) (w 0x1b8411b885910c6 0x25c4097832b01f2 0x26ec1f781470132 0x281435d89fd00f6)) (q (w 0x15445f8521134e 0x169c4f54055801e 0x1b8203dc00f1422 0x184c02a40999326) (w 0x3e61218aee819f 0x51e16b835706a5 0x39c4dd80650e79 0x1145528c290c32))) (q (q (w 0x269c2758d6507d6 0xcac09786030a42 0x11651480ff117e 0x96424286190811) (w 0xe443318723054e 0x1142cf807b0da6 0x2bbc1318285055e 0x26443288590eee)) (q (w 0x33c0a389710656 0x148435d84e301f2 0x11600780ff117e 0x3594508859f0b75) (w 0x2640e48859066e 0x8d44fe85210d76 0x3fc45f832b025e 0x11402a829b001e))))) (q (q (q (q (w 0x25c203dcaef0c3e 0x11402a807b1832 0x4146214045801e 0x1ee2be89cc80ab) (w 0x147204cc5c51809 0x21ac10b40cf829e 0x3a424c81fa81cf 0x2dfc0ba8421041a)) (q (w 0xd7c0d981d71662 0x9ac217876f0faa 0xe9411a829f0f36 0xb741f781670a3e) (w 0x180c06182d7042e 0x224a07cc6d7071a 0x163405a861b0366 0x1f0422285e90ede))) (q (q (w 0xb5c07c8315023a 0x16ac30183ef0186 0x1c4c329859f071a 0x65207cc6d70a3e) (w 0x27320a3c0710e4e 0x132a0a9c9dd032a 0xd8c30041c78af6 0xa6c12941c98abe)) (q (w 0x186c27a8c2083d7 0x16fc0ce8aac83f7 0xa2c44e419d8de2 0xc9435e84d30616) (w 0x16fc558428d8596 0x119c328429b8daa 0x12c0248314866f 0xd4e39789ba8097)))) (q (q (q (w 0x26f21c0c7291365 0x26cc1a98381059a 0x54c0228936859b 0x160c469404593ba) (w 0x52449c43538af6 0xb4e00782d28293 0x52616686290291 0x2c4a166c00f13a1)) (q (w 0xe0628d86ad01e2 0xfae35586a91385 0x1aac254850f038d 0x157a0e3c071032a) (w 0x1eac17644098ea6 0xb02217c6ad0596 0x171a160c0070bbe 0x366c5b144458296))) (q (q (w 0x1196364851288a3 0x249a08ac4b70229 0x28c2233c9250796 0xc8c517447583ca) (w 0xd8e1b183be890b 0x131a24bc32302de 0x129e254850f0af6 0x12c60388b670329)) (q (w 0x1bbc2c7803309b5 0x222459881648067 0x1ba409388e682cb 0x196448f8217176a) (w 0xec225bc6cf0046 0x49c47383930406 0x23141ca88e6898f 0x131c5918b2703ca)))))) (q (q (q (q (q (w 0x24dc399891f099a 0x1f6c4868889096e 0x1ff43fc87770ea6 0xf2c36780510992) (w 0x2494291861b125a 0x211425944b78c4a 0x173c06d848b08d6 0x80c2368a21118a)) (q (w 0xec437881d70412 0x1c0c028892119f6 0x24a41f7851f0b3e 0x194c30a892f07f2) (w 0xc2413680ee81b7 0x36c1b883870242 0x1f6c14b892b02ca 0x13ac40388030f6e))) (q (q (w 0xfbc3e083f7046e 0x2fc4494851f1a22 0x24c402889210d8e 0x186c49685e907f2) (w 0x1b2c2668615125e 0x1a6467d40db8b3e 0x14e449482e101f2 0x2aac1c6892b0a1a)) (q (w 0x1442cf80db123a 0x24b41fc8615125e 0xb8206dc6cb0c36 0x1c7c67d859f0d32) (w 0x2312077c38d0d96 0x2dfc41c82170812 0x197c27382c905ae 0x147c07786530186)))) (q (q (q (w 0x24bc2f483f900a2 0x2d449b8615071a 0x2cc45f640c38d96 0x6cc495857b01e2) (w 0x249c2338d39042e 0x30c4948bf103f6 0x2d41d8893703ae 0xfe43128051071a)) (q (w 0x1b2c266861b125a 0x3e61ac821681df 0x15ec25b80f102b2 0x2d449b81671256) (w 0x8f2090cbf1124e 0x288c27588e70b3e 0x2940538b1682b3 0x315432f82a719f6))) (q (q (w 0xdc411a835d16fe 0x1b2c1658d4f0616 0x85a0b2c2c7025e 0x2224104816508a2) (w 0x201c3db87770b1a 0x1b14365805102b2 0x147c30a892f07de 0x24ac494812f07f2)) (q (w 0x36c1ab8c5482b3 0x2ce4493812f0d96 0xfe41f7805103de 0x24da06dc615125e) (w 0x167c1b88311085e 0x72c23684850eea 0x7bc06d821701d2 0x1444958159118a))))) (q (q (q (q (w 0x185449783ef0d8a 0x24a409783f90a3e 0x186c061892c81b7 0x30e49480db123a) (w 0x16942d08c830271 0x1fe42d188311056 0x24ac253857b0fe6 0x24b41f585e908ce)) (q (w 0x334c30d8937124e 0x24a406188a1016a 0x103c30a892f1242 0x2d6365870307f2) (w 0x228407781211239 0x24da05ac0b5193a 0x80c39383b1081a 0x23144838b31058e))) (q (q (w 0x24e41fc805107f6 0x105c0b140c3816a 0x20c440d87910bce 0x1fcc54380650e8a) (w 0x176c483811f024a 0x36e0f28b270afa 0x22245988b2f1219 0x36c4628b8f0412)) (q (w 0x11d40f285af123a 0x14449080c311ce 0x24bc05a89390d7e 0x30e07883f90c2a) (w 0xd6a06dc49f0475 0x119c1fc85310186 0x22841fc840f124e 0x24dc00785808187)))) (q (q (q (w 0xdac64e80c281df 0x327c49b892b01de 0x2d449c892b0e4e 0x30e32b8710816b) (w 0x2baa077c1b1042d 0x1b542e28a270906 0x3c26b89288243 0x24e405a89350ae2)) (q (w 0x52e0a58cba82b3 0x58e10482c719e9 0x59603280ed02e1 0xc020d8c6bd0669) (w 0x24aa0d9c6bd024e 0x741d8415982b2 0x1ca40ac891e803b 0x1c6a0acc92b0e6a))) (q (q (w 0xa1a0e5c65f19de 0x352c1a3867f0676 0x1e14418882b074e 0x1fcc3fc87c70ea6) (w 0x186c496873b0ffa 0x1854497805106e2 0x111c29e89250dea 0x85c07b81f30ad6)) (q (w 0x1bb422e81cb15e2 0x249c00789290d9e 0x291c2cd88c518ea 0x247c39689390c9a) (w 0x56449a892b016a 0xd1c0c9883a83f7 0x1e1441587f7035a 0x1cec3fe87f90ea6))))))))) (q (q (q (q (q (q (q (q (w 0x186c49680f703e6 0x167c47385e7091e 0x5040fd831117fa 0x7cc0e58af1042e) (w 0x15ac2cd845d118a 0x31d43268927148e 0x24bc0288921088e 0x1bb436786f50c2a)) (q (w 0x14f4492872d1272 0x24d449580b5123e 0x7ee007892902b2 0x17743fe82c90c5d) (w 0x14449685eb0e76 0x249c07b856b124a 0x185429e83a90e96 0x16fc2da8593118a))) (q (q (w 0x2d448f872d1272 0x3c49486cf1256 0x85c30d8159126a 0x2bac18882a315e2) (w 0xea411686cf0b7e 0x1cb449c800f1252 0x56449a80b5123e 0x2b8c0fd40519256)) (q (w 0x14f4492805118ea 0x1cb449c800f1252 0x56449a80b5123e 0x2d448f85cd1256) (w 0x1464958159126a 0x85a05ac5c91015 0x16fc23841098212 0xb6c10b4159887a)))) (q (q (q (w 0x8b61ce81f483f7 0x85a112c225042d 0xd2c10b423d85f2 0xa5e1ab8216850f) (w 0x462088c111042d 0xb8c08d411985c6 0x41608282168237 0x85a086c10d042d)) (q (w 0x8a410b4117822e 0xa8e16b82168453 0x85a16bc2f5042d 0x8ac10b42d985b2) (w 0x8be11782168457 0x85a16dc2f7042d 0x2bc410b42e186ce 0xbde5de821685eb))) (q (q (w 0x85a17cc2e306dd 0x244c10b43019882 0xcd61b282168623 0x85a19dc6e9042d) (w 0x30a410b434b96f6 0xd461a8821686af 0x85a1accced042d 0x2a410b4365987a)) (q (w 0x86e10d82168153 0x190a1b3c44f042d 0xb8c09a436b85c6 0xdbe2798216826b) (w 0x85a144c2e30511 0x31ac10b40ff81fe 0xe76690821685c7 0x85a1f5c58b042d))))) (q (q (q (q (w 0x15410b4045808a 0x31e25180c680ab 0x85e4e586151389 0x2752033c0670c01) (w 0x1a7a10bc21700e2 0x31fa16cc6f305b2 0x6921fbc5150952 0xebc15344098ac6)) (q (w 0xdb6133836d0a12 0x262220bc6d5189d 0x2fbc420442f86b6 0x30cc57084ce887b) (w 0x14dc605444f8d52 0x82c22a4451896a 0x1bc42df871888cf 0xc94185446b8daa))) (q (q (w 0x1c40ca446d8596 0x11c6349823c832b 0x283a23ac0d90479 0x144401e4483879a) (w 0xf600089351402 0x2832245c52313d1 0x283c4f4872706be 0x269416f88290dce)) (q (w 0x15ca24fc1510dba 0x24d2253c9350756 0x13040d4811b19ce 0xed449a411b8012) (w 0x127c253811b11c2 0x16c468c89348237 0x1c9c6d38a0e876b 0xed41af827b141a)))) (q (q (q (w 0x9ee0a886dd13d2 0x187c543873b13e1 0x196c2f3824f1036 0x283c655871b0b3e) (w 0xc6418a87270d32 0x98c1af83ab141a 0x225c24c81d70006 0x23842be80f70416)) (q (w 0x9ec1da89e9040e 0x122c36e81510236 0x93e3d7816e8237 0x1acc55e8a8701e5) (w 0x25bc08d89da81e7 0x6ec57f403d807a 0x360a08dc2cb0616 0xf74494427b9056))) (q (q (w 0x1cec10c8474876b 0xf762918a870872 0x27aa1dac2b30769 0x34dc4f44475916e) (w 0x34ec30789ea8917 0x129e0978496893f 0x8f225bc0451315 0x3c4ed44c7820a)) (q (w 0xfe01f87468997 0x14c1008385039d 0x335c28384810ba6 0x112421341cf829e) (w 0x72c58044278992 0x2892224c4a10c9a 0x276a266c67b155e 0x142208c9b90822)))))) (q (q (q (q (q (w 0xdec52244cf8c42 0xf2c13d87f889cb 0x121213dc6af0e76 0x1b0c0f2812706fe) (w 0x1b7417b82f489cf 0x229c057832f076e 0x22c400783b6815f 0x142057c8a7015e)) (q (w 0x187c02842f78c4e 0x91e1238050876f 0x108c20d8015007d 0xd4c03d88e2807f) (w 0x108e03c805080f7 0x13b633c8689167d 0x216a03fc07f035d 0x185c02844ef81e6))) (q (q (w 0x13d6314805089e7 0x27a2284c0a900a1 0xd6c07f8c9d0e4a 0x144e11480508a1f) (w 0x256a14ac2950851 0x144c171845f0756 0x4340c5850f13da 0x10a417880508853)) (q (w 0xb8c65342f1800a 0x8a403a82af04b6 0xa5c22f838700a2 0x127a157c6d5021a) (w 0x27a4157842986b6 0xabe1da82f10a82 0x3fc392845513d9 0x142c24f42f186b6)))) (q (q (q (w 0xa5c14381a50ace 0x89611280508a2b 0xbc456682010a29 0x1fc41ad8359074a) (w 0x27a2157c2af076a 0xabe1da82af193a 0x3fa037c06f00a1 0xa9402d451586b6)) (q (w 0x117c1d5871b053e 0x61a0bec39d02fa 0x141c0be82db00de 0x143c4f686d50772) (w 0x197c1b6417d829e 0x2b341ad829708be 0x5f402c8053074a 0xed4157850f13da))) (q (q (w 0xb6e171871a82fb 0x1d9c07a80e305f9 0x1e143fd808517ea 0x20b424a85bf0b8a) (w 0x1f5c4198be7105e 0xf2c2f484391b06 0x18e4115821913c2 0x162439289ed00a2)) (q (w 0x117c1d780ff050a 0x59c1dd89e306b6 0x299c35289e50072 0x1af410588911ae2) (w 0x27a40a7830112ca 0x2e944f64085993a 0x93402d8725054a 0x10141ad845f01fe))))) (q (q (q (q (w 0x29cc0c083ab010a 0x27a40a7817d0a1a 0xabc28489c1193a 0xbc44f44085876a) (w 0x2161da8085193a 0x38e0a8838d0601 0x2141ad872f01fd 0x5f6393851481eb)) (q (w 0x2141da8c9d141e 0x53c4d2418181ea 0xa5c285422b828a 0x1341b68188854b) (w 0xee466e8aad07ae 0x10d432f871b0d2e 0xd6c22f86d50456 0x327404c8297070e))) (q (q (w 0x3e42e481a506b2 0xabe15285bf050e 0xa403b839d0c39 0xbc60868003030e) (w 0x14217ec17908a9 0x1c6c14f830184b6 0x1c4c1b6429f85c6 0xb5c12885eb0d3e)) (q (w 0x2b414f8229045e 0xbf40c5820b075e 0xc08682f109fa 0xa942e485c5055e) (w 0xd6c22f80e30daa 0x2b614b838701f2 0xe1c5d2824300a1 0x117c0568663052e)))) (q (q (q (w 0xb8c6b140e389fe 0x43407181870052 0x2b43318297070e 0x1a5c6b1402988be) (w 0xa411584350a3a 0x16fc04c81a506b2 0xe1c14380f90b92 0x117c0568663052e)) (q (w 0x2b4331871f193a 0xa614b838708be 0xf74056c3b713e1 0x225c24c85e71036) (w 0x14342c1869908ce 0x23fc63981df0b3e 0x2b144e582a50b92 0x23841c380290a76))) (q (q (w 0x3e414b845f01fe 0x327436a808506b6 0xa607a83b50302 0x142035c20b00d5) (w 0x11ec252408588e6 0x38e38c867110fa 0x3d64f0814713e9 0x43651484991519)) (q (w 0x21f423e84f50949 0x17f423882da8303 0x21f40c086710ca2 0xe1c233865f17ce) (w 0xa5c01484e308be 0xa1c60884d106b6 0x235c0ed88908303 0x62a0edc1e711ee))))))) (q (q (q (q (q (q (w 0x2a403c86270a96 0x82c01484e30c52 0xa5c124407980a2 0x8a610081e7850e) (w 0x3fc24581810851 0x3ba117c18106b6 0x43423240a98152 0x25cc4e7889b1206)) (q (w 0x23d428b83530e4e 0x133c07a40ef89c6 0x278c2c4813b0e0e 0x259446b89c111ee) (w 0x18541fc80a901de 0x1e411481db045e 0x3fc07c80290302 0x2804068407986b6))) (q (q (w 0xd9c02840a98002 0x1b441f5885481a3 0x117c0288c931a32 0xd9a077c0790546) (w 0x439289cf0dae 0x1e41ad80ff0052 0x1e628480ef00a2 0x44417983f51381)) (q (w 0x3fa077c02900f2 0x5f44e040f58e4e 0x115207fc0790222 0x5f656d810d82fe) (w 0x44407780ff139e 0xd4c3a040ff80f2 0x79a0c0c1950d56 0xc742dc88f714ce)))) (q (q (q (w 0x235c25887f31452 0x44408480d90302 0x65435584a900f2 0xfbc27a80ff0eaa) (w 0x27b2084c02907f2 0x23d20bec07902fa 0x138c100817f15b6 0x11540bfc0790052)) (q (w 0x71c3f98a29063a 0x12a41fc807901b2 0xa427a80ff0eaa 0x240a0c0c10902fa) (w 0x16a40bf818103ce 0x71c3f98a29063a 0x1e406c810902fa 0x13d407f87550952))) (q (q (w 0x283a084c3f90052 0x44dc417d8002 0x42407f84f50052 0x23fc100845482ff) (w 0x5f418e85a90002 0x71c3f98a29028e 0x1d54254807901b2 0x42401484f501fe)) (q (w 0x3fc084880f02fe 0x2a402840ff8052 0x3d2054c0ef0052 0x1b7c2718111042e) (w 0x3fc4f1802900f2 0x1b8a014c0a90c2a 0xa45e789ff021a 0x1e407f80a90c2a))))) (q (q (q (q (w 0x1e644580508053 0x2842054c4bf00a1 0xc54397838306be 0x25cc4f686dd19ba) (w 0x3be0a782f7141e 0x25943978c7512e1 0x120400588ef12de 0xbdc36a829b19ba)) (q (w 0x25c207ac38f029e 0x3fe4b2872f102a 0xeb4333864b0ce1 0x3fc18a83830712) (w 0x342450640ff8312 0x27a418a87270712 0x13641f380ff12de 0x174c58d84a50aca))) (q (q (w 0x1a042408433155a 0x3bc17b8cd719ba 0xe3c0a7806b01ea 0x25ba07fc5430d82) (w 0x3bc07f86dd0b0a 0x1b0417b838f01ea 0x3be360838f019e 0x14bc26682190109)) (q (w 0x3d6014872f1376 0x213c3a3819305a9 0x1be437b8131035a 0x360c2f98add079e) (w 0x96c38d821906e2 0x14452b82c30ca6 0x1eac418882b0ea2 0x17a44f687a30f52)))) (q (q (q (w 0x35c44f087250c6a 0x27ac4f189b31aa2 0x59c1dd86bd01ea 0x3fe0eb80290596) (w 0xb0c1b5827d04b5 0x16602c802900a2 0xf9a084c8150ba5 0x2832086c4d9195e)) (q (w 0xbdc50787270dfe 0x42423d810d0476 0x10cc5078727141a 0x16434083b90daa) (w 0x53c17b89e90a86 0x1c042fd8c8880b3 0x283440684d90213 0x33a466c8a0f0e4e))) (q (q (w 0xbdc4f480591496 0x42424f4059829e 0x1640a78a4b19d2 0x1a340e7410989b2) (w 0xd7c40a8caf0346 0x436219849f07ce 0x2c2318a4701e9 0x1b04086829b0b8a)) (q (w 0x36413480ef0a86 0x136402c814f030e 0x1b5408640f58212 0x150c36080f519ba) (w 0x136402c814f04d2 0xae433840f58212 0x3fc379871300a2 0x13041f0845b08c6)))))) (q (q (q (q (q (w 0xa45fa849f0d4e 0x20c11b8b6e81ff 0x6440c7811b0102 0x13642b581ad035e) (w 0x28b43a883e901fe 0x1e8c3d58cdd0d02 0x18d436a829b0b8a 0xe427183bb093e)) (q (w 0x1af40c380d903ae 0x59c6a88029064a 0x279403588911ae2 0x33c0a7818913c6) (w 0x1a44108a468103 0x3fe14d85c517ea 0x20d430584131865 0x1ec43d985e9143e))) (q (q (w 0x191c57f839f13c2 0x16c11d82350c7e 0x174c201848908f6 0x3fc4f6837f102a) (w 0x278c4d98d510102 0x624067854302ce 0xc9435386bd029e 0x11ec23b405b8052)) (q (w 0x15842198b1b0b3a 0x2060a782690a86 0x14bc3708ca30bcd 0x16543978b751376) (w 0x158404085c50016 0x167c02d80f50ad6 0x53c0c481d700d6 0x16419286a70d7a)))) (q (q (q (w 0x2a02dc02901de 0x127c035c5950b1e 0x16c5258cd90212 0x16627a814f00b2) (w 0xec418c81510419 0x2a7c019821480b7 0x2fd2019c3ff096a 0x1cac4f640818c9a)) (q (w 0x3be1228050819f 0x3d647081ed1179 0x1ad207fc27f068d 0xe1c00787e90daa) (w 0x1fc2084c7e306be 0x42608487e70e52 0x21445f8800f0fd1 0x10d4220843b0212))) (q (q (w 0x1cd44d241098fc6 0x44600787e2821b 0x1f843f88bf10219 0x42608887e90212) (w 0x1ca43f084d70fcd 0x110408483990e6a 0x1fc421d84350fc6 0x42417b88508213)) (q (w 0x42621d84350882 0xf32086c0290f91 0xfdc0ca41118e52 0x4c636b822c8237) (w 0x134a0a3c94b0051 0xe040ca414f8d7a 0x5fe08982c082fb 0x58a0acc6d502b1))))) (q (q (q (q (w 0xc841e341638946 0x9e2a280268303 0xff20d1c6bd08d9 0x1b5405a41c78412) (w 0x34e06a80d2816b 0xe7a06ac53302e5 0xa8404b41738d7a 0x4ae363812a812f)) (q (w 0x6c20e7c32107e1 0x14d40d941b18656 0x12a4288812c8367 0x4b61e581950d56) (w 0x1420edc2bb00a1 0xb0c02841e7844e 0x856162805083db 0x14210bc2b100a1))) (q (q (w 0x1cc028407580ea 0x1b6036805080e7 0x142113c25700a1 0x9040284229847e) (w 0x14612a8050845b 0x4263f8872f0211 0x8be4ac80ef0fc1 0x8fe432875315e5)) (q (w 0x90636b8bd9062d 0xc52121c37f029d 0xbdc4d24245848e 0x12e2128c1090493) (w 0x12da12ac3931836 0x3fa12bc3310666 0x85406340ff87da 0x1cb41b48a0e818f)))) (q (q (q (w 0xb844c4865912de 0xaa12dc75306c2 0x16f432c870306b6 0x206c2f381bd027e) (w 0x1ce45dc8813150e 0x4c22684530196 0x10b42bc81af035a 0x9fe01d852700e2)) (q (w 0x2624396833b141d 0x23fc09f865906b6 0x1d4c26085f700e2 0x6b406581af0026) (w 0xec470857d0f0a 0x96c177816f02ea 0x1c6293877702ce 0x262209fc42b04fd))) (q (q (w 0xa1405b8bd3074e 0x4c50087970112 0xe9c174842e8113 0x4fc044827104ea) (w 0x1d7c03881bb0322 0x4c065869b0e8a 0xec2be81af035a 0x2384177817502de)) (q (w 0x1ddc3a9878504b6 0x1c629381670f8e 0x1e7a044c33b0055 0xc1c00982ad119e) (w 0x73c1658175016e 0x9b44fd87b10ee2 0x1acc079896f06e2 0x30745fe891518d2)))))))) (q (q (q (q (q (q (w 0x22436a85c90dda 0x17dc4d189890056 0x15f407585270982 0x1a2454d408991fe) (w 0x5c00c801314be 0x15740cb40138d66 0x76c10b826a802f 0x89c4d082508033)) (q (w 0xb4205bc07500de 0x26e44ed80e107de 0xf8c08984de8197 0x19f41844113896a) (w 0x1b0c184413f8ce6 0x9e4130419786f2 0x12b400b86fb0ef2 0x2d7c0d681af0d06))) (q (q (w 0x23fc19d8a0d0d56 0x4fc1ba837706e6 0x28042768197141e 0x1dbc51688730efe) (w 0x46c4ed8abd0302 0xc9c0b78771150e 0x23840b382ef01ea 0x61c08789c0802f)) (q (w 0x16207ac15100ea 0x11fc07a811b80de 0x57c18a40f5896a 0x404128413f81de) (w 0x5441218964832f 0x7b46d341cf823a 0x2fba10bc73112fe 0x13d44d942278bbe)))) (q (q (q (w 0x14cc12dc5350487 0x32542c8819c84c3 0x62a0cec451044e 0x18b403a8731159a) (w 0x42c36a84b50902 0x22cc4e88ce513d6 0x4545fa42279382 0x2704459810b044e)) (q (w 0x274408584b508c2 0x26cc29489c11166 0x98427a80250a1a 0x89e17b89e8822b) (w 0x31d45fa4115822a 0x1cc44f5812104c3 0xc0c4e84121896a 0x7fa138c6cb0daa))) (q (q (w 0x23bc37382350d32 0x1fba0ffc38d0dae 0x1a6437886e702ee 0xf044f441778d2e) (w 0x319a13ac2f709ea 0xcc4f54279859a 0x4843988c950b7e 0x27a213cca7504f2)) (q (w 0x1d431e427f99a6 0xa8625180c0853f 0x1cc4090881513d5 0x9fc01289d10a1a) (w 0x96286827904e2 0x9601282751381 0x4860a680ef11dd 0xbdc4e884f50605))))) (q (q (q (q (w 0x9c666e8252829b 0x104c13e810714ad 0x1ea4418882b1b06 0xedc57989e10f46) (w 0xbe413883010432 0x7b436a86a70046 0xc9425a89e30d72 0x14a44e080f512ca)) (q (w 0x53408a84f51366 0x27a401484f30a1a 0x41e012897f05ee 0xc040f380590fe1) (w 0x41c1c3839104e2 0x12d40f686d50d82 0x26cc29489c101ea 0x53417b89e909ea))) (q (q (w 0x944bf84f30a1a 0x3d66598680804b 0x9403a806f0c5a 0x26cc29489c1096a) (w 0x27a428684f309ea 0x960a686d505ee 0x22cc5f8825b13d1 0x147c53b4107804a)) (q (w 0x22cc08389d10a42 0x14ac53b4107804a 0x41c4e081158a5a 0x2742012c0251166) (w 0x522083cbf10a3e 0x103c1fc89e9004a 0x96e012860e829b 0x26cc29a810713d1)))) (q (q (q (w 0x41e08a89c109ea 0x16208ac14d12fd 0x16625a8003131e 0x52c0a6cb1b09b5) (w 0x19b42408059113e 0x26cc29489c1096a 0x143436e8151022a 0x22cc17b89e9004a)) (q (w 0x18ea08ac97f020e 0x94286862d029a 0x270403a889f096a 0xbdc4f489b30a52) (w 0x22ca0a6c1071166 0x1022138c10700ea 0x1a4c26d80d7068a 0x18b43f882690902))) (q (q (w 0x52c25a814d04e2 0x26cc29489c1113e 0x41c45982f713d2 0x30fa06bc50d12fe) (w 0x87411a809b0e12 0x278c6c181ed0602 0x278435389e51332 0x26c10e81e2829b)) (q (w 0x1b6420084d50b3e 0xf9461c89e1029a 0xa44f28999078a 0x441bf82f713d2) (w 0x259426e86c104a2 0x35c408e84b5022a 0x2af40c5820b1122 0x1ecc41a87b1143e)))))) (q (q (q (q (w 0x61c0e787b50f0e 0x227c0a588f70052 0xbdc4f485291382 0x14344bf81071166) (w 0x127a08ac02513da 0x35c08a84db00d2 0x227c25a80250a1a 0x27a44d985291382)) (q (w 0x35e08388b305ee 0x45600184b50235 0x26cc29489c101ae 0x22cc17b89e90a1a) (w 0x35e27a897f020e 0x35c166825b13d5 0x33a06bc2f713d2 0x9611380d7004a))) (q (q (w 0x1a02067c4b501e9 0x9aa026c049009a 0xe5c16e83150452 0xa44bf40d790de) (w 0x1daa07ac329064a 0xbdc4f484e3059a 0x138c1668474820f 0x36c208dc2f713d2)) (q (w 0x27a435d8c3f1766 0x1be40d6414b85ee 0xf140dd82e71866 0xdc68884e90142) (w 0x42432e859f1282 0x1a6416f80e30e3a 0x2dc141827d0502 0x1aec27180d70dce)))) (q (q (q (w 0x48436b83710d42 0x75c01481ed09ea 0x2861f7820b0402 0x5ec27581771155) (w 0xfbc05080b7823a 0x35445668d7113c2 0x85c1db889f1366 0x259436b812109ea)) (q (w 0x2c1442c867b0dc2 0x20dc4188785143e 0x278c0a588391066 0x9400089c109e6) (w 0x27ac35086bb02ce 0xbdc4f484e3059a 0xa41d2810713da 0xa3c14583710236))) (w 0x1c7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,2072663),(9,227806658857675784396950544389),(11,41209232222363979689956355765726027798),(12,1523889),(14,139101174481056),(15,139649050722388),(16,7181353014),(17,140204713099457),(18,786521),(19,959382182840967301),(20,12953264180),(21,139654621298785),(23,108313439338637),(25,76472749417889753648931015),(30,614076595801589187452196012085),(31,8296317643158624252228555596013586),(32,886458763679823073326479589383),(33,2454463750953219119042885543165960),(34,9298122889581065871412),(35,130868802688602808906743815),(37,104465886683271),(38,9076770979996406718599),(40,1368229),(42,9298118361792853803060),(43,1035947224730230935),(44,65289927318514506325500039),(45,40878122066353234093831765238503145616),(49,126034243265919892595023877),(51,693273021061321341265084882961),(52,1139532216055480416),(53,1139532216055480455),(54,9731907719),(55,10268778631),(56,71949597335542826332724063573077393433),(57,9731907717),(58,10268778629),(60,140200685838489),(61,1135023664799686749),(62,140204712886477),(63,10478385691994167156756),(64,1139541012484046944),(66,106114013495432),(67,16643981414),(68,23112760194056318374187028811390036377713867153421),(75,477902587829124472164515381380),(76,9408956492909435781240),(77,389300641935207681905832873525591345864708),(80,44266959135134356035187912960398202127762050515114350504802662323667268393339443222929437),(81,59848285179029953738506375),(84,12953567392),(85,11363739315200122396697),(86,16643981412),(87,7084234353919320858648),(90,140202162356383),(91,2096644736579699950493007730736668789175587087116439052358),(95,7047444454062500708488),(97,4259615216634865371870020713575019373090258988),(99,923325894273106056),(100,7647099801129802167653640664703001),(101,6937198167393267421107041014636569),(102,299609902510841778938254368799),(103,609136020532996767301737037958),(104,135252883726388),(105,74357276821028091041325203),(106,36574359911822230848479254),(107,140200014872726),(109,1139540461989929105),(111,77075773310452154306338839),(112,1117010368754556953),(113,689103525384806447),(115,9408969986661927780404),(119,12282290311),(121,126033911292098154231930900),(122,689117269884084279),(124,12953296948),(125,71633319388158909175234596),(127,3969995446971823677933466919980257377322582020),(129,139646433239129),(130,117107988783156),(131,8523612247),(134,106111194005528),(136,136347965464663),(137,8117535783463834329221),(138,7969961830873352577159),(139,117107988668468),(140,5756068780064155664437),(141,12885688407),(144,1148524020133732487),(145,126035128804232467466305562),(149,2089306088687998771623656480251911),(150,3800484190580992712726),(152,140202430881951),(153,8052963399303364421297108674666500),(154,5756068781163868618805),(156,59485508650031222213458178638443257922),(158,1139547058119573532),(159,118210252169351),(160,106691282645704824532148253),(163,7121168376110976245781),(164,1144020420506099784),(165,13208364209366341705766),(167,11437526295343385714710),(169,138552828133500),(170,125355399610421),(172,9408875425917187055816),(177,923344037020311688),(178,693273021061321341264816422917),(180,1062180966673711016581578301465),(181,1031445275377049801),(185,36573252949553472329916454),(187,42374254154375503244458043473025794201),(190,12544222867120810532889),(191,8043753310768690602117),(192,11363577191111229612061),(202,8322211925),(203,959350843269759108),(205,1148538315798208669),(206,77077101647232625978974365),(207,12885737536),(209,11437526291494960676886),(213,299617156065606323433506021398),(216,299616551602705523318307627028),(217,299616551049307717351032168465),(220,693275137234939515924220420116),(223,693275741587137331949958537238),(225,7647099801129802167655289932144665),(227,106115154288785),(228,2535519094830290084594336279961608),(229,9408965512754483560623),(230,122607224676495),(231,6288079337595894633935360311599135),(237,1450157),(238,15089733919008555704326),(243,11611185285),(245,1035932929870848134),(246,1581233),(248,1022571721710189153153811210295),(250,1148553159608090783),(252,1785050137593111662507816745353224),(253,12013690932),(255,886442144270600163092849287269),(258,2150175606465360032561456377667590),(265,15089819494550180372486),(266,1450129),(267,9408663724292999946336),(269,77078356052838589326934068),(272,881501563836122166201543983108),(273,9150485859658302169097),(274,11611185204),(275,983136),(276,12282355879),(277,9150553418602596302968),(278,11745419399),(279,7084301905715446415414),(280,1130507972356915350),(281,131402243891334),(285,1139540462057152705),(286,97867541938228),(287,13909367479923793895460),(288,1148548759615365286),(289,786504),(290,127006345191574),(291,15503646887),(292,80273342496888),(293,1040437629076996246),(295,2352977408397425050780460285870100),(296,9798992004),(298,631416523351533329851874459782),(299,9298122851647712862233),(300,9408970008105223291046),(302,9298127371192272715900),(303,139101174227097),(304,9408979008158659362912),(309,12483674284),(313,4575283464424686755886),(315,140201625657503),(317,255046177048816334215395442708),(323,12953542708),(324,702645114753835061),(326,3456780220052196516919280683034774613589639172),(328,8191322758109136871577),(329,130870278536229392593764366),(330,65894427067769522454855813),(331,12953428020),(332,13245176624473392578580),(333,1148538315999994006),(334,1148555360443310255),(335,972894627769270405),(336,7563957783479456989320),(337,12282388532),(338,1148539965200146484),(345,14362288214),(347,7674633752569565028488),(350,1139516820879040657),(351,299617155954939369789862363156),(358,16980295776),(359,116011228913830),(361,139102583791737),(364,9408947487359112798260),(369,137999716352052),(370,9371648620261259255829),(375,9150287705672744869909),(378,16979968052),(379,249),(380,138550210428981),(383,1022569605757963434225983496247),(384,96768164659336),(385,136352864346199),(386,1207024624592855044),(390,869299193499558033),(392,1148557008100057140),(394,104465886920854),(398,103366958029716727928602697),(399,11437553313092724842521),(406,1116998264529788953),(410,16979959860),(411,1135037413527888044),(412,864791192133902361),(413,1148557007630098484),(415,15643388447749059264538),(419,13134568225872584286281),(421,106114550038580),(422,20106967047808771650496707115423531025),(423,1062963875161890992),(424,11678228532),(427,106111194005532),(429,16980123700),(433,10367633149618316058644),(434,959351393092788276),(436,140204712583325),(439,9408965501757622247476),(449,106115691372716),(450,106115691282591),(451,140200686117036),(458,9408947481310657765533),(459,140200551833772),(464,631425893670432554441829171358),(465,11363649243757330972717),(468,140204712845519),(473,1491011),(474,1753174),(475,229),(476,1130522268155822230),(478,8523364153085176357047),(479,11363757329598631845908),(481,76473265944738765915865238),(483,11363577186163427287069),(484,1135043454063018081),(488,1148538315932745878),(489,140202632208556),(490,9335047910077265846336),(491,126457260597391),(492,1148524019664003225),(495,14499438108649850052614),(509,12953313437),(515,1117009262330716185),(517,1035941177416278150),(518,139101174489247),(520,6937198167393267421107041015103510),(523,9408839394920943370390),(529,10268844169),(530,968380035039117471),(531,31060032055518113687527301553631274824088250687508),(536,15053020595190753755202),(539,1148538315932352583),(540,126034243351507530727104548),(542,5030582340612753309935096401281144),(543,487342837856177794479211776013012132552736),(545,106691504047171055575965734),(546,7969961827575153287321),(548,77078356178969067452440733),(549,702645111196655637),(551,309517654618958857042269863956),(552,1148536116775346377),(554,140200685862964),(556,126035128835749417312296977),(559,12953436212),(560,972894631594926228),(565,140203706245335),(567,1405117105806748911672874787916468950015328264),(575,69521167687169556727668870),(576,9076770979996205965462),(577,1144050652847808599),(578,2393542229418190921537392270819348),(579,8191322758108935544991),(585,99135717634039529469452356),(586,7261914762440181370545341903478852),(587,309511608218757147048789852180),(589,14647097636781151133702),(590,13208364209364797939719),(591,17047715961),(595,309511609399357786510797774868),(597,102762974748767778006278212),(601,1648386740299874350),(604,631418941461494533986939224198),(611,959364588171845684),(612,12544200349672429617172),(613,139104865665144),(614,4464508412845046923284),(616,1148524019664019609),(618,9076798001594171441305),(619,140204712845505),(626,93694961019345754533568543),(627,314466089676486928673389355028),(629,12617996333166656798742),(631,113944653095951862484869140),(632,693275741587137331949891428374),(633,231),(634,201),(637,136347764326487),(641,999917878962077846),(642,1148539963723669676),(645,1148539965200146604),(649,11074052148),(675,118209782268051),(676,9150287688079015387221),(678,124825649622825824359596054),(681,13872636160400052387893),(682,7969952822022145908869),(683,7969952822025300254868),(684,7674714813513627435144),(685,7969952819276588228756),(687,93091900048575593386844185),(710,84628386370167902683971601),(730,1148557009710989532),(731,7932969247040450429078),(736,9150589481488032718968),(741,66498779337617298539855896),(744,1564849),(746,2150128559605231334346751075393563),(748,136347965694072),(750,9335160511064878801074),(757,15436906723),(758,13872496543860580065305),(762,9408947465916823994534),(767,959380530352267398),(772,1400686010471735349),(776,906280312266878369298641436742),(789,84629271867924987003453448),(790,968358042658701408),(792,7932955736241568268423),(794,1387175209375014932),(802,1639378441399271468),(822,999917329071923353),(829,1693419986250817589),(832,9076770979996407218326),(864,968391028141875336),(883,1148524020133937302),(885,13208364209366677250121),(894,139104060407987),(911,140203706269886),(925,102762421346446116274118676),(931,1842008532686258180),(934,9150233644883486449689),(936,3514653),(937,3547445),(940,21763099804354644795244548),(946,3481873),(948,14942340130748496445506),(950,4464643537327549227033),(954,3514649),(955,3547417),(959,3416349),(962,3547421),(963,3514655),(964,3547423),(969,1783483730447679532),(970,126035018231867610875183154),(972,933434598162037657476048125972),(973,124825391341390493196558374),(978,2353026939601072314785845666693188),(979,3449141),(983,10367592617771425742868),(987,3547447),(995,3547457),(998,9076653868810755031091),(1001,56494340006368608151984496294695583748),(1004,3449161),(1005,3481929),(1006,2941257),(1015,76170370389032406965518484),(1016,80273342496864),(1018,2941269),(1021,3514709),(1030,9335169515514951745656),(1039,3514721),(1043,126034501646459158531842116),(1045,3481957),(1048,3383655),(1050,3481959),(1053,37480722203628425615786028),(1059,419247152002633911266214393359402937663492),(1064,1117012568181407864),(1082,623987674226953477861527462021),(1085,3383679),(1103,959350843269759072),(1115,105561505865824),(1117,16643981384),(1141,1139516820409344160),(1143,1148524020133838998),(1158,12101501001654058819601),(1159,126033763704625419824570388),(1160,28317776302989068642133190450579977017154502541316),(1163,77078171553884201188122744),(1225,138553766912117),(1231,977398225181523992),(1236,140200686117021),(1252,1040435979809603750),(1289,990910679573217413),(1290,954873080286290009),(1295,3416421),(1296,1906764406486890619787100750528520),(1297,12618009843414641926169),(1300,3383639),(1302,3383607),(1316,287233222348656069942127542292),(1317,9408839395470833500310),(1318,1148536116774953113),(1323,13208400242012121243718),(1330,140204712960220),(1340,623997346740324037168890609694),(1347,3416405),(1356,2793757),(1358,2454411750822624829774249354067988),(1359,1139528917520589001),(1369,1148522370866495638),(1374,3416373),(1379,37480722203628425615786021),(1385,123314344747336099095494722),(1386,9335052421375286984858),(1388,14942159953224739758086),(1394,7969714102104837128325),(1397,1148557009711120606),(1401,11363716797751875772452),(1408,16979968157),(1409,9924825742699498405954),(1410,3514711),(1414,102762273731957281459183645),(1415,8412616123095850721344),(1420,140204578291884),(1423,232759326963731764562383650841),(1424,3514697),(1430,1785050137593111554417577196421128),(1434,864776896871931929),(1442,1135026966690889852),(1443,1148557009711120574),(1445,1107989974219931699),(1447,9224480046622218576019),(1449,1148524019664150688),(1452,15200513477489243766852),(1453,972895731307806868),(1466,9298059812248247607377),(1467,9150553435095270719608),(1471,12953436317),(1481,972894623742074901),(1484,77078356079876674463203382),(1491,12101951369863938777096),(1500,12544222866020157857817),(1503,13208400242012121243686),(1505,13208332683068834390054),(1513,16980123822),(1521,1144053406526062620),(1522,9298185943824139460677),(1523,140202632265903),(1530,119860593524832),(1535,1148557008100319422),(1537,693273021504043187489376247827),(1540,1148557007630377119),(1541,9408812373322977894601),(1543,981897982156210240),(1544,12953534641),(1546,990910129817329812),(1547,614083549412826601206813065336),(1549,140203236507838),(1551,262470492037476332790507159556),(1553,36574359871289835611430932),(1555,140204511649982),(1557,2454463750953219119042885543182344),(1558,1148557007630295199),(1559,64986846921532349673291806),(1560,9298163434072474353694),(1561,13134604257418516668484),(1562,990910129817288852),(1570,138551350992993),(1577,9335169515514481582200),(1578,1148553159809441964),(1582,68916741670855888258367620),(1583,136354877857879),(1594,140204712829133),(1595,7674633752569565028492),(1596,140202632143007),(1600,108203214751035350655295561),(1601,13134644785966536564809),(1602,1117002665260949529),(1604,1067478469435760772),(1610,1148538315999994054),(1613,1076486768202145926),(1614,16711868569),(1621,1148555358832697527),(1626,139101174423712),(1633,13872496543861586698265),(1637,1148557009710604447),(1640,93696104730988573517668377),(1652,1130525566757953671),(1659,7563957791726800871560),(1660,1148557007630229663),(1669,693273020434118519865450110998),(1671,2454463750953219119042885543182356),(1682,140200484135007),(1687,15348236069760230162488),(1690,139650191532151),(1691,1144050653183541345),(1695,139653412757623),(1701,11363577186163293044765),(1719,7969961814378463568008),(1723,968378385771577497),(1729,13134604254669603110948),(1747,1148524020133920928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9a05bc6d7016d 0xec434c817702f6 0x194c0f6871b16fe 0x26ca084c6d7050a) (w 0x153412883ef004e 0x23bc167811d0286 0x20c4084814b046a 0x437089c110b2)) (q (w 0x27ac35086bb004a 0xbdc4f484e3059a 0x46c08389ed0242 0x8dc0b9402793c6) (w 0x52e4f18029004a 0x52c4b2838d004d 0x41c4f682f713d2 0x106a013c0e30236))) (q (q (w 0xdc1e2841f0176 0xb7c11a82510526 0x1b9c477827d0502 0x2c8458280b701ae) (w 0x27843758839106e 0x227c0718025076e 0x26cc1f781090242 0xb3400089c109ea)) (q (w 0xa145bf89e309c6 0xc34448809d0762 0x9c1928965071a 0x23dc17b89e90052) (w 0x7b408389ed09a2 0xb7c37340bb8236 0x1d40bc87f101c7 0xe340f683b10176)))) (q (q (q (w 0x9c19289650242 0x27b417b89e90052 0x9e279811b020e 0x5ec0f685570601) (w 0x50c3f880750152 0x23bc16784f5113e 0x41c4f6838d0242 0xbdc4f480011382)) (q (w 0x7c469284ea8177 0x27b435d830906e2 0x1edc16580f5020e 0x19ec42c8a2910ca) (w 0xa401282f713d2 0x42627989e307de 0x23dc08dc1ed09a1 0x13d44d981090276))) (q (q (w 0x41c4f680bb12ca 0x64419f40bb846a 0xc7409986830f26 0xb2434c8cab0b3e) (w 0x1b9c050806304da 0x2dc44f889101ae 0x85c1c68121061a 0x216433d86e112ca)) (q (w 0x20d43c28a1f160a 0x20e441988371062 0x27941db89e11786 0x9c35086bb004a) (w 0x44e083ef0176 0x23dc27989e30486 0x27b41ec88d70236 0xb344f58029020e))))) (q (q (q (q (w 0x627182f713d2 0x2013c14301c5 0x1b5c2fa400183da 0x27ac00088b680c7) (w 0x138c17b89e9059a 0x2861b282508003 0x1a42da85bf04c1 0x308c08e87cc816f)) (q (w 0xd8446b80e91a16 0x330c43287770662 0x135c16640bb804a 0x41e23c834e81c7) (w 0x1d4c1b080ab11ad 0x27b41ad855310ca 0x38e0b3802501c6 0x1ddc03382bd1121))) (q (q (w 0x52446b855310ca 0x94604836113da 0x4261988167059a 0xe2435b82290175) (w 0x1b740118bd313da 0x259408488f7059a 0x1352011c35b01c6 0x1a4083823b08f6)) (q (w 0x12d429d84db0dfe 0x18d41e380d91382 0x3d433d88650ea6 0x235c01482cd004a) (w 0x2ee5e982b506c2 0x25941c482291aed 0x2ee1668bd30176 0x11ec47b81cf0a05)))) (q (q (q (w 0x1a4083823b088a 0x270429d84db0dfe 0x1d4c31a83c701b2 0x3d433d88650f6e) (w 0x2ec34886dd12ca 0x235c15a84d713da 0x22cc014836117a6 0x8e01282cd0046)) (q (w 0xc2c03a82350109 0xa4165811d0c5a 0x12042308bf480d3 0x1b5425a853b0536) (w 0x2dfc15a8b52810b 0x270407b814711ae 0x36410c8069010a 0x1edc3a9863505d6))) (q (q (w 0x3d4165867b10ca 0x278c35c86a1004a 0xa62034c02909e6 0x7fc07b85890796) (w 0x26cc23f89e11382 0x235c09084f5076e 0x1b9c34c829d16fe 0xa4034896502a2)) (q (w 0x1b5427989e3004a 0xbb41648ab280d3 0x8a41184085871a 0x3a446b8b7f053a) (w 0x2ee1c686d5010a 0x78402e8cf71121 0x3c415f862b03ae 0x13e45fa817f1382)))))) (q (q (q (q (q (w 0xa745f386f10b8a 0x342c46b8b7f056a 0x57c0ae87f111ee 0x1d4c05d811d02ae) (w 0xcc466188650eee 0x278c35c86a1004a 0x1a445986d509e6 0x2ee36a80d1071a)) (q (w 0x2784338821901f5 0x22441db84a305c6 0x1fbc29b89b30366 0x6c406c844b1382) (w 0x17140ec869717ea 0xa7432f88f70b7e 0x2d42858c1111ae 0xa5c14380f908be))) (q (q (w 0x13cc4f186a1004a 0x2ec4b2832b0daa 0x38e4f580691166 0xedc488821d13c1) (w 0x2d447b8cd106f6 0x235c5bf835d050a 0x2ac57980dd01da 0x1d4c07183bf0596)) (q (w 0xcac37088650f6e 0x1a445980bb12ca 0x1a8401289e51332 0x13cc4f186b913d6) (w 0x2ae36a839480d3 0x32405dc3ef0485 0x1a84012832b0dc2 0x22cc27989e30d72)))) (q (q (q (w 0x13aa064c9eb0002 0x35c2cf811d0176 0x330c42c8a290a0a 0x9427989e30d72) (w 0x21205dc0011166 0x235c07481ab023a 0x21943a980bb06ba 0x75c06883311986)) (q (w 0x1ae43508025042e 0x445984f313c6 0x274406489650dae 0x8c24f89eb00d2) (w 0xbd422e81ca8003 0x8e376864d0e02 0x16d2034c36911ad 0x21636a85bf0b26))) (q (q (w 0x128432283471365 0x18d40e5849b107a 0x31d432689c11602 0xe8c0428bf5088e) (w 0x1a44b282cb0082 0xea4376899911ae 0x21943a987b70daa 0x2164418885b143e)) (q (w 0x9435386b90dc2 0x278c2f4897f065e 0x1064f582cd09e6 0x1a636a83a9016d) (w 0x15ac2ee80810e01 0x352c07b82c901e6 0x1bb44f085eb0082 0x1a44e086d50752))))) (q (q (q (q (w 0x1b8442d88650ea6 0xb3427989e30d72 0xcbc01286a713d6 0xe82020c3b712fe) (w 0x16fc5ff83110682 0x10419d802317ea 0x27b416683a90daa 0x25fc398872b13d6)) (q (w 0x197c23540018002 0x1b5401182f5181e 0xf42020c4d70752 0x5642058551028a) (w 0x55c19c82be80d3 0xdbc19c4081823a 0x20c442c86e11986 0x2041e883e90c0e))) (q (q (w 0x12f43768b3501d6 0x292a040c5250d72 0x204453853f028a 0x163c329897b00d2) (w 0x12f436f85bf08d6 0x1a630183d51196 0x30bc0c981df0359 0x12542f8867b1076)) (q (w 0x20c43ed882b10b6 0x1fe4543821d0f0a 0x1cec13d87fd0fe6 0x149427a8979161e) (w 0x31d4011897b01ee 0x17ac0348c0f088e 0x1b5430186b90bd2 0xedc4c086a312ea)))) (q (q (q (w 0xea41ea88cb0ad6 0x2a72034c251033e 0x16d2040c0f70afa 0x1a403e8c0f0b7e) (w 0x20ea034c3a90daa 0x2c84255821d092a 0x2a1c21c88271062 0x17a442d885910c6)) (q (w 0x135c034407d8796 0xdc4304814e80d3 0xa5205bc11d17fe 0x58403bc3db00ee) (w 0x172427f84f9000e 0x141d480b70b7e 0x125410280fe816f 0x17a452b823900fa))) (q (q (w 0x260c4bd8979161e 0x31d426b89851302 0x16fc3298007088e 0x68c1b88bff168e) (w 0x287c4188b210612 0x216443187b7150e 0x2dc370886510b6 0x1a9c00883a90daa)) (q (w 0xc9416586bd0766 0x1dc50a40b7823a 0x16fc27f800718ea 0x285203bc50d0752) (w 0xea40038c7509ea 0x271452b89c28177 0x56464a83e90066 0x53c3d988350176))))))) (q (q (q (q (q (q (w 0x2ffc57583710ca6 0x149428686bd0daa 0x172403b81608177 0x1cd408e80b70176) (w 0x1400782b30e5e 0x25ec03e8978800b 0x135c2b589811306 0x1c37084470b6a)) (q (w 0x102c20b83d1142a 0x13d435383a90daa 0x1de19286bd0766 0xd1c6c18495158d) (w 0x12ac4c180b78bd2 0x26044bd8979161e 0x287c4188b2109ae 0x216c42c8863150e))) (q (q (w 0x31d427a8a150dc2 0x1dc2df8007088e 0xea435e8325000a 0x3c1598069076e) (w 0x439487350e5e 0x2562002c3b30d4e 0x3c159800509ae 0x295a002c0010e6a)) (q (w 0x343c418811d086e 0xcb40f280f110b2 0x1ae435386df1986 0x102c1e840778a4a) (w 0x16fc25d829102a2 0x25ec2c785b48177 0x23b405d88a700ee 0x32ac5cc86531306)))) (q (q (q (w 0x1bb42df846b0262 0x1de17d83a90daa 0x1b7c661832d09dd 0x2efc3fa873a8177) (w 0xc0427a823512f2 0x76c05d88a700ea 0x2bac1e9865303ce 0x15f407b85250d72)) (q (w 0x31d44bd83691196 0x1264060888e8177 0x25e45878a9d091a 0x2440ed80b109ea) (w 0x54403a80d704c6 0x1d6424885e68123 0x47c543881f0fa6 0x216c431807d024a))) (q (q (w 0x330c19680d50086 0x2ec2cf8091114e 0x149407b857d03be 0x25ec46586b9036e) (w 0x25d44c08983185e 0x1a9c00886d50dbe 0xda463a844705f6 0x135c1d48077000e)) (q (w 0xedc00282fb0042 0x1cbc00782b300d2 0x1600087290e6a 0x16fc2ee850b0435) (w 0xcec19a8023000e 0xea436a85eb000a 0x3c1598069076e 0x439487350e5e))))) (q (q (q (q (w 0x16b421f400589e6 0x20c440f821f0fa6 0x21644318799150e 0x1ae435386e110b6) (w 0x135c15940218bd2 0x57c18d4043801e 0x2436a8959045e 0x2c3c61940698006)) (q (w 0x72c22384a10c8a 0x20f40428b010016 0xf1c10e849b1196 0x1d4c50f8af30c6a) (w 0xc9433d886510b6 0x1b5437686fd00d2 0x260c35189750072 0x14941d4898109e6))) (q (q (w 0xe841a4856880d3 0x12ec2df8bff07a6 0x193c32680b50016 0xea436a86ed00d2) (w 0x1de277867a80d3 0xc0203ec0f7064a 0x35c03781db04fa 0x77c0108331015e)) (q (w 0x2564617822f02be 0xf5446580f700fa 0x2429280690ad6 0x260c4c280390006) (w 0xea41db898109e6 0x16d42df800a8043 0xea436a8c7500d6 0x25ec010804080d3)))) (q (q (q (w 0xacc002804300d2 0x1cbc39a8729001e 0x101412c40058002 0x1db445f4021849a) (w 0x1ae41db83d917ca 0xa7427a802113fa 0x2dfc1ab835d056a 0x54c36a8c450352)) (q (w 0x439780050982 0x154403e80288043 0xf5c02789710772 0x8b434c82a70c62) (w 0x1b7c1c8865f053a 0x7b426081530daa 0x10e1c6813e8083 0x1494020807d08bd))) (q (q (w 0x10c4b888e300f6 0x13d427984c102a6 0x14622872f0042 0x45415940218002) (w 0x14342998519117e 0x1b82020cc450e5e 0x13e35386b9047e 0x105c0d3805303a9)) (q (w 0x2ac0fa815b0de6 0x240453c8c310726 0xa32034c6d50012 0x13c06e837b043a) (w 0x1ae450289a719a2 0x179a035c1270656 0x137c308856b1902 0x8841e28419082a)))))) (q (q (q (q (q (w 0x238c56c878d1092 0x207c03584550412 0x218c3db8a1f1062 0x2264432885b10b2) (w 0x1b8461580d9002a 0x79409381b10366 0x1ae44e689a70656 0x14ec08a40158bd2)) (q (w 0x10c4b88015117e 0x564e68039096a 0x3bc02581550601 0x16a40668971071a) (w 0x541da804507de 0x13d44dd81ed0006 0x2262001c99313e6 0x80c12b80e9069a))) (q (q (w 0xec445f88e303ae 0xe4c26883fb008a 0x264c001890100d2 0x26ec0f686b9076e) (w 0x31144e6804109ea 0x27f2001c72f0e52 0x84397800309e6 0x952001c001000a)) (q (w 0xd5a00ac9011862 0x1fec42d8bb91986 0x2f941a3882d143e 0x14cc31f864913e6) (w 0xa92010c9bb0d72 0x2ee41ab40398b8a 0x117a020c7d7150e 0x226425186710cbe)))) (q (q (q (w 0x2d140108041121a 0x26ec4fe81ed0072 0x1db4260815302b2 0xedc27a8be50aa2) (w 0x130427989fd0d72 0x6c2010c1670dbe 0x1edc35381e500d6 0x87c35c85ed10ca)) (q (w 0xe62998331009e 0x2ac08e80d511c5 0xacc01c8901002a 0x14cc62287290386) (w 0x1cbc4dd85ed0662 0x2d2c61140158d72 0x14cc06a80e9023a 0x197c11482408073))) (q (q (w 0x2dfc01c88e28083 0x25c41c680410dae 0x27cc4fe86b9002a 0x1cbc1db84f309ea) (w 0x40028003188a 0x144c27c80a0802b 0x16fc17187ef034a 0xd2c05a850b053a)) (q (w 0x12d414380f9052e 0x5402a80450daa 0xc3978021139a 0x560008005188a) (w 0x1b5429d825d019d 0x2c8421083ef0566 0x9c4b8867b10c6 0x1d4211825116ea))))) (q (q (q (q (w 0x14bc4fe8c4500ba 0x2d62010c72f1376 0x16a41f783c50f36 0x2dd41da810f006e) (w 0x9c186847f04a2 0xc0411a8253071a 0x27f44dd852f0042 0x134448084f309ea)) (q (w 0x1cbc0f683d905f2 0xe61408037988a 0x94c270817b01ad 0x11a40498301021e) (w 0xdc0108095005e 0xec410584f309ea 0xf6417c8039070e 0x19ea010cc4503da))) (q (q (w 0x14bc4b88325047e 0x13d402889bb00c6 0x9f413582190d4e 0xf6417c80030042) (w 0x5408681ed117e 0x140008c450e5e 0xc940798d2e8043 0x16c4fe89710d72)) (q (w 0xec41a18c270416 0x1a9c1c3826b1632 0x3dc29282f909a2 0x1b540f683d911c6) (w 0xc0410c84cc805f 0xde1c681eb12e2 0x2f9425c859f0101 0x2dd412983b702a2)))) (q (q (q (w 0xec413e820b0602 0x134448081df006e 0x13d447180f70a4a 0xde0f683d905f2) (w 0x2a1c1db873b13e5 0x9c4b8867b10b6 0x149401b807504a2 0x13d44dd88e301ee)) (q (w 0xbc27981ed07b2 0x844e6815300f6 0x5408688bf07b2 0x14622800303da) (w 0x2f4a001c0010e5e 0xeac6bb40058452 0x1da00accb5000a 0xb942be83250206))) (q (q (w 0x861b088e50052 0x8d414f811d0345 0x14ec360830104a2 0x12645d38b5a804f) (w 0x108c128889b0202 0x2c84013805d00ea 0x19ec43288630f6e 0x14ec08a84f5137a)) (q (w 0x25cc010801f139e 0xa408181ed002a 0x1ca439a898d05a6 0x56001849f0002) (w 0x34fa00fc1ef17c5 0x25ca010cd350496 0xb24165811d0b6e 0x9e0748c230356)))))))) (q (q (q (q (q (q (q (w 0x84017c11d049d 0x9c19886a70cfe 0xd8447280e906be 0xb4c1ad801f0206) (w 0x230439a898d093e 0x43948003002a 0xe00c86708003 0x64c00d8b030609)) (q (w 0x94200ac1ad035e 0x1e006800b000e 0x2e037807504a1 0x3607284c5007d) (w 0x1a5c6748c9b0a01 0x6636a871d0e3e 0x2dfa00dc4ab016d 0x2b9200fc38d0082))) (q (q (w 0x11240034021840e 0x1b5437683a9010a 0xc4c2e88300804f 0xe62df8006806f) (w 0x1a01fc12709e1 0x1061d4802308d6 0xe2022c38d0619 0x1b545ff83a90046)) (q (w 0x6d40cc82508073 0x165c046806d00e6 0x69a025c21519ee 0x15c20581d50012) (w 0x1cc060400987ae 0x121c0558008809f 0x1bc436a8c5504ca 0x197460d80191956)))) (q (q (q (w 0x284a004c38d0e3e 0x151c18a825109f2 0x20ac05b4019896a 0x243c3d487d71066) (w 0x1461e586b305da 0x84c00687dd0939 0x2b4c3b488490966 0x9ca006c5790ada)) (q (w 0x1e541d381c5067a 0x1f7c3eb87c70f12 0xfb404f841b0f4a 0x225c02884c3001a) (w 0x128c36385e906ee 0x33e40e589fb11fe 0x1934580828509e6 0x26e416583210796))) (q (q (w 0x2144b789f110a2 0xda453283a9004e 0x268c01586d50dda 0x17942f182f71402) (w 0x15ac39685e10bae 0x15b435986f5074a 0x31d404c400d8af2 0xac028c6d50b6a)) (q (w 0x344e583a50ad6 0xe94015400d85ee 0x305a02bc05100ab 0x2a7c50985c10066) (w 0x15c4e540338a6e 0x342b588e10afa 0x17ac069400d85ee 0x120454f816b000e))))) (q (q (q (q (w 0x4d41448119019e 0x156c4284057896a 0x245c605819d087a 0x283202dc4b50a6e) (w 0xbdc00680638e66 0x1418a400d844e 0x284c1de8056800b 0x12d429b8c1509b2)) (q (w 0xd844c440578dba 0x5740024069801a 0x12d4019406b8716 0x1ec455e82ec8067) (w 0x1be07482cb063e 0xadc0e984a30b81 0x1741018075814a 0x1dd40338175112e))) (q (q (w 0xbb412787ab023a 0xcc1c289b9190a 0x2f4c1af80e903de 0xcc03788fe8067) (w 0x344c4856b0596 0xc54164802e8067 0xe0c1148c85062e 0xcc4b786dd00ae)) (q (w 0x238407489e903de 0xedc4f886b100d2 0x15ac5e9835f117a 0xbe00682f71312) (w 0x19bc01680a70181 0x1cc326830110a2 0x68412486fd15aa 0x4fc2a383170032)))) (q (q (q (w 0x1ac1c18229041a 0xc8c4b786dd196a 0x2f4c0f68267005e 0x26242b5806906be) (w 0x12d417b88bd001a 0x640288a0e8033 0x4f200cc2f70ad6 0x27a400c89cb0afa)) (q (w 0x6600682f71312 0xbe17b89e90792 0x142a019c5d91419 0x44c04c405786ba) (w 0x272c2c188e100ae 0x27a400c8a0d0af6 0x26240178a0f0ad6 0x125a02bc2f7001a))) (q (q (w 0x1a6093843103ba 0x1be02e81630445 0x1a41f6848f03f1 0x79416581270256) (w 0x25bc5bb80d680d3 0x142c04c806f00d2 0x268c500805706ba 0x22f4642856f0afe)) (q (w 0x16c4dc80ab11fe 0x15ec4e5858311c2 0x15ac4f48019141a 0xbc50784f313f6) (w 0x15e17b800d1312 0x15c191801f12dd 0x238445e800d1312 0x27a400c8a0d0b06)))))) (q (q (q (q (q (w 0x6617b802f141e 0x172c5098115032d 0x138c4e584b5133e 0xd842a4802f82ce) (w 0x262400c8a0d0ad6 0x2a02bc9e9001a 0x640c58185028a 0x23844cf810b040e)) (q (w 0x15c2bd85831396 0x640b384e313d2 0x6464e800d1312 0x2f4c03f8c76801b) (w 0x123424c88970406 0x1c343bf88230bce 0x5bc24287710eee 0x139c47f832303de))) (q (q (w 0xb2c3d7401981d2 0x80c03a8bd280af 0x19c0ba889700ba 0x3400c811d00ae) (w 0x3a427388ff0d8e 0x1ac44dc81ef0646 0x23fc20683b713e2 0x13d447080e909ce)) (q (w 0x6426b8a0e8033 0x80c27a82228033 0x17241c9818d03a2 0x1d4447f8175035a) (w 0x1eac08e81270eea 0x1c9c2af824f141e 0x3400c8a0d0d5a 0xb2c47080e903de)))) (q (q (q (w 0x13d464240198646 0xd7c1c140198032 0x1bfc06d4057800a 0xc401a8c35101a) (w 0x7b45e982290602 0x15e02b8b7700e6 0xedc10c827b13e1 0x2ddc11480730602)) (q (w 0x26e41d5800517a6 0x15c4e589fb13d2 0x32d40f6806b041a 0x1724004405789ea) (w 0x1a7427a8727141e 0x2c40274009884a 0x2642e282490946 0x35c25c82df0502))) (q (q (w 0x22c060404f9566 0x1a604c81cd0946 0x197411982a110a1 0x142c38f86f10502) (w 0x2ddc03980691956 0xbe427a820d009e 0x283c6d38043071a 0x28340f680090e4e)) (q (w 0x27ec00c896f00ae 0x22f447080e913d2 0xd84004c4f3001a 0x240558d368033) (w 0x10e00c8a0d13d2 0x126405e81c10bcd 0x225c0f289b90446 0x6742cb8006809f))))) (q (q (q (q (w 0x15e29b805b08a2 0x16e09381e5092d 0xdf4155826f15e5 0x1d944118cd1009e) (w 0x1dcc3bb8abd145a 0x225c2c687710ede 0x26e409383230d5a 0x26a410480a8809f)) (q (w 0x4ac1ef879d009e 0x3c44e580571372 0xe944d1800d00b6 0x1b1c0f283230596) (w 0x1c9c50784f313f6 0x15c203404f91fe 0x1c9c507804f190a 0x244f488bd0086))) (q (q (w 0x34da021c019141a 0x2834021896f003e 0x264f480090032 0x661d4880d00a1) (w 0x7e399802b141a 0x2240d740439312 0x49c027c7ab0ea2 0x1ccc00b8181141a)) (q (w 0xcb400680431396 0x2384074898903ee 0xf5c1e14017917a 0x31c27980c508d2) (w 0x83c428864d0946 0xac61683a90536 0x225c08e805d042a 0x1dc403381bf02ea)))) (q (q (q (w 0x154439980f3141a 0x5c4b780431396 0xcb400688e101d2 0x22f4004898903ee) (w 0x14200bc9b913d2 0x1ff439d40438b32 0x299407889f100e2 0xea40218c531396)) (q (w 0x34399802b141a 0x26240fb832d1346 0x22f400b89b913d2 0xfc02740178012) (w 0x7dc0df80e90302 0x211a01fc32d1312 0x9b415487810f4e 0x6f41e983a7035a))) (q (q (w 0x5d401d859f0372 0x2a640d7404f81d2 0x179c24880b9084e 0x23fc6018759009e) (w 0x4c01f896f185a 0x1dc40df81750076 0x1acc0a080f30f8a 0xac50680191396)) (q (w 0x280400680e90e66 0x26240fb832d1346 0x9c5064013881e 0x2384013c7330056) (w 0x27a445e80170026 0x101a009c0091312 0x244c48013003e 0x2382004c9e9117a))))))) (q (q (q (q (q (q (w 0xbec01e401387f6 0x21d411540178012 0x267c25a80cf02b2 0x7e36a84e302ce) (w 0x1e1c6c1821d0135 0xc3c3d887b5143e 0xc041058235112e 0xf1401a818b023a)) (q (w 0x2d6c0088555053e 0xdfc2ff86b118ba 0x23fc40689f10b5e 0x45412f802f076e) (w 0x23844d18a0103da 0x12d436382cb1312 0x240b389cb133e 0x27ec4b789e909c6))) (q (q (w 0x30a008c9e90792 0x64422980830d06 0x6bc2648b0d0326 0x1e14543887b035a) (w 0x179c411881b1032 0x77c29180f70932 0xc404b402f8b5e 0x740c1830117a6)) (q (w 0x7b4105842311d6 0x2f4c01680be8063 0x23ac00e822b0602 0x7b410584230062) (w 0x740178896803b 0x3412f88ff06fe 0x238436389891346 0x27a41e4800913d2)))) (q (q (q (w 0x27ec4b789b90022 0x262408a801e8023 0x642718167133e 0x760088a0f0012) (w 0x4dc1f9805f008d 0x543a3809d046e 0x64c0c784310baa 0x1f6c32081ad092a)) (q (w 0x1fe422787851062 0x87c10e87fd0fe6 0x9ec2f4873b0796 0x135c50683b713e2) (w 0x7b426888ff03be 0x244d18a01001a 0x26244b789fb0d8e 0x272c29188e101ee))) (q (q (w 0x26e40088a0f003a 0x11fa008c4f313d2 0x59c271899f00b2 0x7400b89ca803b) (w 0x4427980091372 0x6401540119312 0x1ccc5068017874a 0x1fec39d80ac803b)) (q (w 0x344dc81810f56 0x4400e89cb01ee 0x4200ec9e911c2 0xa8200bc3c9002e) (w 0x35c10881db011e 0x293404c81511ade 0x1340298017141e 0x267c23f866d0d02))))) (q (q (q (q (w 0x441d2816709c6 0x744b781510dba 0x124a00bc9e90012 0x64c22b883b091e) (w 0x20ac0d681af1866 0x1ff43fc87850fb6 0xedc4f8873b0796 0x268c37a8c2d11fe)) (q (w 0x9b44f489b90a46 0x27ec031815101ae 0x272c07b86b303e6 0x25bc4f4801700aa) (w 0x244708011003a 0x4627a84f3001a 0x6240c280fd0015 0x8ac0058020802f))) (q (q (w 0xf22005c017028a 0x2a00bc01106c2 0x2e0048011040e 0x7b400b83d9141d) (w 0x5e4c480110012 0x332c580401d80aa 0x6a00fc0630daa 0x2a1c50f88310fb2)) (q (w 0x179c40d8819103a 0x72c1d0848d0b3e 0x19341e58b0106aa 0x214436389f1088e) (w 0x314c042896f14ca 0x283437683a906d2 0x6e39986d51346 0x18a00fc01f0021)))) (q (q (q (w 0x7400889cb0086 0x148c00d4021802e 0x23fc0f480210d66 0x27ec008800d003e) (w 0x7400b83a51372 0x2c4c4400d93d2 0x26004800d0a7e 0xe944f480270021)) (q (w 0xbdc279800d0012 0x2424189da8013 0x3627d89da8017 0x2426540118012) (w 0xc8c1b18170802f 0x283c08889e88037 0x27a200ec00913b6 0x276c07484a703de))) (q (q (w 0x7e45e800901c2 0x27a4510804b0e99 0x31e400d859f01b2 0x66c4288b7f00de) (w 0xc8c00f88e103fa 0x276c1f788bd01c2 0x6e13b89b90012 0x225c11184991659)) (q (w 0x26e44ed83ef01c2 0x80c6d3401f83de 0x3a4004801f058e 0x25bc4f48013117a) (w 0x5c506801d0036 0x4e279898913f6 0x1acc2bd8a49010d 0x276c0ca88bd01e2)))))) (q (q (q (q (q (w 0x4c4e589e90012 0x20dc30640139372 0x7242cf865302d2 0x88c655871b0932) (w 0x80c1648699112e 0x283c36b8da701be 0x28345bf88e10e4e 0xc5411a8229000a)) (q (w 0xe2c08e80e103da 0x22f4009812f12de 0x27ec1f78c5f1312 0x9144dc800913b6) (w 0x4bc4b7838b023a 0x244ed88bd0026 0x1627a89e91312 0x63c226848f183d))) (q (q (w 0x6b40d785e70326 0x1940078a0d0b06 0x268c074816d00c2 0x79428d81291402) (w 0x1447f85a9117a 0x2b2009c00913b6 0x28343568af3043a 0x8dc06e83611222)) (q (w 0x139458f816f02ca 0x28044d182cb0646 0x22f40f2851b0252 0xfbc00288ff0b52) (w 0x5e4c4800913b6 0x5b42f38b930839 0x26e444b82230932 0x5c0e3896e8037)))) (q (q (q (w 0x6c4c4801311c2 0x1f6c40c817d1396 0x1ddc3a98785150e 0x20044018a290f6e) (w 0x27ec1f780cb100e 0x22f40f2851b0252 0x276c00288ff0b52 0x13cc004854f1372)) (q (w 0x32002c9e909ea 0x2400289e90e66 0x3639984fa800b 0x4e004811113b5) (w 0x140f684d10015 0xec41408386802f 0x126444b820b0ab2 0x28a440c85e7091a))) (q (q (w 0x7b427989fb0822 0x6e4ed83031372 0x20645148411010d 0x108c44b84990bce) (w 0x160c0ef800b0036 0x16a418189b9000a 0x244ed801711fe 0x238403c84828017)) (q (w 0x1400489db0016 0x2e008898909ea 0x179a00bc0171311 0x225c2c184990886) (w 0x11447081d7046a 0x283c03c8da711de 0x47400289fb0026 0x276c09d896f0b52))))) (q (q (q (q (w 0x23fc27981ed0012 0x26e41818011002e 0x2c4c4800913b6 0x244ed800d09ea) (w 0x16cc0c98122800b 0xbdc00289e88013 0x16842d28138800b 0x1600080048017)) (q (w 0x22008c229062d 0x131a004c4af0aee 0x1407c401383f6 0x4e0028012802f) (w 0x8f200dc0011395 0x1414b401d800a 0x860028104803f 0xa8a013c005022d))) (q (q (w 0x141ad402d800a 0xc6002845e805f 0xcea01ac00501cd 0x141a8403b800a) (w 0xfe0028454807b 0xb62021c0050435 0x140144045800a 0x11e00285128053)) (q (w 0x8a025c0050449 0x140684023800a 0xe60028038809b 0x27a2002c0050081) (w 0x149c01240418002 0x104381802a804b 0x8401382508057 0x9c023801c8043)))) (q (q (q (w 0xbc0008032803b 0x22f2013c2f70056 0x1772014c9890052 0x8c38b80070086) (w 0x1b5400280390752 0x283c30185eb074a 0xedc01389db141a 0x276c5068a0f0076)) (q (w 0x283400780270002 0x1e02087330002 0x3e1288035169d 0x1b5c016839b0021) (w 0x1b5c010800e8023 0xe5c0258036801f 0x3bc18d83170092 0xb400e803d001e))) (q (q (w 0x18a007c0110dae 0x1b4c32d8041000a 0x276c507800713f6 0x400680270002) (w 0xda002c00113d2 0x1e00982510092 0x283a002c2f70009 0x22ea006c0270002)) (q (w 0x7c05a40118002 0x1b411680a28027 0x136401084f709f2 0xc6448337186a) (w 0x1a6404c801d0946 0x7c32f829d0a16 0x5c009820d0062 0x13cc36a85eb008a))))))))) (q (q (q (q (w 0xa40b384b50032 0x144c4800d007e 0x2c17f4003876e 0x1f5c3ea84591062) (w 0x88c24c846f0842 0x4bc298840f112e 0xedc01383ef13e2 0x179c24781388017)) (q (w 0x2441a88191906 0x20044018a29143e 0x80c47f85a91446 0x27c42f483ef0016) (w 0x9c2c181d70a62 0xbc5068087076e 0xc4ed801711c2 0xa44c4896f007e))) (q (q (w 0xecc00680050002 0x10400d8011081e 0xe5c02580068007 0x1b5c12389c90636) (w 0x3a003c02d003a 0x1b5c00385eb009a 0xedc006801b0006 0x30cc64180148007)) (q (w 0x20c43ed882b092a 0x1ff43f987f90f0a 0x83439d827b0166 0x1b1c00b82ef11c2) (w 0x27ec47f857b0bd2 0x13cc0098a0d03ae 0x268c500802f007e 0x27a44c481670d5e)))) (q (q (w 0xf2c0028029004a 0xc006800113e2 0x25bc27a89b9076e 0x4b404340078002) (w 0x44f884f51372 0x276c09783b70006 0x25bc0028029000e 0x1b5c02640038002)) (w 0x3400089890006 0x2f7000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h64 h81 h92 h94 h112 h116 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3718,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z809,Z4156,Z809,Z809⟩,Z1808,(R Z2592 u122 122)⟩,⟨⟨Z258,Z3887,Z258,Z258⟩,(R u94 (R u85 Z1110 85) 94),(R u101 Z1995 101),(R u57 Z2923 57)⟩,⟨⟨Z489,Z3979,Z489,Z489⟩,Z1352,Z2217,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z609,Z4071,Z609,Z609⟩,Z1577,Z2344,Z3454⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z904 u20 20),(R Z1843 u52 52),(R u116 Z2688 116)⟩,⟨⟨(R Z323 u5 5),(R Z3922 u20 20),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1169 85),(R u120 Z2049 120),(R u57 Z2947 57)⟩,⟨⟨Z515,(R Z4020 u20 20),Z515,Z515⟩,Z1395,Z2233,(R Z3262 u128 128)⟩,⟨⟨(R Z665 u69 69),Z4092,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1600,Z2383,Z3559⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,(R u1 Z102 1),(R u1 Z102 1)⟩,Z968,(R u101 Z1898 101),Z2770⟩,⟨⟨Z402,Z3939,Z402,Z402⟩,Z1225,Z2117,(R u57 Z3011 57)⟩,⟨⟨Z539,Z4037,Z539,Z539⟩,(R u94 (R u85 Z1475 85) 94),Z2259,Z3322⟩,⟨⟨Z744,(R Z4115 u112 112),Z744,Z744⟩,(R u101 (R u65 Z1703 65) 101),Z2421,Z3613⟩⟩,⟨⟨⟨Z150,Z3862,Z150,Z150⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),(R u120 Z2842 120)⟩,⟨⟨Z465,Z3958,Z465,Z465⟩,(R Z1282 u81 81),(R Z2169 u122 122),(R Z3076 u52 52)⟩,⟨⟨Z559,Z4054,Z559,Z559⟩,(R u94 Z1542 94),(R u101 Z2304 101),Z3380⟩,⟨⟨Z782,(R Z4133 u112 112),Z782,Z782⟩,Z1755,(R u64 Z2447 64),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z817,Z4160,Z817,Z817⟩,Z1813,(R Z2616 u52 52)⟩,⟨⟨(R Z270 u5 5),(R Z3900 u20 20),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1133 21),(R u101 Z1999 101),(R u57 Z2928 57)⟩,⟨⟨Z497,Z3985,Z497,Z497⟩,Z1364,Z2221,(R u64 Z3219 64)⟩,⟨⟨(R Z616 u92 92),Z4076,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1584,Z2348,Z3467⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R u65 Z64 65),(R u65 Z64 65)⟩,Z923,Z1866,(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨Z345,Z3926,Z345,Z345⟩,Z1190,(R u57 Z2067 57),(R u57 Z2951 57)⟩,⟨⟨Z519,(R Z4024 u20 20),Z519,Z519⟩,Z1401,Z2237,(R u64 Z3270 64)⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,(R u94 Z1634 94),Z2389,Z3568⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3824,(R u65 Z116 65),(R u65 Z116 65)⟩,Z979,(R u37 Z1906 37),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z408 1),Z3945,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,Z2139,(R u57 Z3015 57)⟩,⟨⟨Z544,(R Z4041 u112 112),Z544,Z544⟩,(R u85 Z1487 85),Z2269,Z3328⟩,⟨⟨Z755,Z4119,Z755,Z755⟩,Z1724,Z2427,Z3620⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3867,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u85 Z1068 85),(R u101 Z1940 101),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨Z471,Z3964,Z471,Z471⟩,(R Z1309 u30 30),Z2191,(R u57 Z3111 57)⟩,⟨⟨Z573,Z4058,Z573,Z573⟩,(R u94 Z1546 94),Z2325,Z3410⟩,⟨⟨Z787,(R Z4138 u112 112),Z787,Z787⟩,Z1765,(R u57 Z2490 57),Z3668⟩⟩⟩,⟨⟨⟨⟨Z35,Z3749,Z35,Z35⟩,⟨(R Z827 u112 112),Z4167,(R Z827 u112 112),(R Z827 u112 112)⟩,Z1819,Z2646⟩,⟨⟨Z292,(R Z3909 u112 112),Z292,Z292⟩,(R u21 Z1145 21),Z2020,(R u121 Z2937 121)⟩,⟨⟨Z501,Z4003,Z501,Z501⟩,Z1381,Z2225,Z3237⟩,⟨⟨Z621,Z4081,Z621,Z621⟩,Z1588,Z2362,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z932 u81 81),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3930,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u120 Z1215 120),(R u57 Z2080 57),(R u57 Z2955 57)⟩,⟨⟨Z524,(R Z4028 u20 20),Z524,Z524⟩,Z1410,Z2241,(R u64 Z3277 64)⟩,⟨⟨(R u94 Z709 94),Z4104,(R u94 Z709 94),(R u94 Z709 94)⟩,(R (R Z1657 u92 92) u128 128),Z2394,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3835,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z986 u81 81),(R u37 Z1911 37),Z2804⟩,⟨⟨(R u65 Z437 65),Z3949,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1248 57),Z2143,(R u121 Z3029 121)⟩,⟨⟨Z548,Z4045,Z548,Z548⟩,(R u94 Z1532 94),(R Z2275 u112 112),Z3337⟩,⟨⟨Z773,(R Z4124 u112 112),Z773,Z773⟩,Z1729,(R Z2431 u112 112),Z3645⟩⟩,⟨⟨⟨Z178,Z3873,Z178,Z178⟩,(R u21 Z1079 21),(R u37 Z1961 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z475,Z3969,Z475,Z475⟩,(R Z1313 u30 30),Z2195,(R u121 Z3143 121)⟩,⟨⟨Z589,Z4063,Z589,Z589⟩,Z1553,Z2333,Z3433⟩,⟨⟨Z792,Z4145,Z792,Z792⟩,Z1774,(R Z2562 u52 52),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,Z883,Z1831,(R u116 Z2683 116)⟩,⟨⟨Z300,Z3916,Z300,Z300⟩,(R u85 Z1159 85),Z2029,(R u121 Z2941 121)⟩,⟨⟨Z506,Z4015,Z506,Z506⟩,(R Z1390 u92 92),Z2229,(R Z3258 u128 128)⟩,⟨⟨Z645,(R Z4085 u112 112),Z645,Z645⟩,Z1595,Z2374,Z3525⟩⟩,⟨⟨⟨Z88,Z3792,Z88,Z88⟩,Z956,(R u101 Z1892 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z366,Z3934,Z366,Z366⟩,Z1219,(R u121 Z2100 121),(R u57 Z3001 57)⟩,⟨⟨Z530,(R Z4033 u20 20),Z530,Z530⟩,(R u21 Z1461 21),Z2252,Z3317⟩,⟨⟨Z734,Z4111,Z734,Z734⟩,(R u37 (R u1 Z1677 1) 37),Z2401,Z3585⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u116 Z1031 116),Z1931,(R Z2830 u56 56)⟩,⟨⟨Z459,Z3953,Z459,Z459⟩,(R u121 Z1268 121),(R Z2164 u122 122),(R u121 Z3039 121)⟩,⟨⟨Z555,Z4050,Z555,Z555⟩,(R u94 Z1538 94),(R u37 Z2290 37),Z3351⟩,⟨⟨Z778,Z4128,Z778,Z778⟩,Z1749,Z2439,Z3654⟩⟩,⟨⟨⟨Z184,Z3878,Z184,Z184⟩,(R u21 Z1086 21),(R u101 Z1985 101),(R u57 Z2918 57)⟩,⟨⟨Z479,Z3973,Z479,Z479⟩,(R (R Z1338 u92 92) u122 122),Z2203,(R u64 Z3172 64)⟩,⟨⟨Z596,Z4067,Z596,Z596⟩,Z1560,Z2340,Z3446⟩,⟨⟨Z804,Z4149,Z804,Z804⟩,Z1788,(R Z2567 u52 52),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z4157,Z811,Z811⟩,Z1809,Z2594⟩,⟨⟨Z261,Z3888,Z261,Z261⟩,(R u94 (R u85 Z1111 85) 94),(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨⟨Z492,Z3980,Z492,Z492⟩,Z1358,Z2218,Z3211⟩,⟨⟨(R Z612 u92 92),Z4072,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1580,Z2345,Z3456⟩⟩,⟨⟨⟨Z61,Z3764,Z61,Z61⟩,(R Z906 u20 20),(R Z1844 u52 52),(R u116 Z2689 116)⟩,⟨⟨Z332,Z3923,Z332,Z332⟩,(R u85 Z1170 85),(R u120 Z2053 120),(R u57 Z2948 57)⟩,⟨⟨Z516,(R Z4021 u20 20),Z516,Z516⟩,Z1397,Z2234,Z3263⟩,⟨⟨(R Z666 u69 69),Z4097,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1603,Z2385,Z3563⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,(R u101 Z1901 101),Z2771⟩,⟨⟨Z403,Z3940,Z403,Z403⟩,(R u120 Z1226 120),Z2124,(R u57 Z3012 57)⟩,⟨⟨Z541,Z4038,Z541,Z541⟩,(R u94 (R u85 Z1478 85) 94),Z2263,Z3323⟩,⟨⟨Z747,Z4116,Z747,Z747⟩,(R u101 (R u65 Z1704 65) 101),Z2424,Z3614⟩⟩,⟨⟨⟨Z154,Z3863,Z154,Z154⟩,(R u85 Z1060 85),(R u101 Z1937 101),Z2850⟩,⟨⟨Z466,Z3959,Z466,Z466⟩,Z1288,Z2170,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z560,Z4055,Z560,Z560⟩,(R u94 Z1543 94),(R u101 Z2311 101),Z3390⟩,⟨⟨Z783,(R Z4134 u112 112),Z783,Z783⟩,Z1756,(R u64 Z2449 64),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z820,Z4161,Z820,Z820⟩,Z1814,(R Z2618 u52 52)⟩,⟨⟨Z286,Z3901,Z286,Z286⟩,(R u21 Z1140 21),(R u101 Z2000 101),(R u57 Z2929 57)⟩,⟨⟨Z498,Z3987,Z498,Z498⟩,Z1365,Z2222,(R u64 Z3220 64)⟩,⟨⟨(R Z617 u92 92),Z4077,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1585,Z2349,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,Z924,(R u37 Z1873 37),(R u116 Z2693 116)⟩,⟨⟨Z346,Z3927,Z346,Z346⟩,(R (R Z1204 u20 20) u56 56),(R u57 Z2070 57),(R u57 Z2952 57)⟩,⟨⟨Z520,(R (R Z4025 u20 20) u112 112),Z520,Z520⟩,Z1404,Z2238,(R u64 Z3271 64)⟩,⟨⟨(R Z692 u30 30),Z4101,(R Z692 u30 30),(R Z692 u30 30)⟩,(R u94 Z1635 94),Z2390,Z3569⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,Z980,(R u37 Z1907 37),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z417 1),Z3946,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1239 57),Z2140,(R u121 Z3026 121)⟩,⟨⟨Z545,Z4042,Z545,Z545⟩,(R u94 Z1527 94),(R Z2270 u112 112),Z3329⟩,⟨⟨Z757,Z4121,Z757,Z757⟩,Z1726,Z2428,Z3632⟩⟩,⟨⟨⟨Z172,Z3868,Z172,Z172⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1958,(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨Z472,Z3965,Z472,Z472⟩,(R Z1310 u30 30),Z2192,Z3129⟩,⟨⟨Z579,Z4059,Z579,Z579⟩,(R u94 Z1547 94),Z2329,Z3412⟩,⟨⟨Z788,(R Z4139 u112 112),Z788,Z788⟩,Z1770,(R Z2537 u81 81),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3752,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 (R u1 Z836 1) 21),Z1820,(R u116 Z2677 116)⟩,⟨⟨(R Z294 u69 69),Z3910,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1154,Z2022,(R u121 Z2938 121)⟩,⟨⟨Z503,Z4006,Z503,Z503⟩,Z1384,Z2226,Z3251⟩,⟨⟨Z622,Z4082,Z622,Z622⟩,Z1589,Z2365,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z934 u81 81),(R u101 Z1889 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z353,(R Z3931 u112 112),Z353,Z353⟩,Z1216,Z2086,(R u57 Z2956 57)⟩,⟨⟨Z525,(R Z4029 u20 20),Z525,Z525⟩,Z1413,Z2242,(R u64 Z3280 64)⟩,⟨⟨(R u94 Z713 94),(R Z4105 u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,Z1659,Z2395,Z3577⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3840,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z988 u81 81),(R u37 Z1912 37),Z2806⟩,⟨⟨(R u65 Z440 65),Z3950,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1251 57),Z2154,(R u121 Z3036 121)⟩,⟨⟨Z550,Z4047,Z550,Z550⟩,(R u94 Z1533 94),(R u37 Z2278 37),Z3339⟩,⟨⟨Z775,Z4125,Z775,Z775⟩,Z1730,(R Z2432 u112 112),Z3651⟩⟩,⟨⟨⟨Z179,Z3874,Z179,Z179⟩,(R u21 Z1080 21),(R u37 Z1969 37),(R u57 Z2914 57)⟩,⟨⟨Z476,Z3970,Z476,Z476⟩,(R Z1314 u30 30),Z2196,(R u121 Z3144 121)⟩,⟨⟨Z590,Z4064,Z590,Z590⟩,Z1554,Z2335,Z3436⟩,⟨⟨Z793,Z4146,Z793,Z793⟩,Z1775,(R Z2563 u52 52),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,Z900,(R Z1839 u52 52),(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨Z305,Z3917,Z305,Z305⟩,(R u85 Z1166 85),(R Z2034 u56 56),(R u121 Z2942 121)⟩,⟨⟨Z510,(R Z4017 u20 20),Z510,Z510⟩,(R Z1391 u92 92),Z2230,(R Z3259 u128 128)⟩,⟨⟨Z648,(R Z4086 u112 112),Z648,Z648⟩,Z1597,Z2375,Z3543⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z957 u20 20),(R u101 Z1894 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z372,Z3935,Z372,Z372⟩,(R u120 Z1221 120),(R u121 Z2102 121),(R u57 Z3002 57)⟩,⟨⟨Z531,Z4034,Z531,Z531⟩,(R u21 Z1464 21),Z2253,Z3318⟩,⟨⟨Z736,Z4112,Z736,Z736⟩,(R u37 (R u1 Z1678 1) 37),Z2406,Z3594⟩⟩,⟨⟨⟨Z139,Z3859,Z139,Z139⟩,(R Z1036 u92 92),(R u101 Z1932 101),(R u120 Z2837 120)⟩,⟨⟨Z460,Z3954,Z460,Z460⟩,(R u121 Z1271 121),(R Z2166 u122 122),(R u121 Z3040 121)⟩,⟨⟨Z556,Z4051,Z556,Z556⟩,(R u94 Z1539 94),(R u37 Z2291 37),Z3353⟩,⟨⟨Z779,Z4130,Z779,Z779⟩,Z1751,(R u64 Z2441 64),Z3656⟩⟩,⟨⟨⟨Z186,Z3880,Z186,Z186⟩,(R u94 (R u85 Z1104 85) 94),(R u101 Z1986 101),(R u57 Z2920 57)⟩,⟨⟨Z480,Z3974,Z480,Z480⟩,Z1341,Z2205,(R Z3183 u30 30)⟩,⟨⟨Z598,Z4068,Z598,Z598⟩,Z1565,Z2341,Z3449⟩,⟨⟨Z805,Z4151,Z805,Z805⟩,Z1796,(R u116 Z2579 116),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z814,Z4158,Z814,Z814⟩,Z1811,Z2610⟩,⟨⟨Z262,Z3896,Z262,Z262⟩,Z1129,(R u101 Z1997 101),(R u57 Z2926 57)⟩,⟨⟨Z495,(R Z3981 u20 20),Z495,Z495⟩,Z1362,Z2219,(R u64 Z3213 64)⟩,⟨⟨(R Z614 u92 92),Z4073,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1582,Z2346,Z3458⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,(R u65 Z62 65),(R u65 Z62 65)⟩,Z920,(R u116 Z1858 116),(R u120 (R u116 Z2690 116) 120)⟩,⟨⟨Z334,Z3924,Z334,Z334⟩,(R u85 Z1171 85),(R Z2059 u112 112),(R u57 Z2949 57)⟩,⟨⟨Z517,(R Z4022 u20 20),Z517,Z517⟩,Z1398,Z2235,(R u64 Z3265 64)⟩,⟨⟨(R Z668 u69 69),Z4098,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1606,Z2387,Z3564⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,(R u101 (R Z1904 u69 69) 101),(R Z2777 u56 56)⟩,⟨⟨Z404,(R Z3943 u20 20),Z404,Z404⟩,(R u120 Z1227 120),Z2135,(R u57 Z3013 57)⟩,⟨⟨Z542,Z4039,Z542,Z542⟩,(R u94 (R u85 Z1481 85) 94),Z2264,Z3325⟩,⟨⟨Z748,Z4117,Z748,Z748⟩,Z1712,Z2425,Z3615⟩⟩,⟨⟨⟨Z156,Z3864,Z156,Z156⟩,(R u85 Z1062 85),(R u101 Z1938 101),Z2852⟩,⟨⟨Z469,Z3960,Z469,Z469⟩,Z1296,Z2183,Z3105⟩,⟨⟨Z564,(R Z4056 u112 112),Z564,Z564⟩,(R u94 Z1544 94),(R u101 Z2316 101),Z3395⟩,⟨⟨Z784,(R Z4135 u112 112),Z784,Z784⟩,Z1758,(R u64 Z2451 64),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3745,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z825 u112 112),Z4165,(R Z825 u112 112),(R Z825 u112 112)⟩,Z1815,(R Z2619 u52 52)⟩,⟨⟨Z288,Z3902,Z288,Z288⟩,(R u21 Z1142 21),Z2011,(R u121 Z2935 121)⟩,⟨⟨Z499,Z3997,Z499,Z499⟩,Z1366,Z2223,(R u64 Z3221 64)⟩,⟨⟨Z618,Z4078,Z618,Z618⟩,Z1586,Z2353,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,(R u65 Z67 65),(R u65 Z67 65)⟩,Z925,(R u37 Z1875 37),(R u116 Z2697 116)⟩,⟨⟨(R Z348 u69 69),Z3928,(R Z348 u69 69),(R Z348 u69 69)⟩,(R (R Z1205 u20 20) u56 56),(R u57 Z2074 57),(R u57 Z2953 57)⟩,⟨⟨Z521,(R Z4026 u20 20),Z521,Z521⟩,Z1406,Z2239,(R u64 Z3274 64)⟩,⟨⟨(R Z694 u30 30),Z4102,(R Z694 u30 30),(R Z694 u30 30)⟩,Z1640,Z2391,Z3570⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,Z981,(R u37 Z1909 37),(R u120 Z2793 120)⟩,⟨⟨Z429,Z3947,Z429,Z429⟩,(R u57 Z1242 57),Z2141,(R u121 Z3027 121)⟩,⟨⟨Z546,Z4043,Z546,Z546⟩,(R u94 Z1529 94),(R Z2271 u112 112),Z3330⟩,⟨⟨Z768,Z4122,Z768,Z768⟩,Z1727,(R Z2429 u112 112),Z3635⟩⟩,⟨⟨⟨Z173,Z3870,Z173,Z173⟩,Z1076,(R u37 Z1959 37),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨Z473,Z3966,Z473,Z473⟩,(R Z1311 u30 30),Z2193,(R u121 Z3132 121)⟩,⟨⟨Z587,Z4060,Z587,Z587⟩,(R u94 Z1550 94),Z2330,Z3427⟩,⟨⟨Z789,(R Z4140 u112 112),Z789,Z789⟩,Z1771,Z2541,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z842 1) 21),Z1822,(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨(R Z297 u69 69),Z3912,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1156 85),Z2024,(R u121 Z2939 121)⟩,⟨⟨Z504,Z4011,Z504,Z504⟩,(R Z1388 u92 92),Z2227,Z3253⟩,⟨⟨(R Z642 u5 5),Z4083,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1591,Z2372,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,Z936,(R u101 Z1890 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z359,Z3932,Z359,Z359⟩,(R u120 Z1217 120),(R u121 Z2093 121),Z2999⟩,⟨⟨Z528,(R Z4031 u20 20),Z528,Z528⟩,(R Z1415 u20 20),Z2243,(R u64 Z3283 64)⟩,⟨⟨Z719,Z4108,Z719,Z719⟩,(R u37 (R u1 Z1666 1) 37),Z2399,Z3578⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3841,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u116 Z1019 116),(R u37 Z1913 37),Z2823⟩,⟨⟨(R u65 Z441 65),Z3951,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1256,Z2158,(R u121 Z3037 121)⟩,⟨⟨Z551,Z4048,Z551,Z551⟩,(R u94 Z1536 94),(R u37 Z2285 37),Z3341⟩,⟨⟨Z776,Z4126,Z776,Z776⟩,Z1732,(R Z2433 u112 112),Z3652⟩⟩,⟨⟨⟨Z181,Z3875,Z181,Z181⟩,(R u21 Z1082 21),(R u37 Z1972 37),(R u57 Z2916 57)⟩,⟨⟨Z477,Z3971,Z477,Z477⟩,(R u94 Z1319 94),Z2197,Z3158⟩,⟨⟨Z591,Z4065,Z591,Z591⟩,Z1558,Z2336,Z3437⟩,⟨⟨Z795,Z4147,Z795,Z795⟩,Z1782,(R Z2564 u52 52),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,Z901,Z1840,(R u120 (R u116 Z2685 116) 120)⟩,⟨⟨Z308,Z3918,Z308,Z308⟩,(R u85 Z1167 85),(R u120 Z2043 120),(R u121 Z2944 121)⟩,⟨⟨Z512,(R Z4018 u20 20),Z512,Z512⟩,(R Z1392 u92 92),Z2231,(R Z3260 u128 128)⟩,⟨⟨Z651,Z4087,Z651,Z651⟩,Z1598,(R Z2379 u112 112),Z3546⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z959 u20 20),(R u101 Z1895 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z378,Z3937,Z378,Z378⟩,Z1222,(R u121 Z2106 121),(R u57 Z3003 57)⟩,⟨⟨Z532,Z4035,Z532,Z532⟩,(R u21 Z1467 21),Z2257,Z3319⟩,⟨⟨Z737,Z4113,Z737,Z737⟩,(R u101 (R u65 Z1692 65) 101),Z2408,Z3606⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,(R u21 Z1046 21),(R u101 Z1933 101),(R u120 Z2840 120)⟩,⟨⟨Z462,Z3955,Z462,Z462⟩,(R u121 Z1274 121),(R Z2167 u122 122),(R u121 Z3041 121)⟩,⟨⟨Z557,Z4052,Z557,Z557⟩,(R u94 Z1540 94),(R u37 Z2294 37),Z3359⟩,⟨⟨Z780,Z4131,Z780,Z780⟩,Z1752,(R u64 Z2443 64),Z3658⟩⟩,⟨⟨⟨Z187,Z3881,Z187,Z187⟩,(R u94 (R u85 Z1107 85) 94),(R u101 Z1987 101),(R u57 Z2921 57)⟩,⟨⟨Z486,Z3976,Z486,Z486⟩,Z1346,Z2209,(R u94 Z3193 94)⟩,⟨⟨Z602,Z4069,Z602,Z602⟩,Z1570,Z2342,Z3451⟩,⟨⟨Z806,Z4152,Z806,Z806⟩,Z1799,(R u116 Z2580 116),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z815,Z4159,Z815,Z815⟩,Z1812,(R Z2615 u52 52)⟩,⟨⟨Z264,Z3897,Z264,Z264⟩,(R u21 Z1130 21),(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨⟨Z496,Z3983,Z496,Z496⟩,Z1363,Z2220,(R u64 Z3214 64)⟩,⟨⟨(R Z615 u92 92),Z4074,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1583,Z2347,Z3465⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R u65 Z63 65),(R u65 Z63 65)⟩,Z921,(R u116 Z1860 116),(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨Z336,Z3925,Z336,Z336⟩,Z1180,Z2064,(R u57 Z2950 57)⟩,⟨⟨Z518,(R Z4023 u20 20),Z518,Z518⟩,Z1400,Z2236,(R u64 Z3267 64)⟩,⟨⟨(R Z669 u69 69),Z4099,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1627 u30 30),Z2388,Z3566⟩⟩,⟨⟨⟨Z113,Z3823,Z113,Z113⟩,Z971,Z1905,(R u120 Z2790 120)⟩,⟨⟨Z405,Z3944,Z405,Z405⟩,(R u120 Z1228 120),Z2138,(R u57 Z3014 57)⟩,⟨⟨Z543,Z4040,Z543,Z543⟩,(R u85 Z1484 85),Z2265,Z3327⟩,⟨⟨Z749,Z4118,Z749,Z749⟩,Z1723,Z2426,Z3619⟩⟩,⟨⟨⟨Z159,Z3866,Z159,Z159⟩,(R u85 Z1066 85),(R u101 Z1939 101),Z2858⟩,⟨⟨Z470,(R Z3963 u20 20),Z470,Z470⟩,Z1302,Z2188,(R u57 Z3106 57)⟩,⟨⟨Z565,Z4057,Z565,Z565⟩,(R u94 Z1545 94),(R u101 Z2317 101),Z3408⟩,⟨⟨Z786,(R Z4136 u112 112),Z786,Z786⟩,Z1761,Z2457,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3746,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z826 u112 112),Z4166,(R Z826 u112 112),(R Z826 u112 112)⟩,Z1818,(R u116 Z2626 116)⟩,⟨⟨Z289,Z3903,Z289,Z289⟩,(R u21 Z1144 21),Z2016,(R u121 Z2936 121)⟩,⟨⟨Z500,(R Z3999 u112 112),Z500,Z500⟩,Z1367,Z2224,Z3231⟩,⟨⟨Z619,Z4079,Z619,Z619⟩,Z1587,Z2361,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R u65 Z68 65),(R u65 Z68 65)⟩,Z929,(R u37 Z1879 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z349 u69 69),Z3929,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1213,(R u57 Z2076 57),(R u57 Z2954 57)⟩,⟨⟨Z522,(R Z4027 u20 20),Z522,Z522⟩,Z1407,Z2240,(R u64 Z3276 64)⟩,⟨⟨(R Z697 u30 30),Z4103,(R Z697 u30 30),(R Z697 u30 30)⟩,(R u94 Z1646 94),Z2392,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3833,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z985 u81 81),(R u37 Z1910 37),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z434 65),Z3948,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1245 57),Z2142,(R u121 Z3028 121)⟩,⟨⟨Z547,Z4044,Z547,Z547⟩,(R u94 Z1530 94),(R Z2274 u112 112),Z3331⟩,⟨⟨Z771,Z4123,Z771,Z771⟩,Z1728,(R Z2430 u112 112),Z3644⟩⟩,⟨⟨⟨Z175,Z3871,Z175,Z175⟩,(R u21 Z1077 21),(R u37 Z1960 37),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨Z474,Z3967,Z474,Z474⟩,Z1312,Z2194,(R u121 Z3137 121)⟩,⟨⟨Z588,Z4062,Z588,Z588⟩,(R u94 Z1551 94),Z2332,Z3432⟩,⟨⟨Z790,Z4142,Z790,Z790⟩,Z1773,Z2551,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3757,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R u1 Z847 1) 21),Z1825,(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨(R Z298 u69 69),Z3915,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),Z2026,(R u121 Z2940 121)⟩,⟨⟨Z505,Z4013,Z505,Z505⟩,(R Z1389 u92 92),Z2228,Z3257⟩,⟨⟨(R Z644 u5 5),Z4084,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1592,Z2373,Z3524⟩⟩,⟨⟨⟨Z87,Z3791,Z87,Z87⟩,Z954,(R u101 Z1891 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z365,Z3933,Z365,Z365⟩,(R u120 Z1218 120),(R u121 Z2096 121),(R u57 Z3000 57)⟩,⟨⟨Z529,(R Z4032 u20 20),Z529,Z529⟩,Z1447,Z2251,(R u64 (R Z3286 u56 56) 64)⟩,⟨⟨Z724,Z4109,Z724,Z724⟩,(R u37 (R u1 Z1672 1) 37),Z2400,Z3579⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u116 Z1025 116),(R u37 Z1915 37),Z2824⟩,⟨⟨Z455,(R Z3952 u112 112),Z455,Z455⟩,(R u121 Z1265 121),Z2161,(R u121 Z3038 121)⟩,⟨⟨Z554,Z4049,Z554,Z554⟩,(R u94 Z1537 94),(R u37 Z2287 37),Z3349⟩,⟨⟨Z777,Z4127,Z777,Z777⟩,Z1735,(R u64 Z2438 64),Z3653⟩⟩,⟨⟨⟨Z182,Z3876,Z182,Z182⟩,(R u21 Z1083 21),(R u37 Z1974 37),(R u57 Z2917 57)⟩,⟨⟨Z478,(R Z3972 u112 112),Z478,Z478⟩,(R u94 Z1331 94),Z2201,(R u64 Z3160 64)⟩,⟨⟨Z592,Z4066,Z592,Z592⟩,Z1559,Z2339,Z3439⟩,⟨⟨Z796,Z4148,Z796,Z796⟩,Z1785,(R Z2565 u52 52),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,Z903,(R Z1842 u52 52),(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨Z309,Z3919,Z309,Z309⟩,(R u85 Z1168 85),(R u120 Z2047 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z513,(R Z4019 u20 20),Z513,Z513⟩,Z1393,Z2232,(R Z3261 u128 128)⟩,⟨⟨Z660,Z4089,Z660,Z660⟩,Z1599,Z2382,Z3547⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,Z967,(R u101 Z1896 101),Z2753⟩,⟨⟨Z400,Z3938,Z400,Z400⟩,(R u120 Z1223 120),(R u121 Z2109 121),(R u57 Z3010 57)⟩,⟨⟨Z538,Z4036,Z538,Z538⟩,(R Z1470 u30 30),Z2258,Z3321⟩,⟨⟨Z743,Z4114,Z743,Z743⟩,(R u101 (R u65 Z1698 65) 101),Z2420,Z3608⟩⟩,⟨⟨⟨Z148,Z3861,Z148,Z148⟩,(R u21 Z1057 21),(R u101 Z1935 101),(R u120 Z2841 120)⟩,⟨⟨Z463,Z3956,Z463,Z463⟩,(R u121 Z1277 121),(R Z2168 u122 122),Z3052⟩,⟨⟨Z558,Z4053,Z558,Z558⟩,(R u94 Z1541 94),Z2299,Z3372⟩,⟨⟨Z781,Z4132,Z781,Z781⟩,Z1753,(R u64 Z2445 64),Z3660⟩⟩,⟨⟨⟨Z247,Z3885,Z247,Z247⟩,(R u85 Z1108 85),(R u101 Z1988 101),(R u57 Z2922 57)⟩,⟨⟨Z488,Z3978,Z488,Z488⟩,Z1349,Z2214,(R u94 Z3204 94)⟩,⟨⟨Z604,(R Z4070 u112 112),Z604,Z604⟩,Z1572,Z2343,Z3452⟩,⟨⟨Z808,Z4153,Z808,Z808⟩,Z1800,(R u116 Z2583 116),Z3716⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
