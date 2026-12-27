import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s1876763 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1974385) (lf 141838207991812) (lf 141838207991812)) (node (lf 1482900) (lf 14093884496544902398014) (lf 1482900) (lf 1482900)) (node (lf 16040714439) (lf 3408225) (lf 16040714439) (lf 16040714439)) (node (lf 53332689936415) (lf 109962437656616) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 12147990677) (lf 16779231442) (lf 12147990677) (lf 12147990677)) (node (lf 139101174472885) (lf 3162371) (lf 139101174472885) (lf 139101174472885)) (node (lf 14698602707) (lf 3359091) (lf 14698602707) (lf 14698602707)) (node (lf 108203214755541699262988326) (lf 138551351017536) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10625612834976808796176) (lf 974935) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14295867589) (lf 3309867) (lf 14295867589) (lf 14295867589)) (node (lf 16711950551) (lf 3506557) (lf 16711950551) (lf 16711950551)) (node (lf 16712016103) (lf 139654083887216) (lf 16712016103) (lf 16712016103))) (node (node (lf 7315365933) (lf 17114833147) (lf 7315365933) (lf 7315365933)) (node (lf 12101532530700077023240) (lf 3375445) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 53332555767885) (lf 109961766567966) (lf 53332555767885) (lf 53332555767885)) (lf 1639378441399271468))) (node (node (node (lf 1122313) (lf 13577312604388730732592) (lf 1122313) (lf 1122313)) (node (lf 4228177943) (lf 9445881521099733975230) (lf 4228177943) (lf 4228177943)) (node (lf 53331750412361) (lf 3228003) (lf 53331750412361) (lf 53331750412361)) (node (lf 105785658223678075989245982) (lf 109963242962996) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 47830836371463) (lf 8389566549) (lf 47830836371463) (lf 47830836371463)) (node (lf 8523341871) (lf 3252619) (lf 8523341871) (lf 8523341871)) (node (lf 12544308438262509879364) (lf 3375481) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135255904018630) (lf 131954818023496) (lf 135255904018630) (lf 135255904018630))) (node (node (lf 15100813471) (lf 17114783975) (lf 15100813471) (lf 15100813471)) (node (lf 56630151028807) (lf 3227973) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711950549) (lf 3441023) (lf 16711950549) (lf 16711950549)) (lf 128108608430249)) (node (node (lf 1450033) (lf 2072701) (lf 1450033) (lf 1450033)) (node (lf 1794255) (lf 3490133) (lf 1794255) (lf 1794255)) (node (lf 68725718556749) (lf 1572928) (lf 68725718556749) (lf 68725718556749)) (lf 1957999))) (node (node (node (lf 11342585993) (lf 958547) (lf 11342585993) (lf 11342585993)) (node (lf 532521) (lf 141304359002305) (lf 532521) (lf 532521)) (node (lf 62128917192721) (lf 3457383) (lf 62128917192721) (lf 62128917192721)) (node (lf 1585320401457250336) (lf 136351522422836) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 87970997764232) (lf 8121147495) (lf 87970997764232) (lf 87970997764232)) (node (lf 1153027620231151776) (lf 3449251) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 12544308438262509764628) (lf 3473785) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66527500755017) (lf 126458870415456) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1384489) (lf 16712130793) (lf 1384489) (lf 1384489)) (node (lf 12027736546106405347334) (lf 3408201) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040033) (lf 105562780467216) (lf 2040033) (lf 2040033)) (lf 16712016041)) (node (node (lf 434227) (lf 14020088513050138345532) (lf 434227) (lf 434227)) (node (lf 15906480325) (lf 3473751) (lf 15906480325) (lf 15906480325)) (node (lf 1826911) (lf 1835104) (lf 1826911) (lf 1826911)) (lf 69826572574799))) (node (node (node (lf 46732801122323) (lf 1007699) (lf 46732801122323) (lf 46732801122323)) (node (lf 1548349) (lf 141304224751841) (lf 1548349) (lf 1548349)) (node (lf 5704933395) (lf 3211631) (lf 5704933395) (lf 5704933395)) (node (lf 1933544) (lf 123158187999296) (lf 1933544) (lf 1933544))) (node (node (lf 1318945) (lf 8523800663) (lf 1318945) (lf 1318945)) (node (lf 46734143692805) (lf 3293467) (lf 46734143692805) (lf 46734143692805)) (node (lf 12618104422856248672326) (lf 3375485) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528037642281) (lf 139653010145376) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 15570641032) (lf 8389615707) (lf 15570641032) (lf 15570641032)) (node (lf 117661570236615) (lf 3244363) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967087323) (lf 105563585773596) (lf 14967087323) (lf 14967087323)) (lf 1941613)) (node (node (lf 33538661834773) (lf 1139548160517701820) (lf 33538661834773) (lf 33538661834773)) (node (lf 5302181903) (lf 3490139) (lf 5302181903) (lf 5302181903)) (node (lf 53332690001999) (lf 2064508) (lf 53332690001999) (lf 53332690001999)) (lf 13503584176538181550126)))) (node (node (node (node (lf 1409359877) (lf 62129856946257) (lf 1409359877) (lf 1409359877)) (node (lf 12617949332) (lf 14093884494345342271550) (lf 12617949332) (lf 12617949332)) (node (lf 13893165199) (lf 3473761) (lf 13893165199) (lf 13893165199)) (node (lf 69825364451415) (lf 126455112319016) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 14295670933) (lf 8389599349) (lf 14295670933) (lf 14295670933)) (node (lf 139101174472861) (lf 3187075) (lf 139101174472861) (lf 139101174472861)) (node (lf 119861130461395) (lf 3391859) (lf 119861130461395) (lf 119861130461395)) (node (lf 108203214782563847118569510) (lf 139650862661696) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10805829789) (lf 17114800375) (lf 10805829789) (lf 10805829789)) (node (lf 116561924391109) (lf 3326251) (lf 116561924391109) (lf 116561924391109)) (node (lf 1843415) (lf 3359103) (lf 1843415) (lf 1843415)) (node (lf 15638257865) (lf 138555109113976) (lf 15638257865) (lf 15638257865))) (node (node (lf 4228259887) (lf 16980599003) (lf 4228259887) (lf 4228259887)) (node (lf 12101532530700077006856) (lf 3391829) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 68725987057749) (lf 123155906297886) (lf 68725987057749) (lf 68725987057749)) (lf 16980517101))) (node (node (node (lf 40134925950983) (lf 132507192107241) (lf 40134925950983) (lf 40134925950983)) (node (lf 532533) (lf 9445881521099197104318) (lf 532533) (lf 532533)) (node (lf 62127843434569) (lf 3342691) (lf 62127843434569) (lf 62127843434569)) (node (lf 140202699579551) (lf 123157382692916) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 5838725143) (lf 7852433461) (lf 5838725143) (lf 5838725143)) (node (lf 8523341855) (lf 3293443) (lf 8523341855) (lf 8523341855)) (node (lf 12544200348022960848916) (lf 3408249) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1908841) (lf 136352864600136) (lf 1908841) (lf 1908841))) (node (node (lf 12953329821) (lf 17114783959) (lf 12953329821) (lf 12953329821)) (node (lf 56630687899719) (lf 3211591) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711852233) (lf 3473791) (lf 16711852233) (lf 16711852233)) (lf 16712081641)) (node (node (lf 62125695688745) (lf 14020088513050675347548) (lf 62125695688745) (lf 62125695688745)) (node (lf 14631420108) (lf 3359063) (lf 14631420108) (lf 14631420108)) (node (lf 68725718556701) (lf 1638472) (lf 68725718556701) (lf 68725718556701)) (lf 69826572574823))) (node (node (node (lf 13490266249) (lf 1007735) (lf 13490266249) (lf 13490266249)) (node (lf 991297) (lf 141304358969585) (lf 991297) (lf 991297)) (node (lf 1728595) (lf 3506535) (lf 1728595) (lf 1728595)) (node (lf 1585320401323032608) (lf 138550545711156) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 10404224882845128286226) (lf 8121147479) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1153027620231053472) (lf 3383707) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1761367) (lf 3506553) (lf 1761367) (lf 1761367)) (node (lf 66527500754985) (lf 131956428636256) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 26940786663433) (lf 140754200477928) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027736550504854511622) (lf 3457353) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2040009) (lf 109960827043856) (lf 2040009) (lf 2040009)) (lf 136905372803241)) (node (node (lf 483379) (lf 14020088509751603462204) (lf 483379) (lf 483379)) (node (lf 15906611405) (lf 3490135) (lf 15906611405) (lf 15906611405)) (node (lf 53332690034775) (lf 1884262) (lf 53332690034775) (lf 53332690034775)) (lf 69826572574767))) (node (node (node (lf 46732801187861) (lf 811091) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311931) (lf 141304224751809) (lf 68723839311931) (lf 68723839311931)) (node (lf 5839151123) (lf 3375473) (lf 5839151123) (lf 5839151123)) (node (lf 1900740) (lf 126456722931776) (lf 1900740) (lf 1900740))) (node (node (lf 53328528793629) (lf 1040503) (lf 53328528793629) (lf 53328528793629)) (node (lf 1459208065542299652) (lf 3326241) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 12618104422856248672278) (lf 3391869) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 62129453998121) (lf 138553901154406) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 127555161366664) (lf 8389615675) (lf 127555161366664) (lf 127555161366664)) (node (lf 1646665) (lf 3293515) (lf 1646665) (lf 1646665)) (node (lf 1810525) (lf 123155772080156) (lf 1810525) (lf 1810525)) (lf 68727060930637)) (node (node (lf 4094074901) (lf 2089087) (lf 4094074901) (lf 4094074901)) (node (lf 7449862223) (lf 3211615) (lf 7449862223) (lf 7449862223)) (node (lf 69825498701911) (lf 2080894) (lf 69825498701911) (lf 69825498701911)) (lf 140203773452495)))) (node (node (node (node (lf 4630585349) (lf 13577312605488510992464) (lf 4630585349) (lf 4630585349)) (node (lf 516119) (lf 9445881521099734106334) (lf 516119) (lf 516119)) (node (lf 16040845519) (lf 3490145) (lf 16040845519) (lf 16040845519)) (node (lf 69825364418639) (lf 131952670539816) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1237015) (lf 8121131093) (lf 1237015) (lf 1237015)) (node (lf 138551351550108) (lf 3195139) (lf 138551351550108) (lf 138551351550108)) (node (lf 1744981) (lf 3506547) (lf 1744981) (lf 1744981)) (node (lf 135255904026855) (lf 123158724870216) (lf 135255904026855) (lf 135255904026855))) (node (node (lf 10805829777) (lf 16712130791) (lf 10805829777) (lf 10805829777)) (node (lf 1630279) (lf 3350935) (lf 1630279) (lf 1630279)) (node (lf 16711868617) (lf 3383707) (lf 16711868617) (lf 16711868617)) (node (lf 15638257833) (lf 139654620758136) (lf 15638257833) (lf 15638257833))) (node (node (lf 7449485359) (lf 17114816731) (lf 7449485359) (lf 7449485359)) (node (lf 181425459019852) (lf 3424597) (lf 181425459019852) (lf 181425459019852)) (node (lf 53332555767837) (lf 1376296) (lf 53332555767837) (lf 53332555767837)) (lf 16980484301))) (node (node (node (lf 40133315338245) (lf 141303419347121) (lf 40133315338245) (lf 40133315338245)) (node (lf 434217) (lf 9445881518900173848766) (lf 434217) (lf 434217)) (node (lf 62128917192777) (lf 3359079) (lf 62128917192777) (lf 62128917192777)) (node (lf 1585320401457348688) (lf 126455917625396) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 5838659591) (lf 2023543) (lf 5838659591) (lf 5838659591)) (node (lf 140200686117023) (lf 3326211) (lf 140200686117023) (lf 140200686117023)) (node (lf 12544308438262509879316) (lf 3424633) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129454243913) (lf 138551887888456) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 15100813469) (lf 16577781975) (lf 15100813469) (lf 15100813469)) (node (lf 47833655336967) (lf 3342663) (lf 47833655336967) (lf 47833655336967)) (node (lf 2040021) (lf 3506559) (lf 2040021) (lf 2040021)) (lf 16175145129)) (node (node (lf 62126769446959) (lf 14020088513050675347516) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241755205) (lf 3408215) (lf 6241755205) (lf 6241755205)) (node (lf 139103053766813) (lf 1736788) (lf 139103053766813) (lf 139103053766813)) (lf 62129856897103))) (node (node (node (lf 1812111379) (lf 974931) (lf 1812111379) (lf 1812111379)) (node (lf 991273) (lf 141304358969537) (lf 991273) (lf 991273)) (node (lf 5839167571) (lf 3178861) (lf 5839167571) (lf 5839167571)) (node (lf 23757373539) (lf 139650057355316) (lf 23757373539) (lf 23757373539))) (node (node (lf 33537051025429) (lf 991351) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 3178773) (lf 1613893) (lf 1613893)) (node (lf 52232641470535) (lf 3187075) (lf 52232641470535) (lf 52232641470535)) (node (lf 57731273269289) (lf 136354475212896) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 11812544648) (lf 2056315) (lf 11812544648) (lf 11812544648)) (node (lf 127008023060679) (lf 3490121) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376104027) (lf 86871887822876) (lf 6376104027) (lf 6376104027)) (lf 132506789159081)) (node (node (lf 417811) (lf 1153060609606910140) (lf 417811) (lf 417811)) (node (lf 6376005711) (lf 3391835) (lf 6376005711) (lf 6376005711)) (node (lf 69825498701915) (lf 1966192) (lf 69825498701915) (lf 69825498701915)) (lf 69826438291535))) (node (node (node (lf 46732801122309) (lf 111830139851395718072385586) (lf 46732801122309) (lf 46732801122309)) (node (lf 68723570810925) (lf 141303956250817) (lf 68723570810925) (lf 68723570810925)) (node (lf 14430150867) (lf 3457393) (lf 14430150867) (lf 14430150867)) (node (lf 1933508) (lf 131954281152576) (lf 1933508) (lf 1933508))) (node (node (lf 53328528793617) (lf 7986798679) (lf 53328528793617) (lf 53328528793617)) (node (lf 1459212463857246212) (lf 3162411) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 12618104419007622332438) (lf 3416479) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 66527500509225) (lf 139653412798566) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 163831125229612) (lf 8523833435) (lf 163831125229612) (lf 163831125229612)) (node (lf 12101532530700077023300) (lf 3342667) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 53332555817045) (lf 1294366) (lf 53332555817045) (lf 53332555817045)) (lf 68727060930605)) (node (node (lf 1540277) (lf 14093884496544902529118) (lf 1540277) (lf 1540277)) (node (lf 7449731087) (lf 3318163) (lf 7449731087) (lf 7449731087)) (node (lf 53332690001951) (lf 98967321215016) (lf 53332690001951) (lf 53332690001951)) (lf 131957436235982)))) (node (node (node (node (lf 4764803079) (lf 13577312605488242360368) (lf 4764803079) (lf 4764803079)) (node (lf 4228276247) (lf 9445881521099734106302) (lf 4228276247) (lf 4228276247)) (node (lf 16040714383) (lf 3514795) (lf 16040714383) (lf 16040714383)) (node (lf 69825364418591) (lf 105565196386356) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 5838659603) (lf 8121131061) (lf 5838659603) (lf 5838659603)) (node (lf 8523341883) (lf 3227907) (lf 8523341883) (lf 8523341883)) (node (lf 51132995510293) (lf 3252619) (lf 51132995510293) (lf 51132995510293)) (node (lf 135255501365446) (lf 126457259802696) (lf 135255501365446) (lf 135255501365446))) (node (node (lf 12953329823) (lf 16712130775) (lf 12953329823) (lf 12953329823)) (node (lf 47834058006599) (lf 3178821) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040023) (lf 3408255) (lf 2040023) (lf 2040023)) (node (lf 136904835915945) (lf 139654889193596) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7449600047) (lf 139654890217690) (lf 7449600047) (lf 7449600047)) (node (lf 1794253) (lf 3473749) (lf 1794253) (lf 1794253)) (node (lf 68725987057693) (lf 1474612) (lf 68725987057693) (lf 68725987057693)) (lf 138554573168844))) (node (node (node (lf 40134925950981) (lf 1007733) (lf 40134925950981) (lf 40134925950981)) (node (lf 991285) (lf 141304359002361) (lf 991285) (lf 991285)) (node (lf 53331750363153) (lf 3424615) (lf 53331750363153) (lf 53331750363153)) (node (lf 1585320401457348640) (lf 131953475846196) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 1220745) (lf 8523817079) (lf 1220745) (lf 1220745)) (node (lf 1581121) (lf 3350935) (lf 1581121) (lf 1581121)) (node (lf 12544308434414017740820) (lf 3449251) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129454243881) (lf 139651399532616) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 6912548903) (lf 1693419988264583272) (lf 6912548903) (lf 6912548903)) (node (lf 56630687948871) (lf 3375433) (lf 56630687948871) (lf 56630687948871)) (node (lf 1843401) (lf 1179664) (lf 1843401) (lf 1843401)) (lf 16712016073)) (node (node (lf 132504104607913) (lf 14020088513050675216444) (lf 132504104607913) (lf 132504104607913)) (node (lf 7315497029) (lf 3424599) (lf 7315497029) (lf 7315497029)) (node (lf 8265136760400524181660) (lf 1753174) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 62129856897071))) (node (node (node (lf 1220629) (lf 1007715) (lf 1220629) (lf 1220629)) (node (lf 4228358203) (lf 141304224751857) (lf 4228358203) (lf 4228358203)) (node (lf 6107603027) (lf 3309933) (lf 6107603027) (lf 6107603027)) (node (lf 15839592644) (lf 109964048269376) (lf 15839592644) (lf 15839592644))) (node (node (lf 8191210140627843072142) (lf 8523800679) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 3227925) (lf 46734412161093) (lf 46734412161093)) (node (lf 52232641372183) (lf 3219847) (lf 52232641372183) (lf 52232641372183)) (node (lf 66528037642313) (lf 138553498501216) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 15570698409) (lf 8523849851) (lf 15570698409) (lf 15570698409)) (node (lf 127008023109831) (lf 3195211) (lf 127008023109831) (lf 127008023109831)) (node (lf 104576584825608357357961242) (lf 1277980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136904835670185)) (node (node (lf 1482805) (lf 1153060609606779068) (lf 1482805) (lf 1482805)) (node (lf 6375989319) (lf 3440987) (lf 6375989319) (lf 6375989319)) (node (lf 53332690034719) (lf 2031736) (lf 53332690034719) (lf 53332690034719)) (lf 69826438291503))) (node (node (node (lf 10182836931262867980292) (lf 2056439) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115557138589) (lf 141303956119745) (lf 106115557138589) (lf 106115557138589)) (node (lf 14698586323) (lf 3482023) (lf 14698586323) (lf 14698586323)) (node (lf 108203214782563847118798918) (lf 136352327729216) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 53328528777233) (lf 974951) (lf 53328528777233) (lf 53328528777233)) (node (lf 14295834821) (lf 3244331) (lf 14295834821) (lf 14295834821)) (node (lf 1761493) (lf 3441021) (lf 1761493) (lf 1761493)) (node (lf 16175145191) (lf 138554572243056) (lf 16175145191) (lf 16175145191))) (node (node (lf 7315267629) (lf 8523833403) (lf 7315267629) (lf 7315267629)) (node (lf 12101532526851584983048) (lf 3359055) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 68725718605909) (lf 105563719991326) (lf 68725718605909) (lf 68725718605909)) (lf 1639371844329504812)) (node (node (lf 12617949332) (lf 14093884496544902529086) (lf 12617949332) (lf 12617949332)) (node (lf 100949364644900102929432590) (lf 3375457) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69825498701903) (lf 105564391079976) (lf 69825498701903) (lf 69825498701903)) (lf 139654084813006)))))
set_option maxRecDepth 65536 in
private def p1876763 : Prog := (q (q (q (q (q (q (q (q (w 0x4e21e4c0cb0271 0xa02067c0cf02f2 0x8ec05583cb84ae 0xf3608a813a8157) (w 0xf3e13582190251 0xbaa03fc09f00fd 0xf4e16783d1868a 0xc0419dc33d0675)) (q (w 0x7ac13f43d584d6 0xf6608a812c87af 0xe4a1edc3450685 0xe621eec38f03c6) (w 0xe8214cc29b0532 0xa6614c83b7053e 0xa7e0a981510749 0xa7c1da814f0755))) (q (q (w 0x9841488276829f 0xbac1a282e0853f 0xa5414783a0874b 0xf1c14d83a28757) (w 0xcdc16b43ab8756 0xed6050829e85af 0xd0c1dbc34505fd 0x8721efc191078f)) (q (w 0xe7a159c2b30642 0xeac1e183c50522 0xc4418f82f08643 0xf1619e82e28787) (w 0xdfe1bf81d1073d 0xc12175c3b705d5 0xcbc1724305860e 0x4e410c827c873f)))) (q (q (q (w 0x2160428280876f 0xd5213ac26104e9 0x54c1c8404b8096 0xd1418d43e18712) (w 0xb6a1f2c30d07c7 0x17407282c105fa 0x3e407e83b687cf 0x4ac108813081f3)) (q (w 0x11c05680b281fb 0x17415782c28167 0x4c618382e88257 0x16a161c28f04a5) (w 0x10c1b142e980de 0xf14195404d809a 0xc361a2830c86c7 0xd0a160c2c100b9))) (q (q (w 0xd8c127434387c6 0x7560ea82e8876f 0x9ba174c32f067d 0x3c40f342138426) (w 0x2fe05f819a87c7 0xbba1f4c0b501b9 0xfae1a482ef865e 0xf540c643ed8272)) (q (w 0x8e40bd813887ab 0xb8c19e82d087df 0x662171c0dd05a3 0xe401b43f183ca) (w 0xab615782ac87e7 0x16c0cd820d07c5 0xc1c179405b8332 0xabe1208138841b))))) (q (q (q (q (w 0x2ee15182c70175 0x882163c25704d5 0x914129426384c6 0xac419f826a85e7) (w 0xaba158c12d05ca 0xbac0c742af822a 0xb5618382d485cb 0x9ac07e839f067d)) (q (w 0x6640cd81d9016a 0xa9c00043e38452 0x3bc13542a78552 0x4340dd80e08553) (w 0xafe15f805c87eb 0xc7216cc2d901c9 0xa6c129431d863e 0xb4e18f82d287ef))) (q (q (w 0xa8e15182a10001 0x2ee00080bb0541 0xa860bd82e507dd 0xfba172c261050d) (w 0x22c1d543f9822a 0xfee00480e08757 0x2760ee809d04d9 0xe5a136c2eb0319)) (q (w 0xb5c17d43fd82a6 0x6620c4c18901ca 0xee216bc19b01e2 0x86c0cf42fb82a2) (w 0x7ac13e43b9827a 0x10060b5812c87ff 0x100e12281c1034d 0x4b2168c2d101c5)))) (q (q (q (w 0x94a202c3cd074a 0x7fa203c2450382 0x7dc1f341018202 0x86c0d041f783ea) (w 0xf641d2813c8813 0xe9608a823d0196 0x9ba055c1870155 0xc7c188440b82d6)) (q (w 0x9bc174832c8623 0x88c12b82e9849e 0xcb61f583cc863f 0xd8e12783630259) (w 0xe9e0de81b3074d 0x2aa1f5c1d90339 0x9040158187065a 0x61e1db84008157))) (q (q (w 0x2196c24d0351 0x4540c342ad855a 0x9e20c3c233044a 0x94a12ac1d904aa) (w 0xcbc18742798396 0xcbe0a88376861f 0x6c20043b7812a 0x45420244018456)) (q (w 0xa2c10f828c880b 0x1fe010807e843f 0x33a145c23d0791 0x8bc18f40cf847a) (w 0x3e60c280f8845f 0x2146c2290561 0xa9400042ab8556 0x17615e805c8003)))))) (q (q (q (q (q (w 0x392152c2db01c9 0xb7c07f40e585ba 0xac617a815681ff 0x55a15ec2f902ad) (w 0xc240ca415785ee 0x656185819485b7 0x87216ec3230439 0xd1407f421d864a)) (q (w 0xac619e82b081ff 0xaf216ec33d05b9 0xcd402e42bd860e 0x619b800080bb) (w 0xb2215bc327056d 0xc9c16d42c9864e 0xae617e82b885b7 0xa92155c2fd0555))) (q (q (w 0xb1415d42a585fa 0x3e611c80f88577 0xe3202dc1d100b5 0xe32162c3890196) (w 0x38a16fc38f03d6 0x98414442f5821a 0xa9418b81e08513 0xbe60ae812885ef)) (q (w 0x62c056824b0511 0x3cc13b418b8522 0x81412a827c81e7 0x9de148828884ab) (w 0x9ba148c1d90409 0x19414142fd84b6 0x26c17e406380c6 0x26e050837880cb)))) (q (q (q (w 0xbe2141c0a90581 0xa3c13a4117822e 0x27e04f83568583 0xd5a069c2cb01a5) (w 0x98c07542cb80fe 0x3ce07982c084c7 0xb060c783c704f9 0xba217cc25704f9)) (q (w 0x69210ac2150432 0xc1419942e98486 0xc1e08a836285fb 0x84a091c1230441) (w 0xcac098824f0682 0x2d41f54213878a 0x63c175813a8613 0xc2e0db824e831f))) (q (q (w 0xf441ed80850275 0x1ec09640858482 0x21419c82e104de 0x454115816304ae) (w 0xe040d8838280f7 0xc5e1f281a2810b 0x9e218fc4090515 0x7040cb42938526)) (q (w 0xc8e05a81d9032f 0x9e2192c2390795 0x7040d24327852e 0x3e407f4335848a) (w 0xf6c1e881f1018e 0x3fe1e1819e81f3 0x81219bc23707fd 0xcf60f583370686))))) (q (q (q (q (w 0xd0e1e8830d0771 0x94a1a2c2cf01c1 0x7a419a4363852a 0x11400880308707) (w 0xee61218362808b 0x66a1e1c1e30331 0xa121e3c3f10186 0x93a1e4c24303fa)) (q (w 0x8c04043cb844a 0x29c05483e687cb 0x58c12b82c087e3 0x6400e82ac8583) (w 0x10260e8825287ff 0x9f2061c0f10185 0xd8a078c25702f6 0x97416e436383a2))) (q (q (w 0x8e011836c881b 0xc1a079c26101e5 0x88c10943078466 0x84610882148427) (w 0xd0a03dc17b00f5 0x61407c4215847a 0xa4e121829281f3 0x3c2079c28f01e5)) (q (w 0x89418340f18472 0x3e608580f8860f 0x42e0ae816101c9 0xb6a042c3a70109) (w 0x19c04b82bf03ee 0x9ac192827d00c2 0xcec16e82b1069a 0x541e682ed041a)))) (q (q (q (w 0x8a411d8075004e 0x25c15f4015822a 0xc9413e806100ce 0x83419d834d04d6) (w 0x334016813d05da 0x8ec15a82b70546 0x18404b828280cf 0xcec1a6826b064a)) (q (w 0xafa03ac2ed041a 0xacc19c826b00c2 0x8ec04380970152 0x7c01a82bc83ef) (w 0xd3416e807901ca 0x6540fb8281068e 0x1d409c80c70196 0xb415382ab055a))) (q (q (w 0xca00fc0670476 0x7c41528157006a 0x2a402e831503be 0xc9413e8061012e) (w 0xcec1a682b904d6 0xbb410682ef00ea 0x8ec00a801f079a 0x2e405581150452)) (q (w 0x6541594015816e 0x32c0138087055a 0x4e409d8325019a 0x7e11d83d107b6) (w 0xb8413780150259 0x8a405c801f0672 0x4ac0ca4015822a 0x25c0548061043a))))))) (q (q (q (q (q (q (w 0x9ac13780cb010e 0xd0409c813b064a 0xb8409883d107b6 0x8a411d80150252) (w 0xb440944015822a 0xce065819e803f 0xd612782fd0325 0x18611e80cb0279)) (q (w 0xf140b482a90251 0x43c01a40678676 0x1e604a836480eb 0x21e088810f0751) (w 0x58c0c682eb0799 0x81c02f82f6812f 0xf7c19b410f840a 0x34616680d08257))) (q (q (w 0xef209dc10d040d 0x3920abc243048a 0x31c06e40e5855a 0xffc0ca41938212) (w 0xb620efc0cb019a 0x3920fbc17902e6 0x5ec00a4207816e 0x95c1eb401584ae)) (q (w 0xa060ee83e6843b 0xd92068c2ad01a1 0x95c2054283876e 0xb0a151c0990136) (w 0x8405242a58486 0xc7a052c07d0102 0x74414142a98196 0x4340bd818c8507)))) (q (q (q (w 0x8dc1f683368557 0x86c18780328563 0x8dc19b82b10692 0x9f2158c0cb03d6) (w 0xc5215ac17f03ea 0x554135405d80ba 0x45403342b784b2 0x2ee05d812880cf)) (q (w 0x39605c80c701c9 0x3940ef825d0565 0x77e00c8115016e 0x57e0b4815f05b1) (w 0x68a024c04906a9 0x1cc1594169809e 0x7e4035820880e7 0x96c039406b840a))) (q (q (w 0x3dc07a80dc80e7 0x7e600b808081eb 0x7e412ec08f06cd 0x28403e41f9860e) (w 0x12e023804a8567 0x4f215cc01106a5 0xd6a066c02d019a 0xda2024c04d0092)) (q (w 0x1360498379076a 0xd5c049807f06d1 0x56c02681f902d6 0x43a026c36703f2) (w 0x10c1af41f983d2 0x23c02640438096 0xa8c04f404d86f6 0x93c195833b0106))))) (q (q (q (q (w 0x1360268233044a 0x841ab4083802e 0x1360418187009a 0xda4026809b00f9) (w 0xac025404d86ce 0x26e05c82068107 0x103204fc1f304fd 0x24c0264187832a)) (q (w 0x6c0248030809b 0xa9c0af4049802e 0x4bc0948019003a 0x26c156818682bf) (w 0x23c02640b98172 0x61e0e382f2809b 0xcdc13e83830719 0xb4c00480de832b))) (q (q (w 0x3e4063834481bf 0x78c0e68198838f 0x7ce0268376839b 0x52103c0270135) (w 0x84040401582c6 0x30e06181988043 0x95c1b8816307c5 0x94c017805a857b)) (q (w 0xaf41bd81d10486 0x20400b815103a2 0x7da017c37903e6 0x5cc103405b854e) (w 0xa2c067806101ba 0x45412080cd0196 0xaac17583ee819f 0x4940e883c6840f)))) (q (q (q (w 0x162017c02f03e6 0xbc0eb80598026 0x30c0cd402f83e6 0xe6c14a83bc8187) (w 0xa060ed828083af 0x7a409d820500da 0x1941c68173066a 0xd040c980cf031a)) (q (w 0xf44169831d0602 0xb8417383c50262 0x1341c881150252 0x19608681630452) (w 0xe1c03280b50335 0xa4c129838f052a 0xe2c00a83950486 0x7441c4839302a2))) (q (q (w 0x196026802f0722 0x36c017804d07c1 0x5441c8406580ca 0x64a036c04d005e) (w 0xe3a098c0f9059e 0x7e419a419b839a 0xaac162816102ba 0xb4c18e82ff01ba)) (q (w 0x1341c882f107a2 0x4c61c48131021a 0xfe406284030589 0x7e61ca804d0722) (w 0xce1c682df0065 0xcd40cb81e90521 0x65410b80330523 0xc4418e834d016a)))))) (q (q (q (q (q (w 0x7e4178820d0262 0x9a4120839502f6 0xe440cd810d0402 0xa940a98389009a) (w 0x194026839103a2 0xbe017806d0716 0xba019c1d10185 0xf4c1e640658116)) (q (w 0xa9c08581f70326 0x58400c801d07fe 0xb4c1fd803080db 0x1841d282f1002e) (w 0x33a098c0cb022a 0xb8417383d105a6 0x2741f8827e819f 0x60c19c8067069a))) (q (q (w 0x854176820d030a 0x7ac03082b10196 0x18612b822b022a 0xf6c0d1808904fd) (w 0x26c09782e1061a 0x1840c28183004e 0x4540f582b10196 0xdc2033c2570456)) (q (w 0x2760f9808982a2 0x57c02480df05cd 0x9c016809b00ce 0x32c03081850306) (w 0x90411581150562 0xba024c0ab04ae 0x9b4145406780f6 0xb8c0af40ab821a)))) (q (q (q (w 0x5e40b981370136 0xda206fc22b022a 0x80c135413780ca 0xae20afc25701e2) (w 0x3420b9c03102a6 0xa84160812b03e2 0xd84043803d0052 0x58c08a815302e6)) (q (w 0x80c146402984ae 0x58c08a825701e2 0x1ee03d83c0807b 0xeba068c17b06f5) (w 0x54c19d834d02be 0x25c176820d021a 0x940b180d1079a 0xa7403d822b01e3))) (q (q (w 0x2740f98137052a 0xb406f412b805e 0x34614a80d081bf 0xe4086811102e5) (w 0x10140c78097002e 0x2ea01cc163022a 0xf5418081db078a 0x740b98087031a)) (q (w 0x54c0b1822b002e 0xc0401e818c810f 0x4b417083c507b6 0x21a01ec163022a) (w 0x6408a8047005a 0x21c0418028810f 0x5c00c801b003a 0xe412b8015007a))))) (q (q (q (q (w 0xc8c102401d8456 0xf1418e81e90252 0x75c1808303066a 0xebc08680ab031a) (w 0x454068801d02a6 0xa54032802f0456 0x58c0f98137053a 0xbc03d812b013a)) (q (w 0x4dc14e8295013a 0x54c1d6401d83e6 0xa2c10b80fe8053 0x5ec01cc2b10196) (w 0x97c02e403d83d6 0x9f402f806303c2 0x7a40b0813b040a 0xbfc1a683350556))) (q (q (w 0xbc41e8820d063a 0xf41dd810d02f6 0x34020405d822a 0xb4c18082f50322) (w 0xab409782e7078a 0x42c07282bb07fe 0x4540b2816102ba 0x36063810d0456)) (q (w 0xc041e280b90251 0xac063800d031a 0xf3409c80cd004e 0x454086803d00ba) (w 0xa4038817b0456 0x13400e8321077e 0xa7404e8065005e 0x7612081f3026e)))) (q (q (q (w 0xe8a014c15103e5 0xdfc1298243002a 0x1440268153072e 0x1941cc81f3003a) (w 0x1941d040298052 0x1bc02b40298052 0xa4028c1d30083 0x54c1d7405783e6)) (q (w 0x184012804880bb 0x8e40a883b30762 0x740f98057030e 0x90c17d4049805e) (w 0x53c02481d104a6 0x1260f9801d009a 0x37c098405f80ce 0x1004096804b0032))) (q (q (w 0x3c405580cf02fa 0x90c0ab83c1021a 0x4540e882530482 0xa400e802f0456) (w 0x1240b1805703e6 0x90c02e401980be 0x17c00c81d104a6 0x661bc81f3003a)) (q (w 0x1b4071800701b9 0xbc0458298803b 0xa600c81f304d2 0x9a4017817b0755) (w 0x12601481f30032 0x43415581270039 0xbc41698153072e 0xf4417f8297073a)))))))) (q (q (q (q (q (q (q (w 0x1241e6808b0052 0x6414d802f0482 0xa441cd401d83e6 0x54c1cb810d007a) (w 0xe7400e812f016a 0xbc41e2831d0116 0x8ac08a83cd05da 0x640f982970536)) (q (w 0xbc12080490052 0x12e0808334803b 0x81c00f81df05fd 0x240e3810b0556) (w 0x54c0888031072e 0x1141ac83510086 0x45400b801b07fe 0x1c412080290456))) (q (q (w 0xe740168025005e 0xac032835f052e 0x7cc00c829b003a 0xabc00682aa8013) (w 0xb841e283d10602 0x3e418d8204801b 0x65c04d81e903b2 0x4b405a815d066a)) (q (w 0xf41cd800d025e 0x9041158115021a 0x1941ce800907fa 0x74015802d004e) (w 0x7cc14b829b005e 0xeac02480290032 0x7cc00c8269005e 0x8e40f580388013)))) (q (q (q (w 0x660e68374801b 0x6e1208115007a 0x6c204824306f5 0x240c383730012) (w 0x6e0a9836a8013 0xd92004c0890012 0x26004801d811a 0xa7c130816d0245)) (q (w 0xa1410583c8803f 0xa7c0b780e902b2 0x7c130827501e6 0xa2200fc15104a6) (w 0x9e1308287020a 0xe341c5803d071d 0xe3c01e838c8053 0xe2c11c83270382))) (q (q (w 0x662016c0a1072a 0x5441c5803d07ba 0xe5411c80288063 0x45419381c100fa) (w 0x94c0a8802d04a6 0x1f41b34029822a 0xe341288030805b 0x91401680a1072a)) (q (w 0x45400d8029045a 0x7a014c00904d2 0xa9412181330382 0x2841b3401f824a) (w 0x24014801f0063 0xa6c1b4400986d2 0x6ac1fb40098012 0xe0200fc3690012))))) (q (q (q (q (w 0x9141b9402982a6 0x54c1e183a88073 0xf60d581af036a 0xa40d683c30709) (w 0x6b400c40298356 0xe401e80290036 0x662004c01f0012 0xdda00fc1e3037e)) (q (w 0xa602680098012 0xf0a01cc08f0011 0x1641b5403d8356 0xf601e80288087) (w 0x1f41c781b906f9 0xe40048029007a 0x6ac02180390062 0x7c1c240318052))) (q (q (w 0x6f40db8019010a 0x24014803101b6 0x6602183648013 0xb92004c00906d1) (w 0x244004401f83fa 0x7e013801e8053 0xc2a013c223058d 0x8dc10e40318446)) (q (w 0xf611f81688073 0x162022c2370569 0x8f415440498392 0x1760d682b080af) (w 0xd92006c1ad0019 0x6ac03240298052 0xa41b5800900b2 0x16406d803280b3)))) (q (q (q (w 0xa61bb81250052 0xce0e081fb05d1 0x2601480930011 0x3aa014c1c3017d) (w 0x4c0ea40598182 0x3ac08f82208027 0x17410c800c80bf 0x14c0d0806a801b)) (q (w 0x3bc00082090632 0xfd406e800f0016 0x5ec10d811b026a 0x4c1b5405382f2) (w 0x23c1f283668027 0x37400280bc80bb 0x24c1b4400581c2 0x1416481f680c3))) (q (q (w 0xb5401a80dd01da 0x16119824f0666 0x4ea031c2b306cd 0x241b640658376) (w 0xdba035c05d00cf 0x83c139406d80ce 0x5ec006407184e2 0x96c12c8280801b)) (q (w 0x6bc18b806480f7 0x93406a81a680cb 0x504036408386de 0xa4c1ba406d8292) (w 0x21e0458366810b 0x8a025c04b0805 0xdbc04080a50012 0xa3c00f408b828e)))))) (q (q (q (q (q (w 0x5c402b401f8486 0xc340d181e9043e 0x15e065823d07a2 0xda41bb808b010d) (w 0x98408e8220810f 0x17e132805e8117 0x7640ce80590182 0x134014836c811b)) (q (w 0x21a014c1c30106 0x92c045408380c2 0x660d98018810f 0x3aa045c1ab0362) (w 0x51c1bb40918242 0x25e1b7808f0127 0xdd204ec08f06ed 0x10c0208371001a))) (q (q (w 0xdda006c08302a2 0x1ea021c08f029a 0x194038826f03de 0xdd403483390132) (w 0xa4c05980570162 0x58c00a837b015a 0xde40418047047e 0x56065804f0012)) (q (w 0x341bd824306c5 0x25c00e81d10106 0x76045804c801b 0xdb400e800d06ed) (w 0xdb2006c0970086 0x6ac00c4043829a 0x15e14e82788033 0xb2038c14306e1)))) (q (q (q (w 0x1c40b1822f0132 0xdb400e836f0116 0x84203dc36707ca 0xb404bc12d0132) (w 0x2041958017078a 0x50c1b881630796 0xd9c1f2836d044a 0x5c04b40a186f2)) (q (w 0x8941b38081005a 0x93c19583c5012f 0x282052c22502c6 0x741b7808b0462) (w 0x341b383e506da 0x34031832f0117 0x39c13340ab8106 0x88406181cb03ce))) (q (q (w 0x2d40898247033a 0xf6407e812d06de 0x9ec151833f073e 0x5c1bc816b0452) (w 0xd72058c36d01b6 0xe941b2802b002a 0x51c0d5836f005e 0x2c41bd82950772)) (q (w 0xb2c0b5802d0452 0x5c1bc83e506da 0x18c04583770102 0xdc400683670106) (w 0x22c1bb801b0156 0x36041800d00c6 0x56031807b06f1 0xf941bc80a506d9))))) (q (q (q (q (w 0x20c11f836700c6 0x2b41ae40178032 0x660b8818104ee 0xdda00bc08f002d) (w 0x5e1b5801702a6 0xc141ae81810319 0xf403483130166 0x32408481ed00ca)) (q (w 0x5c0da823f001a 0x5341b68163009e 0xde200dc083052a 0xdd41b7801b0012) (w 0x5341b68293028e 0xac20483648057 0x2740418243052a 0x28400e836e8057))) (q (q (w 0x6c042402d847e 0x5c0da802d06ee 0xdb4041806306f2 0x6e015836707ca) (w 0x51c0d5802f06dd 0xb2017c0830772 0xd9401783770362 0x18c1f2836d0036)) (q (w 0x5c041802b06ce 0x5600a80828037 0xf6c0cf82170089 0x89c1278329061a) (w 0x5c06481b1002a 0x6c1bd81f5046e 0x76419e4015801a 0x744020819906ea)))) (q (q (q (w 0xf40cf8365042e 0x24021402b846e 0xdd2016c14706de 0x6d40d6836500a2) (w 0xc441a582f8805f 0xbc016802b06f2 0x7d40bf801506ee 0x32400d837b046e)) (q (w 0x3404180170212 0xdb200ac089001b 0x50c1b7801d00ba 0x541bb800d06e2) (w 0x560578082801b 0x5e0cc82d703cd 0x6a406b809104c5 0x100c01980d88037))) (q (q (w 0x341b9401d8096 0x804016c01d0057 0xdda017c13301b6 0xce099806b003a) (w 0x341b981330039 0x1fc12e401d81b6 0x6340b3803d86ae 0xddc0188333060a)) (q (w 0xdcc0198379005e 0x36c1008241001a 0xbe00a8369021a 0xbc1b7813f06d9) (w 0x3141f4819c8087 0x6c19681e5008b 0x7a41b9824d0037 0xdec12a804f83d6))))))) (q (q (q (q (q (q (w 0xde41ab80a3053e 0x6340ad816302ca 0xf6c16a8305063a 0xf2c19483330662) (w 0x541b4810d0086 0x8d40db802f06de 0xbe017836f0126 0x12021c13f06dd)) (q (w 0x31406c810307e6 0xd74099817101b6 0x1640ce400582fa 0x14610281fb03b2) (w 0x41c0f4808d0409 0x43400280370352 0x5f41ae812502e2 0x3a4073805e800b))) (q (q (w 0x1460f48050806f 0x2c08d805300b5 0x314070813d001e 0x9401b80510352) (w 0xdcc0e28365000a 0x6ac0868047001a 0xd740568201002e 0x541b4802f02fa)) (q (w 0xca418683d10446 0xcc418e833305aa 0xde402182410062 0x14124802a800b) (w 0xddc0e0802a800b 0x161008017000a 0x7fc0f380450351 0xccc07480e705aa)))) (q (q (q (w 0xddc110803104ce 0x474015804b049a 0xdec11d817b06de 0xde400b81ab000a) (w 0x16017810d0402 0xbc1bd817b0085 0xddc056801e801f 0x5f402e803306ba)) (q (w 0x14007808706de 0x541b480db0402 0x13c0874005805e 0xccc19882d5063a) (w 0x51c1bb81b70796 0xa7c1bd823b02fe 0xde4051800906de 0x5840b2816306ae))) (q (q (w 0xda4086815b02aa 0x141b6802f002a 0x7a400d802a8013 0xde41b7810d021e) (w 0x400680d2801f 0x3f400381190006 0x3c05b80dd0252 0x8940868009009a)) (q (w 0xccc16a832b078a 0x6dc1e58331063a 0x611a800506da 0xe0bf801906f5) (w 0x5dc1bd818b06b9 0xc000400782ea 0x1341b78379000e 0xbc002836d036e))))) (q (q (q (q (w 0xaa000c01506d2 0x1341b78001049a 0x6002836d036e 0x9c05380a90501) (w 0xdec01c817502fe 0xe126824b06e6 0x464005809b01b9 0x6a40398365018a)) (q (w 0x7a414081a5038a 0x9fc04f837305b6 0x76c16c83f10072 0x894013825703ba) (w 0xca41ed832b0676 0x6dc1e5833305aa 0xec01e400b846a 0xf3a007c235006a))) (q (q (w 0x62200cc0b703b6 0xcec00c804d0016 0x6dc1e5832b078a 0x812005c225046a) (w 0x43407d80f50612 0xc7419982d5005e 0xdb40db83cb0662 0x661bb8235000a)) (q (w 0x2c15b8309022d 0x4001800f0032 0xca41e2833b07b6 0x8941e5836f0656) (w 0xddc0db8235009a 0xbc00a8369021a 0x6004800506da 0x80400081470059)))) (q (q (q (w 0x6dc026400181b6 0xdb4100801d06ee 0xadc0c44003800a 0x58c00783eb004e) (w 0x894001801506d2 0x2dc05a832b0676 0xb5407080f701c6 0x141b683cb0666)) (q (w 0xddc0db8001046a 0xaa004c02f021a 0x1c08781e9065a 0x31407b800906f2) (w 0xc7407180e1016e 0xf2c199833105aa 0x4341bb81b7046a 0xdb4017801506d2))) (q (q (w 0xc1b78001000a 0x6001836f028e 0xa2001c06306d1 0xdcc02483650372) (w 0x2041b34005801a 0x4002836a800f 0x73c00b400586ee 0x14000836b0402)) (q (w 0xdbc0a580668013 0xdac0028009028a 0x1b41b840018002 0xa0c00b40058002) (w 0x8040008371000a 0x1dc00a80028003 0x160d580168007 0x8040028213012d)))))) (q (q (q (w 0x264000837700ee 0xde41ab836d02d6 0xdb2004c13f0006 0xc002804d07ca) (w 0xe100800106ee 0xc1b7800900f9 0x41bb825d0042 0x88c0b380748003)) (q (w 0x41ba4003807e 0x2002c0130003 0x4040d340098082 0x15c20381a5052a) (w 0x2e04182450382 0xd9a006c02306cd 0x1041b2400f8042 0x4e00081ab037a))) (q (q (w 0x1200ac07106dd 0x1bc02a400581b6 0x4c001401780f2 0x3c1ab836b069e) (w 0x4400a8005046a 0x18c1bc8079002e 0xdbc0a383770002 0xe005802a8003)) (q (w 0x6ac04a800906c9 0x3400081f306ee 0xdda000c003000e 0x403040038006) (w 0x3011e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1876763 : (runProg 5 (evenMask 217) (s1876763,get4 s1876763 0) p1876763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h64 h76 h81 h91 h108 h114 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u12 := (R u76 Z565 76)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1876763 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2859,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R Z3234 u64 64),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u101 Z1996 101),Z3759,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2391,Z4022,Z2391,Z2391⟩⟩,⟨⟨(R u76 Z497 76),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1539,Z3317,Z1539,Z1539⟩,⟨(R u121 Z2102 121),Z3833,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2618,Z4077,Z2618,Z2618⟩⟩,⟨⟨(R Z798 u12 12),(R u57 (R u27 Z3015 27) 57),(R Z798 u12 12),(R Z798 u12 12)⟩,⟨(R u114 Z1755 114),Z3524,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u108 Z2255 108),Z3878,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u114 Z2675 114),Z4164,(R u114 Z2675 114),(R u114 Z2675 114)⟩⟩,⟨⟨(R u21 Z1085 21),(R u121 Z3132 121),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R Z1843 u44 44),Z3707,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2340,Z3969,Z2340,Z2340⟩,(R (R Z2778 u50 50) u53 53)⟩⟩,⟨⟨⟨Z141,(R Z2885 u64 64),Z141,Z141⟩,⟨(R u27 Z1358 27),Z3260,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2016,Z3769,Z2016,Z2016⟩,⟨Z2408,Z4038,Z2408,Z2408⟩⟩,⟨⟨Z530,(R u57 Z2952 57),Z530,Z530⟩,⟨(R u27 Z1571 27),Z3322,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2138 u44 44),Z3858,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R (R Z2646 u83 83) u113 113),Z4110,(R (R Z2646 u83 83) u113 113),(R (R Z2646 u83 83) u113 113)⟩⟩,⟨⟨(R u76 Z810 76),(R u121 Z3036 121),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1771,Z3635,Z1771,Z1771⟩,⟨(R u108 Z2261 108),Z3883,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z2683⟩,⟨⟨Z1182,Z3158,Z1182,Z1182⟩,⟨(R u101 Z1895 101),Z3713,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2346,(R u81 Z3988 81),Z2346,Z2346⟩,Z2806⟩⟩,⟨⟨⟨(R u76 Z184 76),(R u57 Z2917 57),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 (R u27 Z1399 27) 28),Z3294,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2031,Z3789,Z2031,Z2031⟩,⟨(R (R Z2460 u44 44) u64 64),Z4047,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R u57 Z3001 57),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R Z1655 u92 92),Z3333,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2143 u44 44),Z3862,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2655,Z4134,Z2655,Z2655⟩⟩,⟨⟨Z989,(R u108 Z3086 108),Z989,Z989⟩,⟨(R Z1788 u33 33),Z3653,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u108 (R u76 Z2268 76) 108),Z3903,(R u108 (R u76 Z2268 76) 108),(R u108 (R u76 Z2268 76) 108)⟩,(R u114 Z2688 114)⟩,⟨⟨(R u57 (R u27 Z1239 27) 57),(R Z3182 u64 64),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u101 Z1937 101),Z3721,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2382,(R u81 Z4000 81),Z2382,Z2382⟩,Z2814⟩⟩,⟨⟨⟨Z469,(R u57 Z2924 57),Z469,Z469⟩,⟨Z1500,Z3302,Z1500,Z1500⟩,⟨(R u57 Z2074 57),Z3820,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R (R u114 (R (R Z2589 u82 82) u113 113) 114) u122 122),Z4070,(R (R u114 (R (R Z2589 u82 82) u113 113) 114) u122 122),(R (R u114 (R (R Z2589 u82 82) u113 113) 114) u122 122)⟩⟩,⟨⟨Z777,(R u57 Z3011 57),Z777,Z777⟩,⟨Z1727,Z3447,Z1727,Z1727⟩,⟨(R Z2191 u44 44),Z3873,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z2665,Z4140,Z2665,Z2665⟩⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u92 92),(R u57 Z3111 57),(R (R (R Z1039 u82 82) u83 83) u92 92),(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3665,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u101 Z2304 101),Z3946,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z2753⟩,⟨⟨Z1294,(R Z3209 u122 122),Z1294,Z1294⟩,⟨(R u37 Z1971 37),Z3739,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2387,(R u81 Z4014 81),Z2387,Z2387⟩,(R Z2832 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),(R Z3236 u64 64),(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨(R u101 Z1997 101),Z3761,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2394,Z4027,Z2394,Z2394⟩⟩,⟨⟨(R u76 Z501 76),(R u57 Z2947 57),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1542,Z3318,Z1542,Z1542⟩,⟨(R (R Z2112 u73 73) u97 97),Z3835,(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩,⟨Z2619,Z4078,Z2619,Z2619⟩⟩,⟨⟨(R u76 Z804 76),(R u121 Z3026 121),(R u76 Z804 76),(R u76 Z804 76)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3525,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u108 (R u76 Z2256 76) 108),Z3880,(R u108 (R u76 Z2256 76) 108),(R u108 (R u76 Z2256 76) 108)⟩,⟨(R u114 Z2676 114),Z4165,(R u114 Z2676 114),(R u114 Z2676 114)⟩⟩,⟨⟨(R u21 Z1131 21),(R u121 Z3137 121),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R Z1844 u44 44),Z3708,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2341,Z3972,Z2341,Z2341⟩,(R u114 Z2790 114)⟩⟩,⟨⟨⟨Z151,Z2886,Z151,Z151⟩,⟨(R u28 (R u27 Z1395 27) 28),Z3261,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2017,Z3774,Z2017,Z2017⟩,⟨Z2427,Z4041,Z2427,Z2427⟩⟩,⟨⟨(R u27 Z531 27),(R u57 Z2956 57),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1572 27),Z3325,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2139 u44 44),Z3859,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2647,Z4111,Z2647,Z2647⟩⟩,⟨⟨(R u76 Z815 76),(R u121 Z3037 121),(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1773,Z3644,Z1773,Z1773⟩,⟨(R u108 Z2263 108),Z3884,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u114 Z2684 114)⟩,⟨⟨Z1189,(R Z3179 u64 64),Z1189,Z1189⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3716,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨Z2348,(R u81 Z3994 81),Z2348,Z2348⟩,Z2811⟩⟩,⟨⟨⟨(R u76 Z187 76),(R u57 Z2919 57),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u28 (R u27 Z1401 27) 28),Z3295,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨Z2064,Z3791,Z2064,Z2064⟩,⟨(R (R Z2461 u44 44) u64 64),Z4048,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨(R Z639 u5 5),(R u57 Z3002 57),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1657 u92 92),Z3341,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2170,Z3863,Z2170,Z2170⟩,⟨Z2656,Z4137,Z2656,Z2656⟩⟩,⟨⟨Z995,(R (R Z3100 u92 92) u122 122),Z995,Z995⟩,⟨(R Z1791 u33 33),Z3656,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u108 (R u76 Z2269 76) 108),Z3906,(R u108 (R u76 Z2269 76) 108),(R u108 (R u76 Z2269 76) 108)⟩,Z2691⟩,⟨⟨(R u57 (R u27 Z1248 27) 57),(R Z3184 u64 64),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u101 Z1939 101),Z3722,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2383,(R u81 Z4004 81),Z2383,Z2383⟩,Z2815⟩⟩,⟨⟨⟨Z478,(R u57 Z2926 57),Z478,Z478⟩,⟨Z1504,Z3303,Z1504,Z1504⟩,⟨(R u57 Z2080 57),Z3826,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R (R u114 (R (R Z2591 u82 82) u113 113) 114) u122 122),Z4072,(R (R u114 (R (R Z2591 u82 82) u113 113) 114) u122 122),(R (R u114 (R (R Z2591 u82 82) u113 113) 114) u122 122)⟩⟩,⟨⟨Z781,(R u57 (R u27 Z3012 27) 57),Z781,Z781⟩,⟨(R (R Z1735 u33 33) u50 50),Z3475,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R Z2193 u44 44),Z3874,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2666,Z4152,Z2666,Z2666⟩⟩,⟨⟨(R (R Z1041 u82 82) u92 92),(R u57 Z3112 57),(R (R Z1041 u82 82) u92 92),(R (R Z1041 u82 82) u92 92)⟩,⟨Z1818,Z3668,Z1818,Z1818⟩,⟨Z2329,Z3952,Z2329,Z2329⟩,Z2767⟩,⟨⟨(R u28 Z1300 28),Z3211,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u37 Z1972 37),Z3752,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2388,(R u81 Z4016 81),Z2388,Z2388⟩,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z2880 u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z3258,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u101 Z1998 101),Z3762,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2399,Z4030,Z2399,Z2399⟩⟩,⟨⟨Z512,(R u57 Z2949 57),Z512,Z512⟩,⟨(R (R Z1550 u86 86) u93 93),Z3319,(R (R Z1550 u86 86) u93 93),(R (R Z1550 u86 86) u93 93)⟩,⟨Z2117,Z3840,Z2117,Z2117⟩,⟨(R (R Z2642 u83 83) u113 113),Z4105,(R (R Z2642 u83 83) u113 113),(R (R Z2642 u83 83) u113 113)⟩⟩,⟨⟨(R u76 Z808 76),(R u121 Z3027 121),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1765,Z3613,Z1765,Z1765⟩,⟨(R u108 Z2257 108),Z3881,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u114 Z2677 114),Z4166,(R u114 Z2677 114),(R u114 Z2677 114)⟩⟩,⟨⟨(R u21 Z1133 21),(R u121 Z3143 121),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3710,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨Z2342,(R u81 Z3982 81),Z2342,Z2342⟩,(R u114 Z2796 114)⟩⟩,⟨⟨⟨Z154,Z2900,Z154,Z154⟩,⟨(R u28 (R u27 Z1396 27) 28),Z3262,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2028,Z3784,Z2028,Z2028⟩,⟨(R (R Z2456 u44 44) u64 64),Z4043,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u27 Z532 27),Z2999,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨Z1589,Z3327,Z1589,Z1589⟩,⟨(R Z2140 u44 44),Z3860,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2653,Z4112,Z2653,Z2653⟩⟩,⟨⟨(R u76 Z816 76),(R u121 Z3039 121),(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1774,Z3651,Z1774,Z1774⟩,⟨(R u108 (R u76 Z2265 76) 108),Z3885,(R u108 (R u76 Z2265 76) 108),(R u108 (R u76 Z2265 76) 108)⟩,(R u114 Z2686 114)⟩,⟨⟨Z1191,(R Z3180 u64 64),Z1191,Z1191⟩,⟨(R u37 Z1910 37),Z3718,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2365,(R u81 Z3996 81),Z2365,Z2365⟩,Z2812⟩⟩,⟨⟨⟨(R u1 Z411 1),(R u57 Z2921 57),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u28 (R u27 Z1403 27) 28),Z3297,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R u57 Z2067 57),Z3810,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4049,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53)⟩⟩,⟨⟨Z677,(R u57 (R u27 Z3003 27) 57),Z677,Z677⟩,⟨Z1712,Z3412,Z1712,Z1712⟩,⟨Z2181,Z3866,Z2181,Z2181⟩,⟨Z2657,Z4138,Z2657,Z2657⟩⟩,⟨⟨(R (R (R Z1036 u82 82) u83 83) u92 92),Z3105,(R (R (R Z1036 u82 82) u83 83) u92 92),(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨Z1799,Z3658,Z1799,Z1799⟩,⟨(R u37 Z2278 37),Z3940,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z2692⟩,⟨⟨(R u57 (R u27 Z1251 27) 57),(R Z3206 u122 122),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u37 Z1960 37),Z3735,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2385,(R u81 Z4010 81),Z2385,Z2385⟩,Z2823⟩⟩,⟨⟨⟨Z479,(R u57 Z2929 57),Z479,Z479⟩,⟨Z1518,Z3308,Z1518,Z1518⟩,⟨(R u121 Z2093 121),Z3829,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R u114 (R (R Z2592 u82 82) u113 113) 114) u122 122),Z4075,(R (R u114 (R (R Z2592 u82 82) u113 113) 114) u122 122),(R (R u114 (R (R Z2592 u82 82) u113 113) 114) u122 122)⟩⟩,⟨⟨Z786,(R u57 Z3013 57),Z786,Z786⟩,⟨(R (R Z1737 u33 33) u50 50),Z3517,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R Z2194 u44 44),Z3875,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2667,Z4153,Z2667,Z2667⟩⟩,⟨⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z3117 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1839 u44 44),Z3670,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2330,(R u81 Z3962 81),Z2330,Z2330⟩,Z2768⟩,⟨⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R Z3232 u64 64),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u37 Z1974 37),Z3756,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2389,Z4017,Z2389,Z2389⟩,(R (R Z2855 u87 87) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z2884 u64 64),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1353 27),Z3259,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u101 Z2000 101),Z3763,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2401,Z4035,Z2401,Z2401⟩⟩,⟨⟨(R u27 Z528 27),(R u57 Z2950 57),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1566 27),Z3321,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2135,Z3854,Z2135,Z2135⟩,⟨(R (R Z2644 u83 83) u113 113),Z4107,(R (R Z2644 u83 83) u113 113),(R (R Z2644 u83 83) u113 113)⟩⟩,⟨⟨(R u76 Z809 76),(R u121 Z3028 121),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1770,Z3632,Z1770,Z1770⟩,⟨(R u108 (R u76 Z2259 76) 108),Z3882,(R u108 (R u76 Z2259 76) 108),(R u108 (R u76 Z2259 76) 108)⟩,⟨Z2682,Z4167,Z2682,Z2682⟩⟩,⟨⟨(R u21 Z1144 21),(R (R Z3155 u93 93) u117 117),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u101 Z1891 101),Z3712,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2345,(R u81 Z3984 81),Z2345,Z2345⟩,(R (R Z2803 u86 86) u117 117)⟩⟩,⟨⟨⟨Z157,(R u57 Z2915 57),Z157,Z157⟩,⟨(R u28 (R u27 Z1398 27) 28),Z3291,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨Z2029,Z3787,Z2029,Z2029⟩,⟨(R (R Z2458 u44 44) u64 64),Z4046,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R u57 Z3000 57),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1606,Z3328,Z1606,Z1606⟩,⟨(R Z2141 u44 44),Z3861,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2654,Z4113,Z2654,Z2654⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z3073 u44 44) u64 64),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1782,Z3652,Z1782,Z1782⟩,⟨(R u108 (R u76 Z2267 76) 108),(R u81 Z3899 81),(R u108 (R u76 Z2267 76) 108),(R u108 (R u76 Z2267 76) 108)⟩,(R u114 Z2687 114)⟩,⟨⟨Z1226,(R Z3181 u64 64),Z1226,Z1226⟩,⟨(R u37 Z1911 37),Z3719,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2377,(R u81 Z3998 81),Z2377,Z2377⟩,Z2813⟩⟩,⟨⟨⟨Z459,(R u57 Z2923 57),Z459,Z459⟩,⟨(R u21 Z1449 21),Z3301,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u57 Z2070 57),Z3816,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R u114 (R Z2588 u113 113) 114) u122 122),Z4067,(R (R u114 (R Z2588 u113 113) 114) u122 122),(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩⟩,⟨⟨Z775,(R u57 Z3010 57),Z775,Z775⟩,⟨Z1723,Z3415,Z1723,Z1723⟩,⟨Z2188,Z3868,Z2188,Z2188⟩,⟨Z2664,Z4139,Z2664,Z2664⟩⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u92 92),(R u57 Z3106 57),(R (R (R Z1037 u82 82) u83 83) u92 92),(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨Z1808,Z3663,Z1808,Z1808⟩,⟨Z2299,(R u81 Z3942 81),Z2299,Z2299⟩,Z2693⟩,⟨⟨Z1288,(R Z3207 u122 122),Z1288,Z1288⟩,⟨(R u37 Z1969 37),Z3737,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2386,(R u81 Z4012 81),Z2386,Z2386⟩,Z2824⟩⟩,⟨⟨⟨(R Z480 u12 12),(R u121 Z2935 121),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1538,Z3309,Z1538,Z1538⟩,⟨(R u121 Z2096 121),Z3830,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2615,Z4076,Z2615,Z2615⟩⟩,⟨⟨Z792,(R u57 (R u27 Z3014 27) 57),Z792,Z792⟩,⟨(R u114 Z1752 114),Z3521,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u108 (R u76 Z2253 76) 108),Z3876,(R u108 (R u76 Z2253 76) 108),(R u108 (R u76 Z2253 76) 108)⟩,⟨(R u114 Z2674 114),Z4163,(R u114 Z2674 114),(R u114 Z2674 114)⟩⟩,⟨⟨(R u21 Z1080 21),(R u57 Z3118 57),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R Z1842 u44 44),Z3680,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2335,Z3966,Z2335,Z2335⟩,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z3233 u64 64),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨Z1983,Z3758,Z1983,Z1983⟩,⟨Z2390,Z4019,Z2390,Z2390⟩,(R (R Z2856 u87 87) u117 117)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1876763 ok1876763)
