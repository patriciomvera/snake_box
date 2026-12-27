import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2720434 : Store4 := (node (node (node (node (node (lf 155653) (lf 7449485359) (lf 104576584825608357357961242) (lf 3424613)) (node (lf 927837191354310790) (lf 104465886920854) (lf 1062977070777794724) (lf 1245219)) (node (lf 120409073901723) (lf 105015642808479) (lf 1974385) (lf 1835043)) (node (lf 1368227) (lf 1794243) (lf 3162371) (lf 139650862661696))) (node (node (lf 4630814725) (lf 1450033) (lf 123709890863261) (lf 3441009)) (node (lf 3556941843) (lf 35738221977645) (lf 128108608659625) (lf 17046896766)) (node (lf 121508719763613) (lf 141300197630113) (lf 1007667) (lf 12215189558)) (node (lf 1368103) (lf 14832738445) (lf 3522847) (lf 17046683715))) (node (node (lf 13355786375) (lf 132504104607913) (lf 140202833862863) (lf 3391869)) (node (lf 30238650327047) (lf 106115557138589) (lf 68727060930661) (lf 138548935098396)) (node (lf 8191075032088930599054) (lf 15369609413) (lf 8523833435) (lf 13087703092)) (node (lf 8560081976655523119240) (lf 62127843418129) (lf 3506485) (lf 17047486590))) (node (node (lf 11342520453) (lf 11363464594523139899412) (lf 1013431976714698912) (lf 10939924496)) (node (lf 84122774184073) (lf 69823350956087) (lf 8855504637150434525356) (lf 138549069316126)) (node (lf 88521223381137) (lf 127557309087940) (lf 2089087) (lf 126456051843126)) (node (lf 4094042157) (lf 745555) (lf 3211591) (lf 138554572243056)))) (node (node (node (lf 1106053) (lf 4228243471) (lf 122060556427418) (lf 3359079)) (node (lf 7674638247921714299016) (lf 4362543157) (lf 61029942616103) (lf 12215058486)) (node (lf 981886983952629915) (lf 9371806279240076607646) (lf 13577312605488510992432) (lf 15435874339)) (node (lf 10773132750418740527108) (lf 6241787981) (lf 3260675) (lf 1835203))) (node (node (lf 13221568645) (lf 62125695672337) (lf 1135028616763637916) (lf 3391859)) (node (lf 10182836931262867980292) (lf 68723839311917) (lf 16175145189) (lf 11275567132)) (node (lf 8117414157133615939724) (lf 1153027620231053472) (lf 1666398938913718322) (lf 1753256)) (node (lf 10847144907794593103878) (lf 5436465223) (lf 3227943) (lf 15436791910))) (node (node (lf 11208417415) (lf 8855234388183685070992) (lf 122609976598687) (lf 3506557)) (node (lf 118207768879251) (lf 139101174472861) (lf 68727060930605) (lf 11275583518)) (node (lf 1318945) (lf 1630279) (lf 1711436586065690684) (lf 126455917625396)) (node (lf 10994736881380318609442) (lf 132506252353743) (lf 3424567) (lf 138553766936676))) (node (node (lf 11342651529) (lf 12617949348) (lf 6913040483) (lf 105562780467216)) (node (lf 87971199107220) (lf 69823216705591) (lf 69826572574823) (lf 12080021539)) (node (lf 123708011454621) (lf 127557309087880) (lf 1720444884026638398) (lf 138550679928886)) (node (lf 11879686309) (lf 679957) (lf 3293515) (lf 11879686309)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 68725718605853) (lf 3178861)) (node (lf 1204243) (lf 12685107355) (lf 13208337187768711561254) (lf 1753240)) (node (lf 85837127663781805736280084) (lf 11806208975238779568160) (lf 9445818464107210014928) (lf 1925283)) (node (lf 125905692598437) (lf 7315628109) (lf 3350935) (lf 15436636262))) (node (node (lf 13221666949) (lf 97318524493969) (lf 69825364353055) (lf 3408249)) (node (lf 86321931657349) (lf 68723570745373) (lf 1080992019110461608) (lf 10469531676)) (node (lf 52229017165851) (lf 581699) (lf 1892567) (lf 1376363)) (node (lf 127004935774343) (lf 7449862223) (lf 3309867) (lf 16913186940))) (node (node (lf 84122371432583) (lf 3959873587) (lf 123710025212065) (lf 3408255)) (node (lf 100615582834823) (lf 7084401006900703232156) (lf 110016824868412175078228012) (lf 10603749406)) (node (lf 35736342732817) (lf 15503909063) (lf 141304224653501) (lf 138550545711156)) (node (lf 1925293) (lf 14027432081) (lf 3391803) (lf 131956831289446))) (node (node (lf 112710479093893) (lf 1499191) (lf 59930430971941) (lf 15033565200)) (node (lf 1269787) (lf 69823216607263) (lf 69826438291535) (lf 12885426211)) (node (lf 7084274890716363292816) (lf 12175328519692063703106) (lf 141304358904001) (lf 14362869824)) (node (lf 12684992677) (lf 1531274456344330260) (lf 3424597) (lf 12684992677)))) (node (node (node (lf 1597587) (lf 11745419407) (lf 139103322218715) (lf 3285391)) (node (lf 10403111059) (lf 35738222026781) (lf 7047274597) (lf 1245291)) (node (lf 103914654638235) (lf 106115691421873) (lf 9445818464106941382832) (lf 16912769148)) (node (lf 125906229502117) (lf 14832738501) (lf 3178773) (lf 16107044931))) (node (node (lf 4764917767) (lf 106114751766697) (lf 123710025195679) (lf 3539321)) (node (lf 702645114753925252) (lf 103916399665309) (lf 1007723) (lf 125354795368476)) (node (lf 86441664369572614550798350) (lf 1630403) (lf 25233784888) (lf 17047027838)) (node (lf 97318121824393) (lf 16040714439) (lf 3244337) (lf 1835115))) (node (node (lf 11342520455) (lf 31339638579237) (lf 141302345474257) (lf 10201726992)) (node (lf 118208171532423) (lf 35738356244535) (lf 139104396091597) (lf 125354929586206)) (node (lf 106113677910169) (lf 8486466157489704943750) (lf 140754468831420) (lf 13087719478)) (node (lf 1532067) (lf 15101206673) (lf 3440961) (lf 16912449643))) (node (node (lf 43432789811215) (lf 11437260579666835947558) (lf 130307766132933) (lf 138548129792016)) (node (lf 120407194837147) (lf 106115691372719) (lf 140203907735759) (lf 1335363)) (node (lf 319523) (lf 1925325) (lf 141304224555201) (lf 12885778496)) (node (lf 15906218125) (lf 122060220711062) (lf 3211615) (lf 15906218125))))) (node (node (node (node (lf 548869) (lf 4228243495) (lf 14967087323) (lf 3457381)) (node (lf 1187857) (lf 35737953558581) (lf 127558718357668) (lf 1335448)) (node (lf 120409073868947) (lf 7084410014100092207262) (lf 62129856946225) (lf 1835171)) (node (lf 1351717) (lf 1925339) (lf 3187075) (lf 1753155))) (node (node (lf 9463472261) (lf 35737416622097) (lf 139103322218653) (lf 3457393)) (node (lf 29139004465157) (lf 35738221977629) (lf 16175145191) (lf 86871887822876)) (node (lf 121506572181645) (lf 869299194305052832) (lf 811091) (lf 12886278208)) (node (lf 56628540203047) (lf 15906480269) (lf 3178789) (lf 17047249022))) (node (node (lf 10134610055) (lf 132503030800529) (lf 123710025097375) (lf 3416479)) (node (lf 1252017190627065862) (lf 139101174472885) (lf 62129722662989) (lf 139648446742556)) (node (lf 8191210140627843104918) (lf 13758931077) (lf 8523833403) (lf 14362771508)) (node (lf 1044928033423917192) (lf 1513254010252525584) (lf 3522869) (lf 126459138850916))) (node (node (lf 92919001391241) (lf 11363464596172608667668) (lf 1153045214564941984) (lf 11275468816)) (node (lf 88520954929289) (lf 35738356146207) (lf 9298240007368015970476) (lf 139648580960286)) (node (lf 106113677893785) (lf 114362498449544) (lf 1720444884832075870) (lf 12214689846)) (node (lf 7315267629) (lf 679955) (lf 3227975) (lf 139654083887216)))) (node (node (node (lf 1204357) (lf 7449600047) (lf 1810525) (lf 3424615)) (node (lf 7674638256168252850316) (lf 4228358203) (lf 61029808365607) (lf 12886147136)) (node (lf 981886983818403986) (lf 1581121) (lf 13577312605488242360368) (lf 15436374118)) (node (lf 10773348923200854310916) (lf 7315529805) (lf 3293443) (lf 15301640259))) (node (node (lf 10000375941) (lf 62126769446929) (lf 1135030266232406172) (lf 3424627)) (node (lf 86321931657363) (lf 68723839311901) (lf 132506789388457) (lf 98966515908636)) (node (lf 8117414157133615890572) (lf 1153027620096835744) (lf 2089191) (lf 1835176)) (node (lf 100617059377319) (lf 6376005711) (lf 3162411) (lf 1753195))) (node (node (lf 13355901063) (lf 8855301943827497320592) (lf 140202699579551) (lf 3539325)) (node (lf 87421443301511) (lf 139100905971885) (lf 68726792429645) (lf 98966650126366)) (node (lf 18144022470673) (lf 1468216364241534982) (lf 1711436586065559612) (lf 12080472116)) (node (lf 1433773) (lf 123709085573265) (lf 3473719) (lf 139653278580836))) (node (node (lf 24740957921293) (lf 12617949332) (lf 1876069) (lf 9664225296)) (node (lf 84122707067016) (lf 69823216705567) (lf 62129856897071) (lf 12080930868)) (node (lf 106113677861009) (lf 127557309071496) (lf 1153061708313116862) (lf 139650191573046)) (node (lf 12685025453) (lf 761925) (lf 3342667) (lf 12685025453)))) (node (node (node (lf 1335431) (lf 11879702671) (lf 8389369933) (lf 3309933)) (node (lf 1543675923) (lf 12819325083) (lf 1071984270166769830) (lf 1835160)) (node (lf 85837127663781805736280076) (lf 11806208975238779502624) (lf 9445818464107210014896) (lf 16107044899)) (node (lf 99517145063557) (lf 14027432133) (lf 3416479) (lf 876611))) (node (node (lf 13221798021) (lf 132503030849705) (lf 1576312102422429726) (lf 3424633)) (node (lf 99516339658901) (lf 106115557187765) (lf 1925227) (lf 13087506460)) (node (lf 34636831121431) (lf 680003) (lf 1892535) (lf 1925288)) (node (lf 8486285992611741450374) (lf 14966989007) (lf 3326251) (lf 17047404670))) (node (node (lf 9731907719) (lf 3691405331) (lf 141302345490641) (lf 3441023)) (node (lf 118207768879239) (lf 9298023808194401632412) (lf 139104396091621) (lf 13087522846)) (node (lf 88521357631641) (lf 14430036103) (lf 141304224522429) (lf 139650057355316)) (node (lf 1433763) (lf 132506252353741) (lf 3522875) (lf 138553901154406))) (node (node (lf 918828891648401540) (lf 34638441930791) (lf 13134568226422340206660) (lf 126453501706256)) (node (lf 32437673631771) (lf 106115691405495) (lf 69826438291503) (lf 12886237248)) (node (lf 8265006124671624773776) (lf 1695949) (lf 141304358772929) (lf 15033958464)) (node (lf 11611185293) (lf 14967038151) (lf 3490133) (lf 11611185293)))) (node (node (node (lf 873787397950718084) (lf 16040452263) (lf 123709890977949) (lf 3342703)) (node (lf 84672462880915) (lf 68723839311931) (lf 7584161895) (lf 1925272)) (node (lf 121506572230805) (lf 106115691323553) (lf 9445818463007429755056) (lf 17046683683)) (node (lf 125906229436549) (lf 15906480325) (lf 3277079) (lf 16107724912))) (node (node (lf 4765048839) (lf 132503030833321) (lf 123710025162959) (lf 3187075)) (node (lf 810733704834072708) (lf 139100906021045) (lf 1941739) (lf 126454307012636)) (node (lf 86441664369572614550765582) (lf 1613893) (lf 8523849851) (lf 100067638165556)) (node (lf 128104984289417) (lf 13893165199) (lf 3375413) (lf 1925344))) (node (node (lf 84122371432581) (lf 11363464596172608782372) (lf 123709890896033) (lf 85771570872336)) (node (lf 6715326495144419672198) (lf 69823350956091) (lf 139104396091565) (lf 126454441230366)) (node (lf 123705863954585) (lf 14027382981) (lf 140754468700348) (lf 14362787894)) (node (lf 1925307) (lf 16174948497) (lf 3473729) (lf 16913358972))) (node (node (lf 113809185431687) (lf 11437260579666835947542) (lf 130307497435301) (lf 139647641436176)) (node (lf 120407060603027) (lf 106115691307167) (lf 132507191861423) (lf 1597603)) (node (lf 417827) (lf 1695939) (lf 141303419248833) (lf 15772155968)) (node (lf 1433647) (lf 1794139) (lf 3318163) (lf 1433647))))) (node (node (node (node (lf 548883) (lf 3154436111) (lf 14832853147) (lf 3506533)) (node (lf 6493974569610265067656) (lf 3825655861) (lf 1892455) (lf 1376408)) (node (lf 837756402579759250) (lf 9371810785588751548590) (lf 62129856913457) (lf 15301640227)) (node (lf 55528894341157) (lf 1053962173398220994) (lf 3227907) (lf 1753283))) (node (node (lf 10000343173) (lf 62126769446959) (lf 139103053652125) (lf 3482023)) (node (lf 3557007381) (lf 68723839311925) (lf 132506789404841) (lf 10469269532)) (node (lf 8117288054694580748428) (lf 1153027620231151792) (lf 811059) (lf 1376323)) (node (lf 56628540137479) (lf 8707854109071898083468) (lf 3227941) (lf 1835222))) (node (node (lf 11208351879) (lf 7084346957107568115856) (lf 140202833862815) (lf 3441021)) (node (lf 87421443301523) (lf 106115557073053) (lf 62129722662957) (lf 10603487262)) (node (lf 8191210140627843072142) (lf 15369543813) (lf 2072701) (lf 15033860148)) (node (lf 1044931881915957384) (lf 15101206735) (lf 3359031) (lf 15772450916))) (node (node (lf 10268844169) (lf 103915996881045) (lf 1153045214564843680) (lf 98965710602256)) (node (lf 720660063086346376) (lf 69823350956079) (lf 9298226494919463764140) (lf 1376291)) (node (lf 123705863938201) (lf 1044949476048404616) (lf 1720444884832075838) (lf 15772074038)) (node (lf 7315234853) (lf 761939) (lf 3195211) (lf 139654889193596)))) (node (node (node (lf 1335429) (lf 91277957943850287122137102) (lf 8389369947) (lf 3457383)) (node (lf 7674638256168252850312) (lf 94905178124558541550665754) (lf 13208364209916567371846) (lf 1245251)) (node (lf 981886983952621714) (lf 35738356260913) (lf 13577312604388730732592) (lf 1925155)) (node (lf 99517413531813) (lf 6241755205) (lf 3318163) (lf 15302418532))) (node (node (lf 13221601413) (lf 11216124826914795126800) (lf 1826911) (lf 3252619)) (node (lf 99516071190675) (lf 68723570810925) (lf 15638241449) (lf 100066027552796)) (node (lf 1302559) (lf 1597507) (lf 2089175) (lf 15302197348)) (node (lf 127005338443943) (lf 7449747535) (lf 3195179) (lf 1925334))) (node (node (lf 13356032135) (lf 3691421747) (lf 9371954918371161129118) (lf 3359103)) (node (lf 100615985504407) (lf 139100905971869) (lf 68726792429613) (lf 100066161770526)) (node (lf 35736342749213) (lf 14430101703) (lf 14020088513050138345532) (lf 15772057652)) (node (lf 1417379) (lf 15101206733) (lf 3522871) (lf 15435915366))) (node (node (lf 42333143965709) (lf 12148048020) (lf 57731139264549) (lf 13087408144)) (node (lf 87971199107208) (lf 69823216672815) (lf 69826572574799) (lf 12214255651)) (node (lf 123705863905425) (lf 647245) (lf 141304359002337) (lf 12885450816)) (node (lf 11879686285) (lf 761877) (lf 3211601) (lf 11879686285)))) (node (node (node (lf 1597575) (lf 16040468655) (lf 8389369885) (lf 3342701)) (node (lf 10134659219) (lf 1548349) (lf 1908841) (lf 15302066276)) (node (lf 85837127663781805736230924) (lf 11806208975238511067168) (lf 8892402629997261095088) (lf 16107462768)) (node (lf 125906229469349) (lf 14832771277) (lf 3547567) (lf 1925187))) (node (node (lf 7231862348606289805445) (lf 132504104607919) (lf 123710025195735) (lf 3449251)) (node (lf 99516071190661) (lf 106115557187741) (lf 893035) (lf 14362574876)) (node (lf 52229017165847) (lf 811075) (lf 1761463) (lf 16107503728)) (node (lf 8486322024707295297670) (lf 16040730831) (lf 3457327) (lf 15302656100))) (node (node (lf 92919001325703) (lf 1482805) (lf 123710025113761) (lf 3473791)) (node (lf 118209782161559) (lf 9298010295745849426076) (lf 132507057823949) (lf 14362591262)) (node (lf 123705863954589) (lf 15503777927) (lf 139104127525053) (lf 105565330604086)) (node (lf 1532079) (lf 123709085556881) (lf 3375425) (lf 139653412798566))) (node (node (lf 918828892453707908) (lf 31339772698647) (lf 13134568226422340206628) (lf 15771762704)) (node (lf 50029859676187) (lf 106115691405471) (lf 110620845065368920025317422) (lf 548899)) (node (lf 1335331) (lf 1679555) (lf 141304224686305) (lf 125357211287616)) (node (lf 15906218149) (lf 122609976533143) (lf 3539285) (lf 15906218149)))) (node (node (node (lf 1089541) (lf 12819226767) (lf 139103053766813) (lf 3375473)) (node (lf 1220629) (lf 68723570860085) (lf 7584161893) (lf 16107372656)) (node (lf 121508719730843) (lf 106115557105825) (lf 1007715) (lf 17046986878)) (node (lf 6641602578041397330052) (lf 13758931085) (lf 3293463) (lf 16912449603))) (node (node (lf 10134560903) (lf 132504104607917) (lf 140202833862871) (lf 3219847)) (node (lf 1237015) (lf 139100906021021) (lf 1958123) (lf 15771861020)) (node (lf 88521357615255) (lf 6778626117) (lf 8389615707) (lf 105565196386356)) (node (lf 792726454291169416) (lf 16040845519) (lf 3391797) (lf 16107962480))) (node (node (lf 92919001325701) (lf 11363464596172608782356) (lf 141302345474209) (lf 86871082516496)) (node (lf 7896026205551422750854) (lf 35738356211759) (lf 139104127590605) (lf 15771877406)) (node (lf 123705863954577) (lf 15638077639) (lf 139104060407996) (lf 15033876534)) (node (lf 1053944579064430754) (lf 132506252353681) (lf 3522881) (lf 17046683755))) (node (node (lf 96217938927759) (lf 11437233557518980268054) (lf 129757943210180) (lf 10470227996)) (node (lf 120409073885339) (lf 140200686117039) (lf 9372026984762365821102) (lf 1753123)) (node (lf 811043) (lf 1794255) (lf 1157564759124345024) (lf 131954281152576)) (node (lf 3288719399) (lf 6376104027) (lf 3514795) (lf 3288719399))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449468967) (lf 14967070875) (lf 3539301)) (node (lf 7674566190327676371080) (lf 4362543159) (lf 57731273482279) (lf 12080840756)) (node (lf 981871590655615122) (lf 9371810785588751483038) (lf 13577312605488510992464) (lf 15302156388)) (node (lf 55528894275589) (lf 1679437) (lf 3252619) (lf 1835075))) (node (node (lf 11074084997) (lf 62126769446957) (lf 1135030266232520860) (lf 3359091)) (node (lf 3556941829) (lf 35738221912093) (lf 15638257833) (lf 10940022812)) (node (lf 8117414157133615939732) (lf 1153027620231151776) (lf 679987) (lf 1597608)) (node (lf 10846928735012479320070) (lf 1695823) (lf 3211559) (lf 15302574180))) (node (node (lf 13355835527) (lf 8855301943827497320616) (lf 122610245099679) (lf 3473789)) (node (lf 100615582834835) (lf 139101174472877) (lf 68727060930637) (lf 10940039198)) (node (lf 8191210140077751713934) (lf 1026932878448541828) (lf 1711436586065690716) (lf 125356405981236)) (node (lf 1044931881915941000) (lf 16174948559) (lf 3408183) (lf 131956697071716))) (node (node (lf 11342585993) (lf 103366241058964) (lf 1153045214430625952) (lf 100065222246416)) (node (lf 720660063086346376) (lf 69823350956063) (lf 1957999) (lf 1376419)) (node (lf 123705863938193) (lf 127556637982856) (lf 1720444884831944766) (lf 131953610063926)) (node (lf 7315365933) (lf 680005) (lf 3244363) (lf 7315365933)))) (node (node (node (lf 1597573) (lf 11879702695) (lf 6241869853) (lf 3539303)) (node (lf 7674638256168252833928) (lf 12819341499) (lf 13208364209916567371814) (lf 1597592)) (node (lf 1286173) (lf 11806208975238779568176) (lf 132507057660081) (lf 1335403)) (node (lf 95119098552453) (lf 7315497029) (lf 3326211) (lf 15435874371))) (node (node (lf 11074183301) (lf 106114751783081) (lf 69825364451359) (lf 3375481)) (node (lf 99516339626131) (lf 68723570810909) (lf 16175145129) (lf 105563585773596)) (node (lf 18144022454295) (lf 565315) (lf 2089143) (lf 15436415078)) (node (lf 100616656707719) (lf 6375989319) (lf 3244331) (lf 16107880560))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 9371950412022486253726) (lf 3383707)) (node (lf 118208171548823) (lf 139100905906333) (lf 110016382146554406048989228) (lf 105563719991326)) (node (lf 35736342749201) (lf 15503843527) (lf 1711436585126035516) (lf 131953475846196)) (node (lf 1532077) (lf 16174948557) (lf 3359035) (lf 15772467302))) (node (node (lf 112710479126669) (lf 103366241058964) (lf 55531981545509) (lf 14362476560)) (node (lf 87971199090824) (lf 69823216672799) (lf 69826572574767) (lf 12215148598)) (node (lf 123708011454617) (lf 745549) (lf 141304358904033) (lf 13087801408)) (node (lf 15906250925) (lf 6241689621) (lf 3391829) (lf 15906250925)))) (node (node (node (lf 1335443) (lf 12819226791) (lf 68725718491165) (lf 3211631)) (node (lf 10403094675) (lf 35738222026805) (lf 62129454243941) (lf 15436284006)) (node (lf 88521223397525) (lf 11806208974138999439392) (lf 9445818464107209818288) (lf 16912449571)) (node (lf 125905424130181) (lf 15906513101) (lf 3383707) (lf 1925315))) (node (node (lf 2617434119) (lf 132503030849681) (lf 140202833862875) (lf 3473785)) (node (lf 99516339626117) (lf 139101174472891) (lf 909419) (lf 15033663516)) (node (lf 86441664369572614550798358) (lf 1614019) (lf 860217) (lf 16912810108)) (node (lf 128104447402149) (lf 14966972615) (lf 3211569) (lf 15436873830))) (node (node (lf 10268778631) (lf 33538930286643) (lf 141302345490593) (lf 3539327)) (node (lf 118208171532435) (lf 1564735) (lf 132507057823917) (lf 15033679902)) (node (lf 88521357598865) (lf 118211393151111) (lf 140754468831452) (lf 12214362166)) (node (lf 1925295) (lf 16175079633) (lf 3408193) (lf 16108052592))) (node (node (lf 25840603766799) (lf 93694038668630720082395158) (lf 13134550210374361710628) (lf 131951059927056)) (node (lf 87421711769747) (lf 140200686117051) (lf 132507192058063) (lf 1597475)) (node (lf 303139) (lf 1794253) (lf 141304224686273) (lf 126456722931776)) (node (lf 15906349229) (lf 14430036119) (lf 3391835) (lf 15906349229)))) (node (node (node (lf 2483200005) (lf 16040452239) (lf 139103322218701) (lf 3408241)) (node (lf 29139004465171) (lf 68723570860061) (lf 15638257893) (lf 16912679036)) (node (lf 103914654638229) (lf 141300197728433) (lf 1007699) (lf 12080971828)) (node (lf 8412490009117514285188) (lf 15906611405) (lf 3522845) (lf 16913031292))) (node (node (lf 11208302727) (lf 106114751733905) (lf 123710025162911) (lf 3375485)) (node (lf 30238650327059) (lf 106115557138605) (lf 1941613) (lf 131951865233436)) (node (lf 122606352326799) (lf 6778560517) (lf 8389615675) (lf 12080144436)) (node (lf 1044931881915957412) (lf 1712209) (lf 3424565) (lf 16913268860))) (node (node (lf 10268778629) (lf 11363446580124630417428) (lf 1153045214564942032) (lf 9663963152)) (node (lf 88520954929301) (lf 35738356211743) (lf 139104127590573) (lf 131951999451166)) (node (lf 123708011454623) (lf 14027382921) (lf 1153060608667254972) (lf 125356540198966)) (node (lf 3288703013) (lf 8855446076609906966672) (lf 3547567) (lf 17047576702))) (node (node (lf 927837190414786694) (lf 11437260579666835849238) (lf 129757943210148) (lf 10604445726)) (node (lf 120407194820755) (lf 105015911309471) (lf 9372022478413690945710) (lf 1753251)) (node (lf 1351843) (lf 1925327) (lf 1157564758318907584) (lf 138551351017536)) (node (lf 4228259887) (lf 8255168603) (lf 3391845) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9e0a682df0621 0x1d9a3f4c2870e41 0x159a3f5c7610936 0x1fbe17787ed8a76) (w 0xbde17b82fd03b9 0x187c17ec6430bfd 0x1fc6160826a8bff 0x19022e2c64f0b89)) (q (w 0x168c0c547f38c86 0x160600385810b06 0x15922c1c1b90645 0x25c08247f589d2) (w 0xa440864117822e 0x9ea092c1250256 0x93413d47f78a42 0x1fee327864c8ff3))) (q (q (w 0x32c00d47fd8c7e 0xd341fc47ff818a 0x1fcc30f48018876 0x200e28385470c3f) (w 0x772402c15b01d9 0x3b217ac2f505f6 0x11a424642fb82b2 0x1934327862e900f)) (q (w 0x202e32185d69013 0x1b5a406c63d0bc9 0x3b4407c16f02b2 0x204e1eb845e9023) (w 0x165e2cb86270a51 0x16fa313c57308c5 0x126c28545bf8c6a 0x20464088772902b)))) (q (q (q (w 0x20440b7815b0d9d 0xd4c027481181da 0x9e42e285ba902f 0x17be32185ee9033) (w 0x97a40dc4d308f9 0x14c43bb481d850a 0x20862988690903f 0x202c2de48238d2e)) (q (w 0x209e29d8562904b 0x15922f8c6350be1 0x1f140ee48298a76 0x6360bf818d032a) (w 0x159a415c35307f1 0x10f4415482d85c2 0x20c62b6855a905f 0xda2419c4990f69))) (q (q (w 0x58c351483587ae 0x20e6327863e906f 0x77241dc5c50ba9 0x81413c483d8472) (w 0x90419542058412 0x20fe1eb84668413 0x187240ec24d1039 0x210e30488418c9e)) (q (w 0x1672422c4d30abd 0x13a440a458d8b1a 0x16c42fd85e88b3b 0x6a423c1c906e2) (w 0xb0c2ad484986a6 0x7242c885b29097 0xa1440c881c8b67 0x16f432186309033))))) (q (q (q (q (w 0x20661268818909b 0xa02427c04d0385 0xb342ad4851835e 0xd9c1c9836890a7) (w 0x21560f481dc8727 0x157a42bc6430b79 0x216e212885989b2 0x21762f985fd0b81)) (q (w 0x17ca42fc1ab0501 0x5bc39e45f38bfa 0xce442445fd8e8a 0x1e940b787709093) (w 0xfe422a836890c3 0x5940b1877288ab 0x219622b855a90c7 0x219e0b281530dad))) (q (q (w 0x21a60bf81810385 0x1764435c6350c65 0xc54437c53910db 0x21ce21a882a90e3) (w 0x182243ac43f07f1 0x134c28848778c9e 0x21ee20f855a90f3 0x72243ec41f08bd)) (q (w 0x2ac07345b18b62 0x56c222846490ff 0x1936420864c888b 0x11561a884a708a9) (w 0x712326c64d0ac9 0x214a420c4a70362 0xee427f48818846 0x22162bd85189107)))) (q (q (q (w 0xe12443c39b0a21 0x119c1db84030732 0x3ec204488988ca 0x9ec2c985c69117) (w 0x2074142824d0b7a 0x58c05980ee911b 0x1b1c369801a911f 0x33c06980c90da7)) (q (w 0x1e143ff86d49123 0x1bba3ffc8910dfe 0x9040e248938a6a 0xb241954895895e) (w 0x16fc322489782c6 0x226631a86448b7f 0x39a44dc5bf0a95 0x194076489d80ca))) (q (q (w 0x1f9c41d8276913f 0x171431f427785be 0x14ec170854b04f2 0x228e17082789143) (w 0xc44405c80b0c81 0x229e05880ee914b 0x185a454c89b04b5 0x13d4455c371101a)) (q (w 0x194c31a85c8915b 0x22be2b382790b93 0x11f424181f509c5 0x7bc0fa81c69163) (w 0xb2c0ee48b389c6 0x93412d42bb8576 0x22de28e8474916b 0x22e607c841d0811)))))) (q (q (q (q (q (w 0x9e223ec4dd08f9 0x22f614188bb849a 0xb3e15e82cf03b9 0x5140a082930609) (w 0x163e2c8858e917f 0x151a2c8c0af04d5 0xb8445e48c18a76 0x231629d854a9187)) (q (w 0xc9a463c2ef115d 0x18fc2a548c985e6 0x1d7c26087669197 0x233e4128310919b) (w 0x7bc28848d184ba 0x234e28884e50a32 0x152246ac80b0a91 0x140c2a448d78992))) (q (q (w 0x17c62f8864491b3 0x16162c38585000d 0x17321c7c38f0a8d 0x6b40ee45878b2a) (w 0xc8c16b8564835b 0x16562ca85c28b9b 0x9e22d7c5af0391 0x147423945c38a4a)) (q (w 0x179e2f3837091b7 0x188a46ec2b303b9 0xbc13546238c4a 0x7c60f8826a91bf) (w 0xc8a470c5210acd 0x1b7a471c221052a 0x14842a548e585de 0x16f432088e784ba)))) (q (q (q (w 0x3dc04d45938b26 0x19242e088e68b7b 0x190616f88bc8b83 0x151a324c8cf04b5) (w 0xab42a448cf8982 0x20342fc48e98992 0x1a4077480d86e2 0x237615f88dc91d7)) (q (w 0x202476c43f08c1 0x193428442198432 0x23be0f785588c9b 0x158a478c07d0119) (w 0x3d442348f389d2 0x73c18348f581e6 0x226430043078396 0x9a247bc5490c03))) (q (q (w 0x1f6c46e48df91be 0xb140ee48f98586 0x20e430442b5856a 0x13042478549058b) (w 0x67c134460988d2 0x5a41954839839e 0x13c4279884691f7 0x142431a862091fb)) (q (w 0x3b247fc48f0c16 0x130447f4901807e 0x9b247fc46909d2 0x240e05a80ef004e) (w 0xad2482c5ff0a11 0x241e194832b05f2 0x8d40ee82b51191 0x1232464c907047a))))) (q (q (q (q (w 0xf3423349078a3a 0x17c42a64909883e 0x8f417a454d87e2 0x18322f8c3270656) (w 0x10fc232460d8c4a 0xf2421d84649217 0x10d420d8462921b 0x244602f88a6921f)) (q (w 0x152203bc07711e9 0x21741f849138982 0x180e312860290bb 0x2456076802501d1) (w 0x77248bc20f0651 0xcac17982f9047a 0x22643194919864e 0x99a44cc54b0c67))) (q (q (w 0x1562012c025004e 0x84442a491b89a6 0x151c30f850c90ab 0x24761cb84668c3f) (w 0x247e25483d70a31 0x1a490c3a300e9 0x1ac47a458f8b1e 0x4460a58111022a)) (q (w 0x187a47ac43507f1 0x10f41fc461f8a76 0xa5416b83269247 0x249e11a88dc924b) (w 0x2372494c0d50f59 0x24ae195832905f2 0xb4a496c4150a95 0x66c13642d383aa)))) (q (q (q (w 0x24c6234848e925f 0x3720f8c1f104d9 0x142206ec00b0012 0x115c076493389d2) (w 0x17762ef85dc88af 0x124249ac2e70625 0x128c1b4493788d2 0xbd4194493987ae)) (q (w 0x18d4305493b82be 0x24f613888928c17 0x77249fc42d08c5 0x16824a0c2c7056e) (w 0xd5449c45a18bbe 0x1da415586ac9287 0x24ac4938918928b 0xafc11e832a9233))) (q (q (w 0x24ae161826a924f 0x13fa022c0450431 0xce41ac4219897a 0xd1e19b834686b3) (w 0x6ca0dac1810369 0x12f427e41b38302 0x138625d84e089fb 0x1392271c4bb09c5)) (q (w 0x5fc0cf44e58976 0x6760bf819c833f 0x215227fc4bd1105 0x2cc3f8485582fe) (w 0x134625a84d08fe3 0x69a267c4b5099d 0x5e40d441a782f2 0xd2e198834a8353))))))) (q (q (q (q (q (q (w 0x13d20c4c1770311 0x5dc0c544f5896e 0x210602c88408317 0x2222165c2cb11dd) (w 0x12ec4594883866e 0x20e60ec88389113 0x23f2459c49711fd 0x125c30448ef896e)) (q (w 0x16060bb85808c13 0x1a2c5c58b000d 0x16ac0e440078b12 0x7262d681c88b13) (w 0xa32106c5b50419 0x174414645ab8b9e 0xa362e9828c8b5b 0xdc22dac5e506e1))) (q (q (w 0x17ac1b845cf8bd2 0x10062fb840086e3 0x14a22e8c6290a51 0x193c2d545298c56) (w 0x16b632185ac8b57 0x1742200c6430801 0x189410645d18c86 0x14a631a8528841b)) (q (w 0xa322cfc5df0b3d 0x18ec2c4428d8bbe 0x72631e81c88b13 0x16922dac63d0b69) (w 0x18b42d445a58c5a 0x174e31685e28b53 0x162a003c619000d 0x17ec2e7458b8bf6)))) (q (q (q (w 0x177e3cb801a8b9f 0x6a1bdc37b0035 0x1bdc00d4337866e 0xcb6196801a8bc7) (w 0x6a19cc3390035 0xe0400d437586ea 0x1796393801a8703 0x6a2f4c78d0035)) (q (w 0x1e7c00d45eb8ede 0x17ee3d1801a8bef 0x6a30cc79b0035 0x1d6400d46258f0a) (w 0x18ae3c8801a8c53 0x6a316c68f0035 0x1d0400d46358f12 0x18f6336801a8c77))) (q (q (w 0xe1200dc6b30035 0x1bec1c240198032 0x3e00783848c87 0x190a00ac0150709) (w 0x1c442ef43858e22 0x178e0ba85e28bbf 0x1792196c6f90659 0x1c1c2f445e58dce)) (q (w 0x17ae37985ea8bd3 0x17ea2fbc7190bed 0x1c5430c45fb8e3a 0x189637f86248c33) (w 0x18aa314c6ef0c51 0x1a0c316462b8e16 0x18d638186348c5b 0x18f231dc6eb0c75))))) (q (q (q (q (w 0x1a9c00d463d8cc2 0x190e43783168037 0x250a327c2e710e1 0x9c0cf466180ae) (w 0xdaa0cfc26d03e2 0x19b625483d7068a 0x1a3e27081f70ab5 0x972359c2110495)) (q (w 0xa141268539109a 0x14e443683108ddf 0xda237dc2e70def 0x1cea393c3d7095e) (w 0x1d223a0c2870512 0x21c23acc74f09d2 0x21bc3f3476f8456 0x64c1364785850e))) (q (q (w 0x1d7c24e87668f13 0x126424e87d08f1b 0xa9415586aa8f23 0x1a3e34785568f2f) (w 0x4ea3cdc3c908bd 0x4ec03c813700ee 0x4de17c832880ef 0x9a209dc4e70ac9)) (q (w 0x8440ee8839005e 0x24ac19583270596 0xe7c0fa84e08f3f 0x1e8e2ac855b04d2) (w 0x22e23cfc2c30f3d 0x35c04d4839888e 0x1342426c0af01ee 0x1d2436c5cf0c26)))) (q (q (q (w 0x13a4246439d873a 0x17aa45cc46910e3 0x23f600780150032 0x159a47fc52104f1) (w 0x364415492b85d6 0x251e26084729287 0xcbc19a878b0f3a 0x12e42a487d89293)) (q (w 0x14ec489494b896a 0x253e22483f8929b 0xa7c29fc53f0a95 0x7fc100856492a3) (w 0x7fc0fe88ff12a7 0x14fe14d853e91ff 0x24c201cc0390921 0x18da4aac20103fa))) (q (q (w 0xdc01c49578c06 0x256623484728073 0x159a4adc2c304d1 0xe24aec2db0a86) (w 0x7842a4495f88d2 0xb6c1884961899a 0x259646d854892c7 0x2582019c033066d)) (q (w 0x17a245bc4cd116e 0x25860078019002a 0x23e6161871911f1 0xfe2019c17f0065) (w 0x10b41fc4967817a 0x23f63bd88fc92d3 0xc524b4c34912d1 0x150c2b242e385c6)))))) (q (q (q (q (q (w 0x25b6306863692d7 0x133a4b7c0190671 0x13d22e7c5cf0c26 0x174c2f346138c36) (w 0x258e14d89628c37 0x6400780150c49 0x1fec2b349718f5a 0x25d61a8836892e7)) (q (w 0x229446249778946 0x183a4bcc2e1114b 0x2354188460f8b0e 0x8f411a81dc91ab) (w 0x25ee0bf8268847b 0x25be1a6835312dd 0x1f5c00c80150c31 0x25fe029836892fb))) (q (q (w 0x26061c9834706cd 0x260e02983db06d1 0xa61b4802906c1 0xd8a4c2c34706c1) (w 0x88c1714987868e 0xb8e4aa83148447 0xd2a4aac2df04f5 0x68c13c434b8076)) (q (w 0x69413e42dd85ba 0xeb41d4848c9313 0xeb615285488753 0x109e2158377084d) (w 0x22c046802300e9 0x22e059826a8047 0x110c215c3c508c9 0x13a429d88029317)))) (q (q (q (w 0x50410e807e9007 0xdf421c821d8286 0x263e2e88650931b 0xac1d0812300e9) (w 0x7b6043808d03da 0x19321d0c3b706b1 0x1792326c4c10a76 0x3a407680ad00ae)) (q (w 0x264e29a87289323 0x26424cac2850e42 0x34c39449919206 0x240c4c880ad0bca) (w 0x32439449978e3e 0x265c07780570bca 0x265438f89031322 0x114622888649323))) (q (q (w 0x1fa2432c5750aad 0x26440b787231326 0x264626985568fd3 0x148e28e85230a99) (w 0x153630285f307e1 0x3b2302c2910215 0x265e065899580ae 0x2666396849d0e69)) (q (w 0x1caa4cdc05b01dd 0x32c07647e98fd2 0x15a24cec05102ae 0x34c076499f89d2) (w 0x3a401e80ee9343 0x1cbc24d87349347 0x187e260861e934b 0x269e05580b10bc9))))) (q (q (q (q (w 0x1a124a3c469128d 0xf5c28d49a98fd2 0x11a424b84749357 0x26be1eb8464935b) (w 0x15e43d0853b0f39 0x229a4d8c4630ae6 0x3e436849b380ba 0x23642b249b58d62)) (q (w 0x175c328863f061e 0xa0c15285d10b2e 0x14ec19a8333049a 0x26407448d985c2) (w 0x240c1968097136f 0x126c298878e9373 0xa142cb862f0a72 0x1e0c4dc873f049a))) (q (q (w 0x15ec3cc83350666 0x1e1c0b784631362 0x1a343ab8405080e 0x255e4ab84729363) (w 0x101c4dcc5751025 0x255c29c49bb880a 0xcd4197849d12af 0x9bc05a868c937b)) (q (w 0xcb415181970e7e 0x3f607e81030d62 0x25c081c19504dd 0x43c15181050e7e) (w 0x27061ec8460937f 0x101420389c382ce 0x26fc0ae89c0938b 0x1c9407e89c50d62)))) (q (q (q (w 0xb84188876f0cd6 0x101420388310f42 0x1e1c4dd8799050e 0x1b4207ec5dd0f3a) (w 0x8ac16f866b02ba 0x1544321831108c6 0x101420380fd052a 0x1e6425f89bd0f16)) (q (w 0xa1c3ce87871376 0x14c43c140fd8bba 0x18e22a8c49b0f1e 0xa1c2a8853901fa) (w 0x1e1c3ce89bb0f32 0x21ac2a8853881fb 0x1e8417083110bb2 0x15742ab82950ada))) (q (q (w 0x1e64143840501fa 0x3f63ce87871376 0x15460a781511369 0x19ac20284071381) (w 0x1e1c07e81490aa2 0x3f64d8876d0eae 0x1dba2a8c4c11379 0x105445248318936)) (q (w 0x5240b286b10556 0x11841eb857c936b 0x1e8417089b508c6 0x101420387830a5a) (w 0x1a342a2876d050e 0x1e1c4d880fd0eae 0xa942cb88ca81fb 0x101619a8333049a)))))))) (q (q (q (q (q (q (q (w 0x3c038c0710249 0x4963ca832d020e 0x232e0b2815b020d 0x200423083cd001d) (w 0x11824d8c0cf087e 0x4924ddc43b078a 0xcb44d881070162 0x1c92092c9bb0f2a)) (q (w 0x26407389bf80d2 0x1e3a092c125012e 0x15d429887991062 0xf343ce845108be) (w 0x20043d08019136a 0x26414882df0a5a 0x232c084866b0da2 0x5240b2816d02b6))) (q (q (w 0x4961438795024a 0x1e0a418c05d0e49 0x1d5c3b680fd024a 0x14b43c141258f0e) (w 0x64007832c936b 0x1e541ca83c9138b 0x1816302826a938f 0xa8c42ec85d04b9)) (q (w 0xcbc199824d014a 0x181439f49c9850e 0xa2302c6b11392 0x14e424a8783069a) (w 0x273617e86311397 0x162449c84f30f1d 0x1e0c2cc834d00be 0x152c2b280a90552)))) (q (q (q (w 0x1fcc3fd83f10a7e 0x272c318862f0bde 0x1e74007853b080a 0x181408784230842) (w 0x1bd41998795065a 0xcbc00280030f26 0x1e8417082870816 0x2312001c9c7136a)) (q (w 0x1e7435880058556 0x200400c841f0842 0x102c3ca87f30f06 0x22940a8866a8153) (w 0x1ac41b582ab00ca 0x107c21083990f3a 0x12543c188010032 0x26405486310a72))) (q (q (w 0x26d43d082e10006 0x4942058795138e 0x1d5c3b682870f0e 0x1154073400381fa) (w 0x1e0c392878f00d2 0x1e8222ac5390936 0x115431880a9136a 0xd141b140a98132)) (q (w 0xf141a6878b08ab 0x10843ce800f0aa2 0x39c06781070846 0x232c3ca878300be) (w 0x494054832d0aa3 0x1d5c3b682870f0e 0xe001879901fa 0x1ac405a89c90e7d))))) (q (q (q (q (w 0xc04b811b065a 0x1d5c3b681250816 0x1e742bc83268007 0xa14054c25d055e) (w 0xa4c2ca873f049a 0x1ac42fa80b50522 0x46c1f8832d0216 0xcbc199809d012e)) (q (w 0x2a2092c16f0816 0x2941f885f50b2a 0xcbc199824d050a 0x3ba054c16f0816) (w 0xa4c054873f004a 0x5bc358810b0522 0x474012888e8153 0x15ec2a88798804b))) (q (q (w 0x1e0c21d83c508ca 0x9439f828502de 0xcb40548421001e 0x1e0a012c1250f2a) (w 0x29412e40a99002 0x4944db8024823b 0x3f4001878702de 0xb242af40258eae)) (q (w 0xa4e03480ea824b 0xcb22a8c16f0f0d 0x3a407780991062 0x41a2ccc0030aa2) (w 0x2c43c387831362 0x15442cc8097065a 0x9400180fd0f2a 0x960ca87248007)))) (q (q (q (w 0x2612001c0030d19 0xf5c26c80fd8052 0x108c2ad45519356 0x17d62ca86068b33) (w 0x972302c1571139 0x39237ac5970b76 0x21720abc15700c6 0x1e4e1978333014a)) (q (w 0xa2418c243011d 0x14ec416485d892a 0x24e64758724911f 0x223a4c2c43d0f05) (w 0x26143d0853b131e 0x93419a8333085a 0xd5e1ab83f8930b 0x134c23f40d981b2))) (q (q (w 0x11cc2ff85069363 0x26d60aa84628bff 0x101c1d983d30029 0x9724dbc46308ce) (w 0x9724e3c24d0506 0x12643c549cb8546 0xd541b349cf8f1e 0x101c21f810693a3)) (q (w 0x13744de878a820f 0x26de2ba89b6937b 0x26f248ec91d0abd 0x26f6143855d097e) (w 0x24744de85790ed9 0x108c14889b70f32 0x41c465810d002a 0x1e54203843f0876)))))) (q (q (q (q (q (w 0xa1c29c410d8022 0x34c086882a936f 0x1d5c00187830d1a 0x9342e8410d8f0e) (w 0x1e0c06988728ba3 0x10fc4a149bd8d1a 0x41c059873e93a7 0xd4c07383f9130a)) (q (w 0x1e0c02b801101a6 0x1e7434680111196 0xc3c3810d137a 0x93412e41078eae) (w 0x3b40698782821b 0x1db4346816f00ae 0xe0018787020e 0xd8a083c3cd08c1))) (q (q (w 0xdaa465c3cd0682 0x12bc3924985937e 0xf5c4bb8782937b 0x324056809a93ab) (w 0x70c11981b493af 0xd4c4eb8033038e 0xdac1b489d50f06 0xc4de872500d2)) (q (w 0x21cc00a49bd87ae 0x26f434648739002 0x1db40b7868c937b 0x544e249d5850e) (w 0x18bc29c49c58f2a 0x10ec069835693b3 0x276e02f866c86af 0x21ca4eec3cd06c5)))) (q (q (q (w 0x15c06983531196 0x277e25687249197 0x27863ca88cb0f05 0x14e24f1c1f909c5) (w 0x94241496d92da 0x9413649df93be 0x277c1a2832d015a 0x1022012c68d13c2)) (q (w 0x47c05c49df886a 0x11841fc855d01be 0x115c2ab411f8022 0x47c346805701a6) (w 0xe641e6839b06a6 0x47e0128031068e 0x47c19680ad0d19 0x2774439411f8062))) (q (q (w 0xcb402b80d306a6 0x47c3ca80b5015a 0x153208fc7830d1a 0x47c3ce8949082a) (w 0x27434680b30d62 0x1e2c24e832f0666 0x47e4de8799004a 0xcbe3f489d511d5)) (q (w 0x1db433582df0edd 0x56c0b7816d0da2 0xcbc49c849d0292 0x1e2c4de87990eae) (w 0x96346811f004a 0x47e21a843b1389 0x1db2197c2e1061d 0x5940b786b11392))))) (q (q (q (q (w 0x1e7429d840488af 0x15ec2ba87a10eda 0xabc3c944058ade 0x10843ce86b10a9b) (w 0x2522335c40b083e 0x1e6424a8363068a 0x10144e6802900be 0x34c0648465065a)) (q (w 0x2714054843b069a 0x1e742a686b10836 0x102c34684570f06 0x101612682850cd6) (w 0x10ec3b6857908c9 0x106435889c51392 0x115c33584050846 0xa1412687830d1a))) (q (q (w 0xf144e244058816 0x2712335c3950832 0x153435883c50836 0x19ac3ce83950816) (w 0x1016142824d080a 0x1fba2a6c06906d1 0xcd4199853b131e 0x101400184088cd7)) (q (w 0xe3ab80250e7e 0xda415184950ddd 0x38c1f6876d0d62 0x26ec22b816f02ca) (w 0x271405483c5069a 0x9439f84050006 0x47c34687830eae 0x17c1b140038f06)))) (q (q (q (w 0xfd419683430153 0x1bba071c0d30192 0x115c22883ed052a 0x1e84335879d0d1a) (w 0x1e0c21f86d1087a 0x38c076824d085a 0x1a3400183cd0f06 0x38e3ab80250e7e)) (q (w 0xda41a08351139d 0x1e0c0718495130a 0x26fc00183cd0d1a 0xa8c46840e38d1a) (w 0x1db436886b105be 0x5bc0ad816507da 0x38c230814908ae 0x10143468003079a))) (q (q (w 0x9439f824d050a 0xaa446b40038eae 0x10840aa8460804b 0x47e170827a81c7) (w 0x96a196c1f709c5 0x1a40cf4405854a 0x15c1d98362833f 0x1e1a22bc0d307f2)) (q (w 0x6c40e140038006 0x1a3629a80028cd7 0x2652358c3d706d5 0x1a343c146d181a2) (w 0x1d5e0b280e88d1b 0x20123c5c5751089 0x1e76066879380d2 0x11323d0c06906d5))))))) (q (q (q (q (q (q (w 0x10b423047e986ee 0x654056826c908b 0x235e03480ec90e7 0x21c20cfc19f01d5) (w 0xd1a198c3350662 0x21c61b080290736 0x9a249cc21509f9 0x8bc41e4949832a)) (q (w 0x26160188346907b 0x263e1c883fd06e1 0x26f605080a70b1d 0x3c00a80190c59) (w 0x10644ef49bf8d36 0xf141e68014938b 0x1f5c007897c9393 0x7c2c7898e92fb))) (q (q (w 0x96c2a5825d0a92 0x273606a83f88b1f 0x10160bb817b0809 0x1b92497c0b5125d) (w 0x13a424749cf895e 0xaac0a686f693ab 0x277e05a878893bb 0x1bf24f0c14d0df5)) (q (w 0x2d42f149e58a6a 0x53418849e7815a 0x27ae1eb851493d3 0x1b14352829504ed) (w 0x2f4067816504d6 0x5e403480eb01de 0x279c4f286ed02f6 0x27b6296871a84ef)))) (q (q (q (w 0x15624f7c5c513b1 0x178a4f8c41f09c2 0x27ce00780150032 0x11fa4fac159064d) (w 0x248a4fbc195095a 0x124405e871b0692 0x171443b827d1146 0x12460be817b02f2)) (q (w 0x27522e4c5c90ac9 0x18ba491c17d02f2 0x1bb414385390922 0x9da248c6fd13ca) (w 0x1bb4143870d1196 0x1c1434086fd13ca 0x1c0424884990dca 0x9de37e85310e12))) (q (q (w 0x3bc064805d0bc5 0x1b92248c16f01d2 0xacc4a445e3894e 0x3bc06989e68e0b) (w 0x1bc4380816f01da 0x275637e868104ee 0x275402a89e70921 0x1a0437287010dfa)) (q (w 0x101213bc2770de2 0x101613b86e90512 0x1a920c7c18f038d 0x96c05282950b32) (w 0x1ba40bb817b04be 0x8c4478449184ee 0x23c603480e68b33 0xc424eac3b308cd))))) (q (q (q (q (w 0x17407749e785ce 0x27ce38689f293f3 0x1a4076816f0e01 0xa2437886fd01aa) (w 0x1ba414286ed0dca 0x14c438449fb84ee 0x27fe29886fc93fb 0x248e24d896d1245)) (q (w 0x27fc384896d93da 0x1bb24fdc6fd13f6 0x5e405e80d504fa 0x1c22500c6fd02f6) (w 0x27ec38949ff93fe 0x146c1da821893f7 0xbcc0ee84db0a26 0xed6386817505f2))) (q (q (w 0xc9414081ab1281 0x90429981ab876a 0x1bb437880d50a5e 0x5d414282890dca) (w 0x1bf413b86e90e1a 0x90429781aa876b 0x27ec372870d02ea 0x27414941758a66)) (q (w 0x1b1417789ec8357 0x206416b832902b2 0x5dc0bc82410356 0x27ec37e82770dd2) (w 0x5d637281750dda 0x242a0d5c4910e01 0x53432f86c507ba 0xa8c188814902a2)))) (q (q (q (w 0x136e37e82770dd2 0x144e2118165107d 0x175c38084db0d4a 0x5d437881ab10ae) (w 0x1bb20d5c9fb076a 0x1c6c17084db8a6a 0x5d437881ab0a5a 0x215c24841758dfa)) (q (w 0x5d450085c70e02 0x5d634089fb076a 0x6ae26c83d30a35 0x1bf21dac5e302e9) (w 0xed4384871312da 0xa144f286ec876b 0x9dc37483b50923 0x178e20f891c876b))) (q (q (w 0x124613b84910dd1 0x1c5c1da89cf02e9 0xed629686fc82eb 0x14ec46283e50b2d) (w 0x1ba4152817d02f6 0x165432585bb04ee 0x1c6a0bec175080a 0x5f60be83b5876a)) (q (w 0x197e37e843d135d 0x119c21a83d313e5 0x1b1637e890d08c6 0x108435282af1151) (w 0x102c4d7843513e6 0x243438d853b0d8a 0x1bf40bb817b0cbe 0x1c040ba82770dd2)))))) (q (q (q (q (q (w 0x197c0b786808cbf 0x12440be86f10e02 0x124624d853882fb 0x1a406a816f01d9) (w 0xa2437286ed0de2 0x1bf413b86e9050a 0x5bc46b86e48cbf 0x27fa352c7010d02)) (q (w 0x18bc362c5390936 0x5f43898a010b8a 0x1c2638086810cbe 0x101442b86310d89) (w 0x197c38486a50de2 0x5d40be87130d02 0x248c4fe41758e02 0x5d437e857b0e26))) (q (q (w 0x1ba44f286ed050a 0x27fa0bec70104ee 0x1c042ba87131246 0x171c42b84050e2e) (w 0x1ba414481751402 0x594478417584ee 0x1bc40ba8292880b 0x5d604e868102fa)) (q (w 0x16ec2e288a309b5 0x1bc4144817504be 0x5dc0bd817902fa 0xed413b86e90dfa) (w 0xe8c4f141758dca 0x5e61cc898482ef 0x24c20bdc499126d 0x12644af417d8932)))) (q (q (q (w 0xe8e25a898e84ef 0x88a1dac4971171 0x12d44364223829e 0x197e24d89b689b7) (w 0x1542340c1df116d 0xc44c045518aea 0x61c12f46a586ce 0x1b9620e88528d8b)) (q (w 0x17d612f85f508ed 0x7fc2e1c5c3091d 0x1f144b041ff8402 0x13861cb84e08dd3) (w 0x1bb600880090175 0x42a378c4c308e5 0x51e0a2814702a6 0x3a20a9c0b51335))) (q (q (w 0x118a37ec0c9015a 0x108c2ae470193aa 0x7f4103850a8e13 0x9e401b80c28e1b) (w 0x1041fc471384f6 0x202429c4041807a 0xa1438dc7ef0e2f 0x24029898690a7)) (q (w 0x21b646b89a880a7 0x22de34784df0aad 0x23ba088c1750221 0x5d400348b982ea) (w 0x16160ba8584800f 0x16c22c5c1750b15 0x5d403b45b182ea 0x16ce0ba85b280ef))))) (q (q (q (q (w 0x16222d7c1750b5d 0x5d40e4458982ea 0x211e0ba88468393 0x26f22c7c1750b1d) (w 0x13c43e8417582ea 0x12643b048ef89da 0x100c226491d8ebe 0x7d40f48514889b)) (q (w 0x16bc2d481a683d3 0x3c00a8634834f 0x14422d4c7bb0032 0x23ea491c4d9079e) (w 0x172445d42b5856a 0x17260d184f305da 0x16020d6c1810359 0x7e12d825d003e))) (q (q (w 0x13b42b183ab0a0d 0x18dc311862f0ff6 0x23ee10084f48b03 0x215c20a80a511cd) (w 0x20ec3f348e78fe6 0x24de151811c9263 0x257e3eb82410e65 0xdfc1bc853112e1)) (q (w 0xf5c28849618706 0x1a6a4b6c4bb097a 0x64c39949859206 0x15624c3c0b504ce) (w 0x154399498f8976 0x1bf42ef80d301da 0xdfc1bc898712e2 0xc6618c831b0706)))) (q (q (q (w 0x9344c3c9ef04f5 0x3443b282851337 0x1f5c076849b017a 0xb5c399824100aa) (w 0x1d344b087cf0636 0x32446b49b78632 0xe0c1bf837912e2 0x26de4db85df0636)) (q (w 0x26f6076809501dd 0x24524dbc9b70e65 0x273e18d89b71252 0x70c24a8285130d) (w 0xb5c02e80ef005e 0x6d418d8915017a 0x9344db800903ae 0x273c3b283190e9a))) (q (q (w 0x257a18cc73312c2 0x14ec3fa431b8936 0xe0c18c89be92bf 0x193218cc37906fe) (w 0x10bc45c464d89d2 0x14e24c3c5650fda 0x177a44cc53b1132 0x26de4de80ed01a6)) (q (w 0x211a4e7c5790b51 0x14b43d649d58992 0xa040dc80ec93c7 0x14e414287651252) (w 0x1bbc494876493cb 0x23ac034809d01da 0xa5418e88f90e9a 0x1f6c25d81d70ab2))))))))) (q (q (q (q (q (q (q (q (w 0xc6e34d87330636 0x24a4140858301d9 0xdfc4e7831a863b 0xc6e3ed83790706) (w 0xc9c48189b305a9 0x1eec034816f136e 0x76c0e8869b12e2 0x15141c1837f06f2)) (q (w 0xb5618d83190e66 0x1d344c289b712e1 0xe0c1bf837913ca 0x33c4b8458380d2) (w 0x1fec2b282ef0dba 0x1a407685830c5e 0xdfc18c831d0eca 0x14ec27483790706))) (q (q (w 0x1ccc12087d70636 0xc8418f89e30fbe 0x9043eb849b05aa 0xdfc1bc89bf0e66) (w 0x23e44c742d58706 0x177a18cc7db03ae 0x42a18dc0ad016a 0x24b218ec0b3015a)) (q (w 0x124480431f8a76 0x23e64b087ce8b07 0x53432742d585aa 0x12c02388be9203) (w 0x2c40558338808f 0x11fa494c16101ce 0x76c0eb87c5031a 0x334402418d8976)))) (q (q (q (w 0xea416e8846930b 0x14742a0838b03ce 0x24cc285896b0a42 0x12cc24d84e90fea) (w 0x25843e782210f2a 0xa1c3fd88770b8a 0xea616a877b05c2 0x1f7a259c287065d)) (q (w 0x1dec110832f0a5a 0x1bf42ef49b385aa 0x1a434d49cf80aa 0x1ac40b6824a93cb) (w 0x7444db83470f76 0x1eb416a837903ae 0x279434d81c30326 0xa020c6c18d08d6))) (q (q (w 0xb5c4d9876501aa 0xb543bd8221061e 0x1af438487da9367 0x12ec14a82a3054a) (w 0x21fa4f2c2d50ef6 0x231420a86bd02ca 0xce43ef87db0192 0x15bc336857506a6)) (q (w 0x1f5c3e2896d0e4e 0x21ac29c849b0932 0x26cc2eb85d90fe6 0x1a6c3dd806913ca) (w 0x6343a682890f5a 0x1f3c16a877b0e22 0x2094187418d92c2 0x193624b864c8bb3))))) (q (q (q (q (w 0x69427881750745 0x20b412e8549118a 0x215c3f988bd0aca 0x17542eb85c50ff6) (w 0xb84141824d061e 0x70a336c2a50a76 0x1cca388c05d0326 0xaac35e418d831a)) (q (w 0x14f420685468f8b 0x1eec402869a8f9f 0x6ee399818d0376 0x6ee0dd80cf0d35) (w 0x1f5c33a82430e65 0x12cc18a83a9029e 0x18bc31b85dd0c46 0x1f7c17082210c72))) (q (q (w 0xb543bd828713c6 0xa1c0c684950a72 0x1b720c6c2d50ef6 0x1d920c6c18d0376) (w 0x6363d6818d0a6a 0x3b42c180d50369 0x6ec0b687ba8377 0x6340dc896103ae)) (q (w 0x92c12387ad0d36 0x6ee16a81d703a2 0xf6c4c184a900a5 0x74412281bb06f2) (w 0x75c0d9804d05aa 0x6d2029c18d12c2 0x1eec39383530a6a 0x6ec02981b90f5a)))) (q (q (q (w 0x14e0c6896103ae 0x15220c6c9e30fbd 0x24c00f41b38a76 0xa0c126825d04f6) (w 0x230c0128913034a 0x16542c3853b054a 0x257c32887f30cae 0x18c33a402585c2)) (q (w 0x131426188468127 0x6ee2c486108373 0x1c220e8c2db12d5 0x151a122c4bb059a) (w 0x211a123c53d07fa 0x14ec47941e183c2 0xb6e38b87ec85ab 0x169a1bcc227061d))) (q (q (w 0xe2428343a98392 0x18c43f984c70a8e 0x6a21c4c6370c46 0x241c3fa41a98752) (w 0x14f629a87ac8753 0xc663ed85790631 0x11c056889d00fd 0x22fc0a183f90216)) (q (w 0xdfc067815b087e 0xc143ed82450706 0x1a6c18c81d703b6 0x18c0a989b6808f) (w 0x1dbc33a873302da 0x15d43eb410b8d36 0x1f9c14a898f0216 0x177402386dd029a)))))) (q (q (q (q (q (w 0xb843d685390c72 0x1af42b0853d0eca 0xc643bd87db048a 0x39402a807e808f) (w 0x1a6c1bf81d702ae 0xe0c45f8143063a 0x75c0ed83050d36 0x1584067815b0e66)) (q (w 0x14f43b2888f085a 0x14e431787fb0ef6 0x42e34d87ad008e 0x1ccc0768915139d) (w 0x1cca0abc69b0f5a 0x75e18d85df13f2 0x1eb40ab80d30192 0x1f144f341578d36))) (q (q (w 0x1b740ab814902ca 0x177434d877b0216 0x42e02385390c72 0x10b421f87ef0db9) (w 0x245402085de82af 0x75a0edc69b01da 0x1bf40ab81db01a6 0x5bc29e87650f5a)) (q (w 0x14e431787fb0216 0x193a023c69b008e 0x5b436e86750456 0x42e34d814902b6) (w 0x274115809301cd 0x177434d86ef065e 0x161c170827b017a 0x24e12685390c72)))) (q (q (q (w 0x1f5c2ba83d70a2d 0xa8c38486bc83af 0x1d3425d8093052a 0x1dec399810b008e) (w 0x1eb40eb85350eca 0x14c25d84bd0fb6 0xdc0ba40938f76 0x9ec2b283b10746)) (q (w 0xb84461888f0dde 0x231429e8765049a 0x24c29d82a50a92 0x18bc2c387f30ff6) (w 0x1dec29c86390c62 0x1eec023874d0f2a 0x15e421181248127 0x11c377874c8217))) (q (q (w 0x49414a8558824b 0x1d9408586bd014a 0x1d3425d85790a7a 0xbbc36e4125808e) (w 0x1a6c05e80cf04f6 0x11841af80e682eb 0x152c377840b013a 0x75e34d83f902de)) (q (w 0x1af407480ab03b5 0x55c0ba81d7055e 0x14f43b2824d0f5a 0x18bc2c387f30ff6) (w 0x14ec29c86390c62 0x24c0b781250fb6 0x1eec34d80470e9a 0x3b402a831a808f))))) (q (q (q (q (w 0x1d92049c69b01d2 0x4963bd82870a7a 0x34c18d89f90bbd 0x5bc3d680930dfa) (w 0x24e4d4869b024a 0x5bc3d680d510d9 0xa24142877b0eca 0x1a6c02380930e9a)) (q (w 0x1f5a023c18d0f76 0x12ec25e849b13d6 0x11c24a87bb00a6 0x1474247404791f2) (w 0x80c105848e80a7 0x1c4c003859a8127 0x4960538584800f 0x23f20abc4cd0a91))) (q (q (w 0x55a0bac41b0842 0x15d441f41578552 0x128c1eb8360831b 0x134c254851a83af) (w 0xb0c2bc832a83b7 0x24aa105c16f0407 0x12a424042458a86 0x4bc2d5431989a6)) (q (w 0x56c351412f8266 0x15d42bb87728267 0xc7612785968637 0xcbe3a285750e9d) (w 0xdfe3ae85750ecd 0x77217bc04705ed 0x11c44141dd808e 0xbd602382f48707)))) (q (q (q (w 0x22c2167c047059d 0x11c46e43a3808e 0x12f602388d28977 0x246229ec0470be1) (w 0x11c42a4547808e 0x169e023893a8b37 0xaea2efc0471281 0x11c00742bb808e)) (q (w 0x17c6023879e801f 0x6200ac0470029 0x11c11e4019808e 0x184602388c8847b) (w 0x232a33ac04712dd 0x11c41e469b808e 0x1b7602389c88d7b 0x6b215ac0470569))) (q (q (w 0x57c33f4047808e 0x1ada0d6c80f0d26 0x151a384c16302de 0x3c31d45478af6) (w 0xb0c4bd85f08e27 0x3c00c86288be3 0x6400a862a8e67 0x19c1b1474d801e)) (q (w 0x15cc2b887bc8ecb 0x1dee1cd84e48ae3 0xca419582bf05ed 0x12ec17b83268653) (w 0xbde194822f0472 0xca603484af0d61 0x1c4e00c80150e25 0x17923cac0a50e11))))))) (q (q (q (q (q (q (w 0x20da3cfc00f0032 0x1c144f847ad82b2 0x82416586bd0ab6 0x1af2101c2c30406) (w 0x1eee195832705e6 0xadc2ef86bd026d 0x128424141378f76 0x7c0ef830e8f77)) (q (w 0xa842d847c584b6 0xaac35445b1852e 0x1f6e0b288ea8faf 0x20c23efc0690e4d) (w 0x1a1a412c16d07ba 0x1ada418c67d014a 0x26aa099c8670266 0xa1c3444837895e))) (q (q (w 0x21562b68462907b 0x18d2428c0d110a1 0x772433c0ab0162 0x1aba43fc2330476) (w 0x772441c16f02ca 0x22a17fc30105fe 0x139c403408b859a 0x6400a801a8603)) (q (w 0x8c41674807801e 0xf44037808f0256 0x2bc05b862c8257 0x12bc28c42318cfa) (w 0x12b427048b187ae 0x1386034836706c6 0xd9c1b184af07bd 0xa840c2825a87bf)))) (q (q (q (w 0x1e7e00a879e917f 0x5439948c99212 0xbce17981dc8e67 0x71a101c5790405) (w 0x65438284ad0d7a 0xcac11c82f49197 0x1af42d342f593ea 0x15e417a82c7056e)) (q (w 0xb1e17c82f2856f 0x1592179c97b0405 0x56c15b42f589de 0x234e0f2825a856f) (w 0x23762b288fb061d 0x1dfa308c57b0c21 0x142247cc57b0aea 0x2cc3ed48fb89de))) (q (q (w 0x3340ad80e88fb7 0x5fc13686ea819b 0x12040bb8034920f 0x2406880b8806b) (w 0xd641b240b9812a 0x15d41ee846682ef 0x246607f898c86cb 0x213a495c5751321)) (q (w 0x213e03487df095e 0x80a335c4a70cd5 0xddc227420382de 0xf5c22f8347076e) (w 0x113e2ba83290fbe 0xca4227841f068d 0x83c15d8948889f 0x12b449dc1c3038e))))) (q (q (q (q (w 0x233a4a0c19500d2 0x21a449d48db91b6 0x254c47d493b832a 0x258629085649293) (w 0xcb2335c0590cd5 0xcb6241847f0682 0x13ae27581a3091d 0x62263c4c713a9)) (q (w 0x26d24b6c41b0842 0xd04240496f8846 0x107c38944d589aa 0x89447d49838832) (w 0x65c1a2848091f7 0x16543e2498d895a 0xd14241498f8bba 0x83e10781b49367))) (q (q (w 0x211a4dac1c70386 0x133a4dbc413081a 0xe0c19441bb8376 0x119a267c3d70fbe) (w 0xf3c28d49c987a6 0x275621089be939f 0x47a4f1c4150cf9 0x4aa08fc24d0506)) (q (w 0xb9c4cf412b884a 0x27ae20c879e93cb 0x7124f6c15f0d91 0x21a24f7c8690d7a) (w 0x27c6341886980d2 0x1eee1a281970f75 0x11e034804713dd 0x2940d081831031)))) (q (q (q (w 0x27ce43486e693df 0x44608a806d0221 0x1cba08ac3d703b5 0x126c3e141db8932) (w 0xa1408649f58f8e 0x11f61a0847c821b 0x1c8c37989410d15 0x13ee27d851093f7)) (q (w 0x27aa20ec41d0ab9 0x24144d649eb9212 0xf14221845e920b 0x27fe2c585b093fb) (w 0x280626e84250aad 0x1a3a501c38b09b5 0xb3c2ad468f872e 0x1a3e3478556940b))) (q (q (w 0x24fa503c24d126d 0x108c5024a0982ca 0xf4403783a4940b 0xe9626e8341084a) (w 0xd14073802f0905 0x238412e43d180be 0x17542eb87fb10ae 0x176412e4a0b861e)) (q (w 0xe722ecc24d05c2 0x12a426a402d805a 0x6ae2ba81aa873b 0x270226ac5750a25) (w 0x18c412451382da 0x4562ba8114904b 0x1842499c49b1265 0x4448c461182d2)))))) (q (q (q (q (q (w 0x11e25380469233 0x131a270c7df09c1 0x12d40dc44c7896a 0x154608a85508373) (w 0x4aa0ffc1a303fd 0x125c482412b80ce 0x176614185d8920b 0x164203bc14b00ed)) (q (w 0xb0c1794591859a 0x239e15788e685e7 0x262a49fc149127d 0x262c4644a0d82b6) (w 0x12a440d48c982b6 0x3bc0bc83629037 0x283e05286ac9317 0x17c2508c0a50d75))) (q (q (w 0x76c3964a1382de 0x2856170872083b7 0x285e3e584990fa9 0x28663a384990e91) (w 0x27fa419c8330f6d 0x126434b4a1b814e 0xaec2ad4a1d8d2a 0x1c1c24c870a943f)) (q (w 0x1e463c889f49443 0x1d224fac2890d0d 0x47a511c74f0936 0x10dc4be4a25817a) (w 0x28a610881dc944f 0x1762515c24f04b9 0x6aa516c2a1044e 0x222c00c4a2f90fe)))) (q (q (q (w 0xc1e18386b29117 0x1b9a309c5b30c25 0x1a444a46b393e2 0x72c0e783089463) (w 0xc261e38368839f 0x1192519c3c508bd 0x5bc26744438886 0x72c11b8022946b)) (q (w 0x8de4bd86ea8047 0x28c2011c07d0045 0x12b449d407d8302 0x1a5c24d869c9277) (w 0x1ddc24c877492f7 0x1df424d87769463 0x1df424e8774946f 0xb9427985649473))) (q (q (w 0x27b64f687229477 0x27f64be89fd0dbd 0x24ca4f4c2a313d1 0xf3c0074a3d844e) (w 0xcc43cc4a3f878e 0x1e662208a268663 0x287e0ec81d5143d 0x1d8a50aca150e71)) (q (w 0x14e2513c7ab0a6a 0xeb43bc4a418c66 0x8640f44a438e96 0x7a60e58373079e) (w 0x192c2b285030759 0x17642dd85950ff6 0x291629d824d04ba 0x14f42d382b30479))))) (q (q (q (q (w 0x85c48b423d924e 0xa4408c81048a7b 0x2662ad813d0132 0x120c0bf819b0701) (w 0x274c1fc835b06ba 0x56c1eb868f0d22 0xb4409e80ff08be 0x118c0af81550202)) (q (w 0x10642ad855703ee 0x4f64e286908203 0x1064231815b0202 0x156c08c813c8203) (w 0xc2c22f83d902e2 0x4f6080841908c6 0x156c148811701d5 0x271404c83f906be))) (q (q (w 0x1064231845f0202 0xb444398728822f 0x1a3c45b8291020a 0x10641bb830b0ab6) (w 0x45c20483d702ca 0x117c0808463027a 0x45c43041058832 0x14e208bc41908c6)) (q (w 0x215c318813d92f6 0x1a220cdc68704c6 0xa4634381f7850a 0x120c14a81830336) (w 0xd6c1ae855b0d1e 0x212c1fc88310a6a 0xf5c23181710132 0x156a04cc45f07b2)))) (q (q (q (w 0x271429880990232 0x118c08281170d22 0x1bea04cc4190202 0x10d404c41018546) (w 0x1a4408bc579020b 0x4dc394411982de 0x46408b85790dfe 0x6641638326822f)) (q (w 0x28ca08cc95b0586 0x14d434841998876 0xb1e17882f48337 0x1e7c168c43b0855) (w 0x24f437f42f59212 0x245400c80ba8b4f 0x5bc06a82d101d2 0x45c2f887290d1f))) (q (q (w 0x66c0b785791212 0x46434745f18846 0x45c2f88729127a 0x66c0b785791212) (w 0x3405d41198846 0x23ac09b82f3137a 0x15e4211811900d2 0x25c208cc19b02de)) (q (w 0x242408c87010a6a 0x66c0b781170af2 0x1a411781bc822f 0x414484853d0f3e) (w 0x4662bc816f05a2 0x5bc2bc810505e9 0x2ec270810a826f 0x4dc47582f30472)))))))) (q (q (q (q (q (q (q (w 0xcdc33a85df0656 0x3c00a8019070a 0x5bc16881051212 0x225c05d410b8af2) (w 0x15e447582f3045e 0x166c193413782de 0x4dc0ce820b0586 0x42c0e581d50232)) (q (w 0xb44082800f0032 0x42e0b785791212 0x20c437741198c5a 0x45c34484230d0e) (w 0x12542ac82c3052a 0xd8c1b4834708f2 0x540cc843b0082 0x42c33a81190dba))) (q (q (w 0x36a09bc579020a 0xe14168880102be 0x42c08b81370026 0x12c206dc579020a) (w 0x137443884d90a62 0x155c1cd836300b2 0xd4c1e68579083e 0x36e08580db0c5a)) (q (w 0x4de26484c1003d 0x26620eac0650cc9 0x1854268422f8682 0x25cc2ea42398b66) (w 0x11e620d838485eb 0x11c38a84e90c55 0x3400b81cd00fa 0x1792258c1d90026)))) (q (q (q (w 0x1346009800d002e 0x224a23cc42108f1 0x1c5c2b244dd850e 0x203421944e18a76) (w 0x5c25385e48a7b 0x17922cdc013001a 0x5c009859b10d2 0x1ffa2cdc70b001a)) (q (w 0x3431485eb0f0a 0x1c0a2f8c0170026 0x17c43c286c70f26 0x3400b85eb0c52) (w 0x1b9c11b82950026 0x4c37580b30036 0x27ca2f8c00d002e 0x1a0c48385f1092a))) (q (q (w 0x5c0068625127a 0x108408345f18026 0x23c405d8703020f 0x185612a800d002e) (w 0x93405080a7000d 0x33c30a84d08d1f 0x76418183050896 0x18940e985f10b4e)) (q (w 0x1a0c009800d002e 0xc140ad8702860b 0x169c0ec81d30606 0xe7430c43038d06) (w 0x3400b849b1442 0xc16242817f0026 0x185642d85750e05 0x150424683af108d))))) (q (q (q (q (w 0x1fd4274899f0a3a 0x203638786f905c2 0x2034434c52d0bf5 0x1c6435386150e2a) (w 0xa9415182970542 0x21dc1c386ef052a 0x161c16e862f0ff6 0x137418285390c72)) (q (w 0x4c0068629049a 0x230c4344615802e 0x5c2d8858b034a 0x1c3c37c8013001a) (w 0x69413b827c901b 0x16bc2d285850316 0x23c213bc70f0df2 0xc5c16f81490ffe))) (q (q (w 0x1a3a13ec00d061e 0x2140d28081025a 0x584031806f117a 0x8ac13b863d05b2) (w 0x1be40e9822103be 0x203445a84d106e6 0x28405389370d4e 0x21dc12682dd0c2a)) (q (w 0x18e42ca85870c5e 0x13742cd83050a72 0x169c31485eb0c4a 0x4c00686830be2) (w 0x134438a827d002e 0x29c406809d0bba 0x93416e86150142 0x137429c86390b0e)))) (q (q (q (w 0x17c42d38629060a 0x17ac341859b0c4a 0x216009800d002e 0x1a3c13b8543025d) (w 0x12cc18881a503be 0x1be4170811f1186 0x29c40688b50bba 0x93416e86150142)) (q (w 0x16542c3862f10ee 0x166c18285390c72 0x18a42f5862509ba 0x3434185f10b4e) (w 0x8b2097c0170026 0x161413ec14f0b72 0x22f418881a50d1e 0x1be40ef827705b2))) (q (q (w 0x29c40688b50bba 0x93416e86150142 0x16542c3862f10ee 0x166c18285390c72) (w 0x18a42f5862509ba 0x3434185f10b4e 0x21428080170026 0x90c03181c0862f)) (q (w 0x51c383807f0956 0x1b1c3ff88bf0896 0xc3c16c82df04ee 0x21409785fb062e) (w 0x284053880d116a 0x165443b82dd0c2a 0x18e431785dd0b0e 0x134418183050a72)))))) (q (q (q (q (q (w 0x6040bf837306ee 0x13742cd81d903a6 0x18a412685eb0c4a 0x4c00686830b4e) (w 0x21a2042c5f1002e 0x5c00686250966 0xb84434412f8026 0x51e009800d002e)) (q (w 0x125437380690381 0x524074809d0dde 0x5fc3ff81470622 0x88431284dd0302) (w 0x17c42d38629025e 0x4c00680170bd6 0x48c07741478d06 0x23c04680811376))) (q (q (w 0x74c00983d900ca 0x53c38181238c7a 0x1f9c18886a70292 0x8840a3812d05be) (w 0x17ac31284dd025e 0x3434185a70c52 0x1ffa097c0170026 0x1c0c20280bd12aa)) (q (w 0x434353809d0dce 0x175c2e28857126e 0x189426e812f0baa 0x169c314824d0bd6) (w 0x5c009800d0d06 0x8ac091412f8be2 0x18dc31188150442 0x1c54274849b0a72)))) (q (q (q (w 0x15b42ba83bf0e3a 0x20e421a810508c2 0x17ac26e859b070a 0x108c00b8013001a) (w 0x108c0b289bb02ca 0x49605081248247 0x1c6435381230e05 0x21409782a50546)) (q (w 0x5c2f586250be2 0x2163418013001a 0x1814289811b0175 0x50c1fc83bb00fe) (w 0x3400b843f028a 0x50203fc1d30026 0x46e1fc821d0776 0x1a446b83210379))) (q (q (w 0x5fc13d86e7017a 0x93404286830302 0x189408587028247 0x1a0c009800d002e) (w 0x48c231412f810a 0x1fc35382d708f2 0xa1412a880111ce 0x1a0c0ac800d0ffe)) (q (w 0x18c4363843f010a 0x1aca03fc6390b0e 0x1fc29c8123892a 0x1c0c0978719050a) (w 0x138425885e480ff 0x4c00680170246 0xbbc14280850d06 0x21a4097871900fe))))) (q (q (q (q (w 0x1bfc009800d002e 0x48e177895e80ff 0x5c00685a70c51 0x26ba03fc07f0026) (w 0x1864097c16f0af6 0x1fbc4af8703085a 0x24f431487ff05de 0x3434180850c4a)) (q (w 0x17a20a0c0170026 0x1c5420a8145919e 0x27c403e801b095a 0x1fcc38186e70fb6) (w 0x4c00680170ca2 0x1f629d8683010a 0x5bc0a3c8d70bc9 0x4c00b800d010a))) (q (q (w 0x5640a3417f8d06 0x5040bf8702828f 0x1c6443486eb00fa 0x5c006807f0c4a) (w 0xb0c11b407d8026 0x1fc03e81418dd6 0x10f4232407d810a 0xba44b5407f8ae6)) (q (w 0x60614287f882ff 0x1f438580470bc9 0xd2c2464047810a 0x734023407d891e) (w 0x4c00681d90d06 0x9540a0400d802e 0x11e0af890a802f 0x23b20a0c39508c5)))) (q (q (q (w 0x33c43a41cd87b2 0x766298862a83a7 0x8de24d84e909c1 0xb842fd4277850e) (w 0xb6629a852d0c52 0x267a181c3d90ec9 0xa1c24d83058e2e 0x14d429886290c56)) (q (w 0xc5e29685fb085a 0x161c190c96704f5 0x197c3fa86390a42 0x3419c849b0e2e) (w 0xa1c29685fb062e 0x14d429886290c56 0xbbc31442d985b2 0x1b4a18bc0d50ffe))) (q (q (w 0x14d431482ef028e 0xe041bd82d911fa 0x18b418b800d06ea 0xc5e2e9807c828f) (w 0x18fc3fd895f03b1 0x105429d81470a96 0xb0c16085f70036 0xdec16c88fd052a)) (q (w 0xeee00683750702 0x125424e83a30dd1 0x1fc4316444b8a02 0xb6447e8415100e) (w 0x341ba838106f6 0x6540a2448f8bee 0x19444d487f304d2 0x18ac274895f09c2))))))) (q (q (q (q (q (q (w 0xcdc1c085310896 0x51c006837506f6 0x123c2fb853b0776 0xb6408c88fc828b) (w 0x341ba838106f6 0xdec1ba85a9028a 0x76208cc00d0702 0x148419041458936)) (q (w 0x1fec4cf8565085a 0x14e431c862f0b0e 0x14c4314862b09d2 0x51c00683390a6a) (w 0x14d43144145828a 0x46431d8285028f 0xe044b88869028a 0x466006837506f6))) (q (q (w 0xa7c1588949108d 0x189a0a2c4170822 0x6bc0de41d982de 0xa7e2b68098835f) (w 0x23042c081451225 0x18c43f984c10a76 0x18dc311862f0ff6 0xac6297875a828b)) (q (w 0x2d431242d9850e 0x3443124321815a 0x9940cf437b818e 0x1804462419f832a) (w 0x1ec423b84150556 0x1ecc194844f0676 0x11742ac42658f4e 0x193425f87b10aba)))) (q (q (q (w 0x1ebc274822b120a 0x1e7442882d704ca 0x5b4056866f0c4a 0x1f6c43682930d6a) (w 0x14cc3d48469033e 0x6540c987a706f6 0x1d0c34889a90306 0x1e94143875b0512)) (q (w 0x6ba0cfc5370f66 0x1894428884f060e 0x21b4149816d015a 0x277c034879d06f6) (w 0x1a444d4830b033e 0xa1c3ad82890e86 0x18920cfc2d90f4a 0x18920d7c05b00a2))) (q (q (w 0xb8a132c05500ba 0x462049c4690126 0x6416cc97d001e 0x3f2171c3cd0dba) (w 0xa943244307869e 0x104629089128777 0x13f220bc4950a71 0x7cc016421f843e)) (q (w 0xbe01789f883e7 0x1654323841104c1 0x13044d686070c06 0x75e1a881d68897) (w 0x26341b583cd1111 0xd34007444f868a 0x14c4511445d8cea 0x123e280874308ef))))) (q (q (q (q (w 0x100c1d983950e25 0xddc21080708767 0xdde05880e680e3 0x233a258c2e71149) (w 0x134629d87ef0ffa 0x137606980c90c75 0x16ba27ec0ab0ead 0xb8439d4317862e)) (q (w 0x161c30585c28ab3 0x260c4e487128b37 0x1c4a2d2c105121a 0x119c21a83c907a6) (w 0x8d410c45a788c6 0x77c4d645b98a22 0x25622e1c4c51266 0xed43a445e9892e))) (q (q (w 0x146a2f5c34906a2 0x166c32945b98b72 0x246a2cdc5650cae 0x193a2efc2350bbe) (w 0xf5c51145f1829e 0x181e1e287448c07 0x181e30389830e89 0x180c30ac5310e85)) (q (w 0x26344d446038e8a 0x12fc26084e10e8e 0x1b2c401875905de 0x14b40e984dd0ea6) (w 0x1cec3a7874911ea 0x5143a346278a6a 0x21b43a983a30a72 0xd6c1ae83f70a5a)))) (q (q (q (w 0x1c4c20d86ab0c4e 0x1a1c4d783c50e9e 0x1d1422c845b0e86 0x102c1df874b0e7e) (w 0x181c3a883950766 0x15921cac6150c06 0x1fec1d443a385c2 0x1d0a1d4c4e910ee)) (q (w 0x14d43a043b38a5a 0x1166257871e87ef 0x1d1201cc0391311 0xd4438f86870fbe) (w 0x180e50c874308ee 0x177c28d83951321 0x134c24a86eb0aee 0x181e3a184770c06))) (q (q (w 0x11dc30181150e89 0x263438f46298e86 0x1d0c23b860309a6 0x1d1419781048c57) (w 0x35c31d463d8e86 0xef440081710082 0x117438983690fbe 0x169420f83d70dd6)) (q (w 0xf5c502892b0a22 0x12543a2832f0c7a 0x90c3158607091e 0x180c269871f0466) (w 0x18a43a184770dd6 0x24ac40089828083 0x263426e87450e86 0x177a23bc4d30e86)))))) (q (q (q (q (q (w 0x11dc38f448f8aee 0x14c43ac44778d0e 0xbee06782fa8aef 0x1d142efc10b0d0d) (w 0x1d4a301c73d0e86 0x1d0c2bb86078a5a 0xd24246462988ee 0x1a1c0e986ca8c57)) (q (w 0x1d0231ec7430be2 0xd3421d863d139a 0x1a1c1d987530082 0x11dc3a7822b0e86) (w 0x75422a463d8c06 0xf14400863d09ba 0x11563a18687069a 0x21ac1fa886d0a71))) (q (q (w 0x27941a0865306c6 0x10fc21a86cb0e26 0xf64289816d085a 0x180c020866503aa) (w 0x1d244c187530e9e 0x1d0c23b83b30a62 0x18f60ad88ec83ab 0x18f436583f70be1)) (q (w 0x1d0c1d987530082 0x1d3c0ea822b1306 0x156231ec60308ee 0x15661a483a90a6a) (w 0x1c4c3a084351399 0x188443585390ab2 0xefc1e6850b0c3a 0x1d240ea822b0c7a)))) (q (q (q (w 0x1d0c34384550a62 0x11dc3a786030082 0x1d141d987530c52 0xfe406a868683ab) (w 0x1fdc1d144558e86 0x1cec3a082e108ef 0x2f42e287fb08aa 0x1d0222ac74307f2)) (q (w 0x18bc29c89f501aa 0x1043a183f908aa 0xfdc29c4455885a 0x11542f588770c5e) (w 0x7543a380410e86 0x115629a874287ef 0x15a201dc03b034d 0x1d0417085391012))) (q (q (w 0x1041fb84550e76 0x69e3a185010aee 0x69c1fbc3b30ea5 0x156612885aa834f) (w 0x1d0a0d3c1a70c05 0xdcc3f445778bbe 0xf5c4c1845e8b57 0x69c3a78745065e)) (q (w 0x177c1f987428bbf 0x1172301c743069a 0x1f7c4fa461d8356 0xa5436586fb1352) (w 0x177c2af873d087e 0xdcc26c8577083e 0x16940a486030082 0x1d140d3874f065e))))) (q (q (q (q (w 0x116407e40418e86 0xf5c30181d50082 0x181c3a281a70e9e 0x26843a140418e86) (w 0xe5423141a780aa 0xc2c2fe41d588ca 0x15cc0ea41a7834e 0x10ec389432f887a)) (q (w 0x58403a4459886a 0x2592044c089011a 0x1c2046c2fd0fe6 0x1c60b2800b0162) (w 0x153c28e8039026d 0x16543f988770a96 0x18c4317809f0b0e 0x126c29c86ef0c72))) (q (q (w 0xe61578285049a 0x4de14781eb1451 0x2dc08cc1190c31 0x53c36b4161815e) (w 0xcd418e428f8ce2 0x185c2da81c90666 0x14141c881e309ea 0x252c1d883fd0402)) (q (w 0xc3c29c88c5075a 0x18c432585670aca 0x215c2ca87fb0bae 0xa2429d85450b76) (w 0xff4456431d854a 0x159410085030762 0x18e42ee830f0ace 0x15144a5862f0ff6)))) (w 0x231429d83ad0722 0x80631887f3054a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,14020097521897586565149),(3,51508923629220822947499307583687147524),(6,163),(7,119860593524869),(10,119860593524871),(11,139101174407331),(12,119860593524883),(13,702641815212294172),(15,51177306242105847413077436796690907142),(17,596749970605233053198351302801),(18,314474553079777614694311190581),(20,127557309087877),(22,108313439338637),(23,761199057473577093),(25,108312969494662),(26,5111761501465224958596606862622853),(28,309519165776192828636427362333),(29,32039153918684608174850087),(32,16980017204),(34,113260906135695),(35,9445746393866908999839),(41,13208422760010325221414),(56,8301958157964865118341),(59,389300641935232441916208542080267184160785),(62,108210888628098510292271182),(63,9408852905719489896608),(66,1573027),(68,4219246330294658315468693994274948),(69,139100368904345),(70,126035128867289459990233148),(73,7261894951168312449307894360694816),(76,1153060607929073883),(84,936857587298803845),(92,824244503850426503),(102,1013410532143866004),(108,999917328669073543),(109,9335065929423644672132),(110,963870386419851397),(113,8302034746649542385821),(126,1044960471835836614),(128,314468204448125530483500245021),(129,1031427680908943508),(130,1153060607929049303),(131,1013431975707672733),(133,1139534415212847257),(134,1387141674270367764),(136,3166850113202627106908418604445470220431294481),(138,1139543212245655728),(139,139103321989303),(140,131951194325124),(141,549710363109187388973622886534),(142,11363464596172608782365),(143,11437553318590417379350),(145,115457101809203891151495199),(146,1787965339506745350),(149,626459623562386836869090541713),(151,1085491220154163353),(153,88520953937948),(155,105016045478050),(157,1720506457818873918),(158,1693485416722923576),(160,9445746397715266904224),(162,7646782895129759540974500065067037),(163,968354193227153462),(169,815239503753126021),(171,14020088513049668362285),(176,1080963426908545158),(186,8302030241949530955840),(187,574473699359187614263772512390),(188,125359158239381),(189,1612345298226036774),(190,1612349146651205670),(191,1720444884026351671),(192,1396149973036736534),(196,1315079681447600132),(197,1315106069726666756),(198,1139543211977179296),(199,8560081978854747472005),(204,1153045214430683343),(205,1499288),(206,810742502202318980),(207,14361829433),(211,7121253953303814922292),(212,32040297616812779986280454),(213,9335137996365679403184),(214,12953329694),(215,963854442695893129),(217,1711437685778645052),(218,1035927981531652230),(220,279807395833728110513388732462),(221,277331515939669825596911108140),(228,1769972931565568044),(230,8302025743295558443153),(231,1144019320927789214),(232,1720444884026400827),(233,1013428126947205273),(234,9445746397713320378420),(235,1085494518890553540),(236,9408852909568585900185),(237,126459139391593),(238,102266259734690),(240,2150158270771006118243477641109550),(244,76775681921134051743604901),(246,66800826099900788803485832),(248,12148121748),(249,108312969576589),(251,100065759141941),(255,886458763716739079472035536943),(256,7646782895129353532439450266042421),(257,76472859994752709825937561),(258,11437233557518980341775),(260,9445818439364976648352),(261,9335065917328211706009),(262,128452426897000134244352014),(263,1035927981732978822),(268,1144045712428351662),(270,549707643026093256057979797638),(271,1144046262788145295),(273,11806208971939372064785),(279,1080976623732588649),(280,815235105438089244),(283,4686036006804967112760),(284,307042076882518952194490089516),(286,633898146196650609570183643295),(290,1720444882952609823),(291,1711436585126060123),(306,963863239258685577),(315,38388006967746290789105719),(318,980482363435267818592701521951),(326,130870721258093759498174490),(327,1008893187613794337),(328,100067638968377),(329,92919001432212),(335,1148557008301703387),(344,17114513462),(346,77379554359460933263442077),(347,76472859994746112286384281),(349,1139514621721690274),(354,3121511),(355,14093884496544566468639),(357,1153060604975915181),(359,1139514621251829917),(360,1153045214095073440),(361,9298023808193663434908),(362,14093884498193834369118),(364,8855419053362740609158),(365,4686036001856560807992),(366,93695551342177711003418671),(369,1080987620258488526),(377,9335065917328211648672),(378,1445725307562344510),(379,77380661164108104280064160),(381,968380033428299912),(382,3416421),(383,860288145685758111),(384,13208945174268498190406),(385,1013418780964233361),(386,38387564205356127059689528),(387,8560329707073440440524),(388,1085495067438268552),(395,59485184138906111196473273614839693356),(396,1139543212245418148),(397,141304224686144),(398,93394205601230858849075253),(399,1711437685778251805),(400,963869836328476806),(404,1085491218409136281),(406,9298240004618901233828),(407,77077323003645814023389236),(408,13208949690512576405571),(411,887298196832829572),(412,896305396087570564),(419,125358017388676),(421,179225630400551),(427,1013428127551135879),(428,1035945575865442438),(434,9335137992517052792977),(440,15053020595190753755202),(442,923326993851793540),(443,5903665252851260653701),(444,96718234826099057001693229),(445,963870935840120964),(447,1157564204669861942),(448,986377388634980484),(449,9445746390018014355616),(450,119860593524899),(452,113945870734198511432958029),(455,14020088513049064480837),(457,127557107761288),(458,121510062096436),(462,132506520756388),(464,1035950524204638342),(465,14093884496544365289527),(466,1139536613564719249),(468,124826276857169123924820030),(470,14020088513050138124341),(473,17114234932),(474,13208440776058035019846),(477,309504657153562302308401053728),(488,8560320662487098900613),(495,554659404806723919120503537800),(507,12080627764),(512,126035018123768025208995866),(514,8301796027828255506580),(520,14020088508101865996339),(523,25234841656),(526,1139540462795194525),(531,138553499295900),(533,1153045214564835488),(545,9445746390018550923423),(546,9445881507353287975065),(549,309519165776233357734404456468),(550,9371954918371362455710),(551,623994323909329234521941409925),(552,1139534415749677217),(554,12282396724),(555,7933032305682778628231),(556,8302039254097393516596),(558,981902929958592674),(571,7748648029806748386947044244643862),(572,1013431426018992285),(574,139103792046285),(583,9335137994714264248482),(584,206715770167352),(600,314474552304843223513530892319),(601,11806488200064943972400),(605,869298644079460514),(606,633901471333153050184327495884),(611,309519165997544756919495245870),(615,9445818456955887550617),(616,314474553079768622890031177759),(618,1139543211976663193),(621,307042076661112988414421516332),(622,7932910683750807928884),(624,4686036005155766779960),(625,1135039063399170220),(626,1135037413527748780),(629,108203030288100962167349295),(637,77380144848956864553672879),(638,1013396238090027155),(639,1144045712428294318),(649,1013431976714248337),(657,37782916805584028181168148),(660,1896082519909613618),(670,32040039506528530462162974),(671,1711436584052072507),(675,72846082535909922618753184),(678,1044949476048183449),(680,9335137996365679345840),(684,124826092160020613624684570),(696,141304358510704),(704,113945944521174806136946767),(705,91819959591047),(706,1787965337157812228),(707,3547447),(708,1751958533056086060),(709,1823994134176776196),(710,3318039),(711,284377893859581741964303672503540174671538277199265798),(712,139100368904339),(713,126035128795207673676472340),(714,3547445),(715,1860053722890649650),(716,62870599741582824055120008),(717,2576168110282645202702860428959782),(718,13577375657532225880112),(719,3547421),(720,3547423),(722,633901773564549397697394901044),(723,633898146196772225453028278324),(724,123159933731020),(725,1144037465621373086),(726,126035017979635242799349786),(727,1783483730447679532),(728,14905446628856040955950),(729,1842030525603495980),(730,14499618272979467206722),(732,5192925804921273141655915116216513),(734,716158662482231443),(735,3121461),(736,129359674799147903906914324),(737,111234310058345647269781549),(738,3383607),(740,38387896242220013063675951),(742,945844527621595429099273142382),(743,2271899778577775274351287710793772),(744,15385134050509878386741),(745,3252551),(748,38385793119740276307787796),(750,3547457),(753,9445872500153832145056),(754,92368775725188),(755,14610298737421724516418),(756,13134590746619634556996),(757,886430055233751422241814126644),(759,3416405),(760,38387231988296573209796625),(761,3514709),(762,2109620692288900960889202582781972),(763,1134987379439861884),(765,1143994578694602878),(766,810736453880905780),(767,279807698323500494243930701892),(768,3121509),(770,716156463458975889),(772,309521886228302928163606331430),(773,3449191),(774,3481959),(775,2941239),(776,8892344059559316570269),(777,277332120402588641210264829996),(778,15503622196),(781,12064648055249806393410),(782,5132046386948807724935747007283362),(783,314474553079782137537204191280),(785,3481969),(786,117657543164036),(787,21925089451951897001154121735376789352800005521460),(789,13208765033582005379170),(790,83572682702980),(793,3121529),(794,123155101302916),(797,810728206269186100),(800,11437274089915827929119),(801,3837215534296473141280),(804,160950945671164982053786910752),(807,38387231988296573209804831),(816,1085494518890045575),(821,127004935749767),(822,314474552710676099483480530992),(832,114861087508177387602190381),(838,67),(839,6287710403957619988710060837740550),(845,1031448024155627655),(850,1044960471164297352),(856,1085495068646211720),(862,869296994543542434),(866,93091014604860055328292869),(872,100616052613255),(873,711649014467035166),(878,123709689569415),(882,1153060607526084765),(886,98966516703367),(887,468407350286786580),(888,107598567378292548068548676),(890,302086991293749620346058063892),(891,3837215535396253270048),(893,38387231988298772769931295),(894,968373436425642131),(896,1153045214430617760),(898,1031430430090764457),(900,106113677860892),(902,13577312602188096593959),(904,8560104494653659881605),(905,981897982156111924),(909,38388006927208945736409119),(915,1085491218543353992),(921,981897982156128310),(928,100067638255673),(934,1035947774888738918),(940,8855473082259450224692),(951,34155991619648670170087441),(957,1135037413527691436),(962,3837215534296405893149),(964,99517144924293),(965,9335137994716412084412),(966,1080989267109158966),(968,131956832239721),(969,1013402835562471574),(970,869283249036632085),(971,810733703222796349),(972,9408920465212465315952),(973,9445818456959444811983),(974,1013410532815003801),(975,119860593524904),(976,1044949475913965721),(977,9445872508401712857269),(982,869283249036443676),(989,127008962322565),(994,3568538476257635046128936893850644605269327878),(999,208915598770267),(1003,756690507694350397),(1007,1085491218543354009),(1011,96716463916146683877253149),(1013,1080990366620786742),(1014,1720444885033271358),(1015,14093884498192558907423),(1017,3416445),(1018,14093884496544566927422),(1021,3383679),(1022,3137917),(1023,84122774044702),(1024,123709488226454),(1026,1013397337601654920),(1027,981897982155915292),(1029,3121473),(1031,106113677860894),(1032,689133215487098910),(1033,1153054010859307228),(1034,13577312605488175251504),(1035,7932847631706153353351),(1036,2287643992259098345492),(1037,139104396026052),(1038,1387138925356941332),(1039,118210385723456),(1040,1892504),(1041,1245286),(1042,8892344046363163631756),(1043,1720444885033402462),(1044,1720444885033402430),(1045,122060220317831),(1046,14093884496543291547703),(1047,1148541614467235975),(1048,98966516727829),(1049,126459139850345),(1050,1085495068646228104),(1051,9445818463006959730857),(1052,1139531116677685405),(1053,2629943),(1054,100065759207481),(1055,1153054010859290784),(1056,127005405552775),(1057,3023207),(1058,1013430876397371487),(1059,262470492037476332793191841836),(1060,968383332164452484),(1061,1153060607593291957),(1062,968373436358566035),(1063,8892344046363901894791),(1065,38388006927208945669283871),(1066,9408979012007554154656),(1067,3416373),(1068,9445872508950931939516),(1069,9445872508949925167261),(1070,114362497933417),(1071,855784546259771542),(1072,117658549952576),(1073,88521223381056),(1074,1139543212715417820),(1075,1008892638462648454),(1077,3449209),(1078,87971199107129),(1079,21542797368),(1080,1067480670338154694),(1081,1031423831812808851),(1083,3383655),(1084,77380587593335931865440464),(1085,1153060607928934588),(1086,9445872500154973159629),(1087,1085469776657326242),(1088,1153060607928737949),(1089,1013398437112578076),(1090,72846562326919316090921136),(1091,77380144857964063808397509),(1093,8191345273908451582099),(1094,2287643992258964013076),(1095,14093884498192558989367),(1096,968358042658701342),(1098,1085473624411127944),(1100,4686036001856426573880),(1101,1391681012522254396),(1102,720660063086346385),(1103,87971199107217),(1104,2576175532481275687022846613536806),(1105,93696436785893249061896230),(1106,314474552304843224613311152160),(1107,720662262310830213),(1108,309521885453314471244692078628),(1109,13540387581146570522690),(1111,314473645684251975838515740710),(1112,9445818464106471358633),(1113,38388006967746293204910118),(1114,11363464596172743024676),(1116,314470321470415540720478142508),(1117,11437260579666835972134),(1119,93091014645394101443641389),(1120,1711437685778645084),(1121,11437553318590417379366),(1122,1711437685778513980),(1123,314473645684224953690660061215),(1124,77380587521267338415693977),(1125,8449478080004202184840),(1126,8855464076159572877366),(1127,14020088513050473963612),(1128,160950945671164982053786877972),(1129,93091309770781282659614765),(1130,309521886043632802900539277344),(1131,92919471218838),(1132,38388006967726499579748405),(1133,7708197100478707265419444872773700),(1134,4259940559476217273451354520866345106681593912),(1135,12617949317),(1136,1720444882952634419),(1137,869299192425062449),(1138,8855148793948214386743),(1139,1878069767848763421),(1140,14020088513050473570349),(1141,92919471218836),(1142,8302025743298779676831),(1143,1080990362929848399),(1145,14093884496544566927454),(1146,1013430327111630998),(1147,1607853794636169276),(1148,1157557610485874752),(1149,111225861386506744799698991),(1150,981897982156210240),(1151,115463853326510728799461423),(1152,38387231988296573209796637),(1153,99516540985477),(1156,1153060607928934560),(1157,9445746393866908729503),(1158,9445818456958974943392),(1159,9445746396066401747101),(1160,87971467567237),(1162,87971199107205),(1164,68010157747890537482051728),(1165,1153060609002873020),(1166,1035953270835454006),(1167,9445818464106740195504),(1168,1067447680156934276),(1169,9445872508952140120269),(1170,1153027618216861757),(1172,492749102924242514252317917318),(1173,1139543212245655772),(1174,1711436586065297437),(1175,125906229338245),(1176,93996380822013768234164253),(1177,13577375657532561612848),(1178,96718751334932020552007711),(1179,11363487114170745634845),(1180,1144046262788145329),(1181,1139536611954204808),(1183,1153045214429700129),(1184,9335083925128846000281),(1185,122060220391559),(1186,9297978754048064987190),(1187,107599010140684363347304516),(1190,14020097521898996146236),(1191,968387732626989206),(1192,1711436584052023325),(1193,1720444884831576111),(1195,3984965149814424109112),(1196,13134568226422474448964),(1198,1720444882952659003),(1199,14093884498193834369086),(1200,1720444884026376243),(1201,96718751605150747711701024),(1204,118207567093831),(1205,1720444884026376251),(1206,1013431426018943123),(1207,9445872500154972758173),(1208,119861130412236),(1210,1044962121573073032),(1211,1085494518219407496),(1212,314474552304843223513531080736),(1213,131956831617129),(1214,1080983771162443888),(1215,1044949476047986823),(1216,1044960471164190852),(1218,1013410532143865992),(1219,519972560685230346670207241320874834755615),(1221,68916926115772027462951048),(1223,589385676195812714953657530622648418189318),(1224,1153060609002873052),(1225,1499304),(1226,87971199107207),(1227,87971601784967),(1228,131956697530473),(1229,3837202021298500706326),(1230,87421443252359),(1231,14093884491596093440062),(1233,87971199090823),(1234,131956831748201),(1235,756691059329900678),(1236,1376313),(1237,9445818463007429894320),(1238,13134590746619634556964),(1239,1153054010859307168),(1240,1139543212447015076),(1241,127558718095493),(1242,70126183859670450447646854),(1243,309517049787010571166598676524),(1244,1139543211977195740),(1245,1013430876867518624),(1246,87971199082632),(1247,119860593524888),(1248,1013431976714305681),(1249,1013431976714281105),(1250,1139534415481462938),(1251,11363487116369903132692),(1252,9445818456959310471328),(1253,93089686439286748240650260),(1255,9445818463007429730480),(1256,1044962120297414791),(1257,123709487833223),(1258,8302030248547540246680),(1259,968373436022988947),(1260,27649703992),(1261,1085493419378417797),(1262,37782769078492557694197789),(1264,38387231988298772769923101),(1265,85772108537949),(1266,115457101755155197461012511),(1267,96718751334932021088878623),(1268,96716463925153882997776413),(1269,77380587521268990233346208),(1270,1013402285940146206),(1271,6161955648646058254365),(1275,129757741490345),(1276,761196308224704645),(1277,1139536612692500544),(1278,633897843965317323446612262942),(1279,2150098845719558045365482201071620),(1280,1153060608197370013),(1281,307042076661112990063823175724),(1283,11363487114170879877149),(1284,9445746396612265189471),(1285,2576098772038480030582613547024404),(1286,1153045213557809305),(1287,819740897712709653),(1288,1035913683047718933),(1289,633901773084934039686385827993),(1290,1144014372185055295),(1291,1144040764491153513),(1293,2150098845719558045365482402496518),(1294,126459139260521),(1295,1153060607593242805),(1297,1080990366486569012),(1298,11437661439067005837365),(1299,876598),(1301,11363464597822077575188),(1302,38387564029689350561570836),(1303,626470506219336873336548696226),(1304,1035953271506542656),(1306,9445818456957498237081),(1307,1080990367291875392),(1308,1080989267780247616),(1309,14093884496543895527471),(1310,111225861386506744732590125),(1311,132505782591621),(1312,25569329208),(1313,114855037223830736656498795),(1314,21104030014080092151882122247295901716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720434,get4 s2720434 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720434 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcdc08c84a306cd 0xf3c1b543338672 0xb0c48d8a12866b 0x22aa27ac575146a) (w 0x22642a488dd0722 0x14ec2a583fd0a76 0x18c43f986390bba 0xec429c862f0ff6)) (q (w 0x11fa281c4e105b6 0x78c2a4455f8952 0x23122bbc2a9061e 0xb84155830f1016) (w 0x180e12688c68bbf 0xa7a1bdc0d506f5 0xbe442f429f886e 0x5e00b820285f3))) (q (q (w 0x28d2101c00d1281 0x5bc03f46078af6 0x5760ae81cc80ff 0x8e2012c8d90049) (w 0x12dc30941cd896a 0x8f62bd823c8473 0x113a100c2890401 0x12740a2444f80c2)) (q (w 0x4460a58110828b 0x2020a5c68d0d1d 0x20604780870426 0x1ecc3ad84b30ee1) (w 0xcce3dd83328427 0x184e36d84990db1 0x185e3e984990f91 0x1f4a199c66b0665)))) (q (q (q (w 0x290a30cc7e10936 0x4cc2304629896a 0x4bc201883e8c7b 0x221c25e464782de) (w 0x6cc0f288b4897b 0x1fcc31c8595055a 0x72c169464d8c62 0xb4e29d88ce8397)) (q (w 0x26ca104c57b0411 0x34c31a465f893e 0x10f442a46758192 0x1fec09d85148d1f) (w 0x23542ea8495097e 0x4ee29d83110dee 0x50621f81411215 0x2702353c3d50e99))) (q (q (w 0x59c3d48423086a 0x1a9e1e586a68d67 0x20429c80d310d9 0x1a5c310806510d6) (w 0x17b411383c30a1a 0x23bc2da88470372 0x159c2b4854109de 0x20c3e6878f12ba)) (q (w 0x1f5436d82e70fa2 0x1d2405986968103 0x14e44d482890256 0x1e44040865310d6) (w 0x15e43bb83a50f86 0x10fc3a6838700de 0x1184233842d0876 0xd9434786b30d4e))))) (q (q (q (q (w 0x1ea40b384230e16 0x2060b2869680df 0x28bc0ed412b8bc6 0xb9c37b84950f22) (w 0xaf43bb8289029e 0x1f5409582950592 0x1c2c21f843d0db6 0x1d243d4806f0ce6)) (q (w 0x118a095c8811402 0x206211812b0102 0x41404081990e99 0x1012040c7a90846) (w 0x1d240c080b1017a 0x1a6c10185c50702 0xc543c889a50baa 0x14d43b082870c9e))) (q (q (w 0x15d43e8822b0e16 0x53c2b687d505ce 0x1bc33985790eee 0x1d343d489c501f6) (w 0x1a5c0b28461078a 0x1d32095c0810846 0x55441c8461078a 0x1ea4211812b0db6)) (q (w 0x10ec21a874c8257 0x1d22095c7a90256 0x1e82045c2890116 0x12543c889a50682) (w 0x53c34b808b0c9e 0x1ea4229843f0db6 0x1f44115856d0faa 0x2042bc87770aea)))) (q (q (q (w 0x1be095806f0ce6 0x4ac34b8165020d 0x32404d406f80de 0x11741a9833901f6) (w 0x9ec492825c8103 0x17c1bb408b849a 0xd841cc80fc8257 0x80e1c186b08373)) (q (w 0x102215ec10708b9 0x6fa07cc0f90836 0xb260ca87050d7a 0x6f40f584af0495) (w 0x64c13381cb0e22 0x9fa0e5c30b016a 0x99c0d082951262 0x1b0405a81930396))) (q (q (w 0x1dfc3b482df050e 0x2f43d880d50e6e 0x5bc0ad86e102da 0x72e05a80ef02ca) (w 0x71a0c7c061031d 0xa5437b41eb832e 0xd041e783608497 0x34c06485f686ef)) (q (w 0xe1e0a486428707 0x1dfc17382870edd 0x5b40b787e50cf2 0x4fc3df86e1105e) (w 0x12bc0db87e1102e 0x52403481950d4a 0x14d43b483f911ae 0xe0c05685f706a6)))))) (q (q (q (q (q (w 0x9a409fc0b50f62 0x99c0c98382836f 0x6de3d881b70526 0xa4c1c181cb0f7d) (w 0x1dfa0e5c0690f62 0x1b043df816f0f0a 0x14d43b488d70166 0x6dc14a80b50706)) (q (w 0x56c3df41b78f62 0x235c30c81b70dc2 0x6de3d880b50706 0x19ac0db87270f7d) (w 0x2b42fb835300d2 0x1a920dbc7b1016a 0x6dc0ca813f092a 0x2d405685f706a6))) (q (q (w 0x4fe0e587b100d2 0x1cda0dbc0d31329 0x74418b413f827e 0x126423489568397) (w 0xb2c108824884cf 0xb0c2bc820b064e 0x134200bc01709ea 0x232c3d38179108a)) (q (w 0x1ecc1df86ff0e52 0xa4e254898a82f3 0x5e43d7857b107e 0xd8c00b87b1082a) (w 0x1ffc025875b06d2 0x1e9443080ed0da2 0x2cc35a8771077e 0x2b405a862500ae)))) (q (q (q (w 0x5e61aa897e802f 0x24444de804b0231 0x10542ef431781da 0xe9620a89788707) (w 0xf0e1a980651251 0x1d421e7c0ab0c75 0xca40ce44058082 0xe741a089db03d2)) (q (w 0xc0425e419d8952 0x1840f541e98692 0x7e60fc892083d7 0x15bc3a1843d03a9) (w 0x1e5c1d243018e8a 0x1d0439d840508a7 0x1cf41d9875308aa 0x1d140b286ab0292))) (q (q (w 0x1cec3a08452880b 0x1aac1d9875308aa 0x7e427f851488a7 0x1254073802b12ee) (w 0x1d0c44c81d3019e 0x18c1218599082a 0x1b2c33283dd104a 0x1e5c229814d02a2)) (q (w 0x1d4c22a87410e8a 0x1692015c6ab0766 0x18e3a287430aea 0x106c22c82bd0fbd) (w 0xac3a286eb0842 0xf3a0fcc0630ea2 0xfd41a980e70256 0xf5c3ef806908c2))))) (q (q (q (q (w 0x1d44015874503f2 0x1cf4202874300c6 0xfc0da402b8e3e 0xae015868683f3) (w 0xb6c24a81d70b71 0xe6436582ef0767 0x116421f8395073e 0x1cec3a185a7121a)) (q (w 0x15ec0ea842d08aa 0xc043a980630ea2 0x1d14015830b0bfa 0x181c4d440638d0e) (w 0x1d14015868700c6 0x3a44fc84dc8057 0xa1c14885fd1352 0x21b2031c4550e76))) (q (q (w 0xa1c14885fd09ba 0x7563a184550e76 0x1d1c16982c50bd5 0x1d3c1b58363095a) (w 0xc44d4805d0056 0x75405886ab082a 0xa44085875100c6 0x1cec143873d0e8a)) (q (w 0x189a162c74308aa 0xf144da871306ba 0xb141df8531079a 0xbc35584150a6e) (w 0x18c0ea805d0162 0xac3a1810b0ea2 0x1d144d481a70bfa 0xa4439d82870e7a)))) (q (q (q (w 0xcbc3a1402f88aa 0x17f439e802f0ea6 0x115439d8291050e 0x53c3b7402f8e8a) (w 0x1e4c38f406385be 0x1d0c34386cb019e 0x1043a884e105de 0xbc3a284550e76)) (q (w 0x185451183f70eb2 0x2b4135402b8056 0x5c30f87a6805f 0x181c11f88cb0f5e) (w 0x1bfc29c89a900ae 0x2b405a86250616 0x158405986b5082a 0x1b741b440418442))) (q (q (w 0xfec1aa849f00ae 0x13bc27484c70f52 0x7b20d3c78309da 0x6bc07685130086) (w 0x142c21683bf002e 0x5143d381a70ac6 0x189418587830f56 0x14ec2b080ad016a)) (q (w 0x18bc3fd822102de 0x1fcc46086370c46 0x1ad420a80410c62 0x10b409740178166) (w 0x151c36a875b0fde 0x10e0b786ff047a 0x10c4a880170f5d 0x18c431787f30ff6))))))) (q (q (q (q (q (q (w 0x2cc35a84150082 0x69c14a85cc802f 0x1fcc3d388c10a96 0x1e0c3d58631028a) (w 0x10629d841502de 0x1ffc3ad81230f51 0x26a443686d11082 0x1fcc4a841238a72)) (q (w 0x5c09186310082 0x5bc05680b50c4a 0x5e05986b5082a 0x1ea43d381b10591) (w 0x125424d849d0e52 0x27dc4d440418dfe 0xb4c29c84bf0f4e 0x194c3f9886b1182))) (q (q (w 0x1ad420a80170ca2 0x2d431280410166 0x6bc0434017815a 0x1d412483cb00f6) (w 0x107c20c821112e2 0x156c17983270596 0x4fc16185790416 0x18940598501002e)) (q (w 0x5e0b780ad016a 0x152c14a82090e51 0x14ec02186510fe6 0x1ebc27a813f082a) (w 0x5bc05986b5002e 0x1062ba8878802f 0x145a021c48f0229 0x13e41e4856b026e)))) (q (q (q (w 0x106420f89710882 0x1bfc49584d31236 0x294157810c80eb 0x21e25d802a80f7) (w 0x25c2086c3af0919 0xaa091c419083e 0xe341c7412f8586 0x10dc2208970826f)) (q (w 0x94417485ac834f 0x15d443e41af8a86 0x1e64215897c83ab 0x82610b81b483db) (w 0x83207cc43901f1 0x81427981a303fe 0x23940c0420585da 0x226a105c0bd019e))) (q (q (w 0x106c35f807b055e 0x105444d420d8816 0x1ee03d8211855e 0x11841af83170d7e) (w 0x1f840b78435041a 0x14ec03d420d8216 0x1b7c4d28852842f 0xc5c216843f00d2)) (q (w 0x117410b86bf020e 0x14b43f1853b041a 0x3408583510fc2 0x8363d787bd02de) (w 0x85c08c89110d7d 0x1f8406980c90fc6 0x1ebc08588f50a5a 0x14e211fc69d02de))))) (q (q (q (q (w 0x3c31783c510ba 0x82c08c85c500e2 0x74c14280d30192 0x1534117836080e3) (w 0x10b41e68853092a 0x1c440083f912fa 0x1f8c29d807b0d7e 0x1c60e986df0fc2)) (q (w 0x15c403f83cd03d9 0x5bc3d7810b00e2 0x1ef434e820d047e 0x1bf40db811880e3) (w 0x5bc3d7807f9206 0x1ef4038869d0056 0x7b603488ca80e3 0x1eba105c4ad089d))) (q (q (w 0x1c603887670a6a 0x2302106ca410365 0x14cc0bb422f9482 0xdcc00484af00c2) (w 0x14d41eb87290686 0x1194201846682ef 0x63c0f584e4847f 0x45c12084af106e)) (q (w 0x14d40bb87290af6 0x10a441f417780e2 0x45c0b786110c8e 0x63e37f86910af6) (w 0xfe01f803d0501 0x63e29a818f00e1 0x12401e88950e51 0xdd4063869083d7)))) (q (q (q (w 0x8620f5c6ff03d6 0x14cc17c88b10a5e 0x1ca41b9857b0482 0x5dc0c7853503d6) (w 0x794131417780e2 0x211a0c7c2ad0366 0x1a7a0f2c2eb05e2 0xf5423341eb827e)) (q (w 0x98e21f896e8493 0xa06210841b001d 0x119a101c3d70405 0x236a148c23f13aa) (w 0xb0e26082fd0fe6 0x165c130846f0a45 0x152c325863f0b2a 0x98620a80a5055e))) (q (q (w 0x52a162c2e11489 0x230c12f814b806e 0xb842c38595023e 0x9e2164c283049a) (w 0x52e126827b0296 0x96c12f80c11435 0x161c2ca82c9023e 0xa0c12682710006)) (q (w 0xba630082d28597 0xaa179c0cf129d 0x25b419c426b84d6 0x1f5c39b42f98502) (w 0x1ad218bc7230603 0xb62193c7710556 0x25b420d82d9802a 0x6416c432f8842)))))) (q (q (q (q (q (w 0x9260b3824885b3 0xb62162c2a50589 0x9242318701086e 0xab446985488493) (w 0xd46157892c8687 0x153a1afc7fd1299 0x1fcc046825d07de 0x85427f408d90ae)) (q (w 0xd861158934842b 0x13043f984110119 0x93417088d0811b 0xb06160802a86eb) (w 0xb4a1c6c497128d 0x14b4394438f8ffa 0xcfc0c385f4872b 0xcfe46f802a830f))) (q (q (w 0x1a121cac3950e71 0xe641d943cb82de 0x10b43cf8737073e 0x119411f846713d6) (w 0x1b2417785611352 0x1ca42bd83d7008e 0x14040bb8721072a 0xf2c486423f8796)) (q (w 0x8fe394857b047e 0xd34179439f8e56 0xece1a6845685e7 0xf2e1cf85311349) (w 0x18bc2c387fb08ed 0x14e21e7c2e10c72 0x25e21eac9a903b6 0xbe4354831702a2)))) (q (q (q (w 0x1c8c37389a90816 0xc5c1d243dd8a8a 0x151439189a90d52 0xfbe05580e8874b) (w 0xe9606484fd0749 0x5240a788ed0d91 0x200439183dd074a 0x1944de43a58192)) (q (w 0x854020406582da 0x15841d28737022a 0x1794032866307ae 0x1961cf89db0d36) (w 0x1941bb88f50f3d 0x276c2f280c91002 0x1a1439587290d36 0x26a429c8495134a))) (q (q (w 0x107c4e4406587aa 0x75208ac90d0f3e 0x2cc01541d587a6 0x13bc4a9850a8167) (w 0x224419c83f8842b 0xdde00a800f0032 0xaa134c2690055 0xacc015426d84da)) (q (w 0xafe15f802a8567 0xaa137c26f0055 0x95405d40b7816e 0x2be057802a8177) (w 0xaa056c0ad0055 0x64c01540b5816a 0xae615c802a8327 0xaa0cac1950055))))) (q (q (q (q (w 0x7c401542cd859a 0xaee15d802a83e3 0xaa1d2c9030055 0x1e2401543d3909a) (w 0xf763d1802a87ab 0xaa1fac8810055 0x212c01541038206 0x100e4eb802a87ef)) (q (w 0xaa202c8730055 0x1bf401544118dca 0x54e0a9802a8857 0xaa21bc2550dd9) (w 0x232c015444f925e 0x115612a883088a7 0xaa118c2310055 0x27ec01542f785ee))) (q (q (w 0x11662c8802a88af 0xaa231c93b0055 0x8f4015446f943e 0x11de12a8628847b) (w 0x6720b0c1610055 0x4fc015419d84aa 0x1fe03f802a827f 0xaa00bc0170055)) (q (w 0xc8401541eb83d6 0xbe017802a84ab 0x472015c1ed0055 0x23ac394411d849a) (w 0x1a440b7801703db 0x15cc17b8728802f 0x5bc37f80170f66 0x1a439440178d22)))) (q (q (q (w 0x1d6c377849506d6 0x1ad415780a50a5e 0x1ec4233832f0732 0x11040d38909079a) (w 0x15cc00b869102de 0x126c29587a885ef 0xabc052875b0dde 0x48c35a87b10a5e)) (q (w 0x76423283c5065e 0x5bc3d7857305ee 0x19ba0ecc0170d22 0xc0c21882f10222) (w 0xd6401888f312be 0x14cc1bd86d50f52 0x1ca447588d70f3a 0x18fc368859f0ff6))) (q (q (w 0x1ec2a5875b0c96 0x1eac20a82af014a 0x44629d816f0f06 0x1b441bd83ef0c49) (w 0x1892178c16f1222 0x3a407680ab00ae 0x2ac0f642f79222 0x1a440b789110c4a)) (q (w 0x20fc14983688607 0xa4e0b783d70af6 0x60c31784170385 0xbbc0c0888d0b8a) (w 0xa4c0ec87290f66 0x12c04e80b3050a 0xc0c4d18583007a 0x1d6c17b80bd0ffe)))))))) (q (q (q (q (q (q (q (w 0x1a440b7891105e2 0x12e21b89a2807b 0x16543d885790115 0x1bbc31c82af0b0e) (w 0x82a045c2850a72 0x127439487a7056e 0x1bfc13880dd0116 0x22e05e87af02de)) (q (w 0xd8c230834f0741 0xdcc1be83c50852 0x1d6c08b87b10222 0x25431280310116) (w 0x12c35a80a501c2 0x7643d981ed007a 0x1a440b787af002e 0x5c46b8728802f))) (q (q (w 0x8fa00bc69102de 0x5c34880318c0e 0x11a4274807c802f 0x10c421781e4807b) (w 0x26dc175853c8097 0x37604e825c8117 0x91c145895303c1 0x1fcc10685810a12)) (q (w 0x138431b86230c62 0xe2431787fb104e 0x1e92070c53b0a72 0xf141714111802e) (w 0x211c19e82c283b3 0x13043f987cf136e 0x79615c826e83c3 0xa0c46a84710775)))) (q (q (q (w 0xa9429d82e1049a 0x82e26080e083db 0x8fe29c85930c61 0x20da123c53b130d) (w 0xe32149c57b0482 0x1d7c3b3876905d2 0x1c43be42b78ed6 0x106420f845c8573)) (q (w 0xb8e097826a8587 0xba63d885350ed1 0x1e94178c5350eb9 0x242404c82d885ef) (w 0x42c344409985a2 0xba417b8017022e 0x1d5429a877085b3 0xb6617282ed05b2))) (q (q (w 0x23f20a9c16d02a5 0xba6379845d0612 0xdaa17bc28306e9 0x257a181c4a9147e) (w 0x1834029432186be 0x230c27485cb0b36 0x20ec320432f85c2 0x102c49f43598fce)) (q (w 0xb34059826a86bf 0xdf605980ee86eb 0x118c05983270f61 0xa54081840504ca) (w 0x1e92081c30b0e52 0x99405a87ff100a 0x654136812d080a 0x39405986b48733))))) (q (q (q (q (w 0x1eba1d0c149029a 0x1ea412a849b109e 0x190c3d2833301d6 0x654081819f0dfe) (w 0x9941cc86d50742 0xb7c1584333880a 0x125437d86f70f66 0xe841998221038e)) (q (w 0x9940ca8103033e 0xcce1cc86d5080a 0xc3a1d0c25504d9 0x125416f83ef90de) (w 0x6f40e1875b0442 0xccc1d0804901a2 0x101413283990daa 0x1ca4081819f032a))) (q (q (w 0x40e08887708093 0x57c11e40498092 0x6f61cb84e282bf 0xaea11ec49f13a1) (w 0x1242132c55309f6 0xb54329886b1352 0xe6608586848667 0x101639483a18e56)) (q (w 0x15a420bc5351429 0x26a4248862f0ff6 0x28aa214c4e90ac2 0x79c1874437852e) (w 0x1c8a113c2270a12 0x1cdc39484050852 0x14d4390430f8666 0x194c43580650667)))) (q (q (q (w 0x1ca420b87290fda 0x219439544418ac2 0x1214220873709a6 0x1c8a220c30f0e6a) (w 0x1cd4220848d873e 0x14b439c430f861e 0xc3e394830f0883 0xe6629d83990e6d)) (q (w 0x1b220efc1df1169 0x14c4394448f83a6 0xc3e187872f0923 0x13a410a870d00a5) (w 0x188c31787fb10ee 0x59434242158c6e 0x10b41eb84610977 0x12f620a86a90e56))) (q (q (w 0x55408380f90f3d 0x10b41d384310d92 0xb1c0454107861e 0x257c26481070a7a) (w 0x12f439a84e901c2 0xff420a872b0d52 0xc3c39287310826 0x26a429c862f0ff6)) (q (w 0x22e29d85310e5e 0xc8a083c2ed0665 0x23b41df850b0442 0x18dc311872313da) (w 0x1cac16b89a90a72 0xdc2163c4170d92 0xb1c176c42f0862 0x257c14581070b66)))))) (q (q (q (q (q (w 0x1c9439884e90712 0xa5431787fb0ac2 0x230429d854b03ce 0x26a429c86310fe6) (w 0x198c11085f0820f 0xf5c27389c30a2a 0x26a4173872b09c2 0xa2e1cf8723085a)) (q (w 0xb1e1b785f90865 0x1cc40dd81c906da 0x1cd41cf87230a7e 0xa2c51d86310fe6) (w 0x12a41cf8723062e 0x79c25f81070e6a 0x14ec045854b1182 0x1fcc187846b0a8a))) (q (q (w 0x14e431787fb0c62 0x22e298872f1352 0x22c39b878b0e55 0x17841a58052820f) (w 0xeac0e485650752 0x141c47d8a3d061a 0x7442ae84bf1266 0x18bc3fd88770e62)) (q (w 0x26a429c86370c46 0x6ee39a84e9052a 0x72428e85e100f9 0x14a0f3c96b0aca) (w 0x1cda0fec95303fa 0x41c0dd87230742 0x14c4397830f052a 0x732083c08b0e6e)))) (q (q (q (w 0xcca0ddc1c9058e 0xa2e31787fb02fe 0x1cac163c9ed11d9 0xa2c0dd8507077e) (w 0x13a436486370c46 0x105c39889a90a72 0x21dc2b0873103ce 0x26a429c862f0ff6)) (q (w 0xa2c0e641bb89d2 0x6ec1b683ab0a0e 0x26a429c86370c46 0xb1c36441bb89d2) (w 0x1cac4768387039b 0x1b240f18815077e 0x14e431b862309d2 0x73439541e39352))) (q (q (w 0x78c2838a3d077e 0x26a429c86370c46 0xb642b241cd89d2 0x24cc1c584db07fe) (w 0x6ec10a81fd0756 0x21dc39284e9039a 0x18dc311862f0ff6 0x1caa0ddc9a90a72)) (q (w 0x41c0dd87351372 0x1cbc187842d08d6 0x41e04587370a62 0x79c10a8a0311f5) (w 0x18e42ee82e7044e 0x188c31787fb10ee 0x1c820ddc4e90c6e 0xe6408b856505de))))) (q (q (q (q (w 0x1cd427481bb0e46 0x10bc218872b1372 0x1fec0458737020e 0x26a439885390c5e) (w 0xc3c216846b0e4a 0xc5a045c5310e5e 0x12ec35441078976 0x52408388a5082a)) (q (w 0x26e41eb873708c2 0x10b44d482e70e56 0x1c8c29889a5061e 0x1a12083c08b0796) (w 0x1cac1eb88ed02b6 0x22c4d281070d92 0x22e39484410a62 0x41e05282a305ed))) (q (q (w 0xde45d80370301 0x22c210841b0f3d 0x18cc03241bb8e56 0x14c4045840b118a) (w 0x1cdc39484410e52 0x1964c98721062e 0x3242f283450151 0x1e7c054c3c51002)) (q (w 0x1b9c20f84190586 0x1cac342869b0116 0x239c31841cd8e52 0x5bc1e5807f0a72) (w 0x26a43548065073e 0x1cdc342872b0e52 0x11740544065839a 0x194210841b0376)))) (q (q (q (w 0x1cac39486850d36 0x1792032c6e70116 0x3a40b280c91222 0x5940db8165134e) (w 0x2662045c6850e56 0x41408a40a980ca 0x22e0458728822b 0x149c28f8211126d)) (q (w 0x6ee2e085f307e2 0x414400887b0f3d 0x37c13541cd8e52 0x1bec0808295039a) (w 0x52404586a91352 0x1ca408288c90d92 0x19429881da81bf 0x37c08a41cd8e52))) (q (q (w 0x1a140e6839f0e46 0xc5c18f40df8e52 0x18c43f980df0e6e 0x1aa44d481cd0a72) (w 0x1ca4220839f0116 0x73444c40df8e56 0x1cdc1808739082a 0x1aa44d485750ade)) (q (w 0x1cac24680df0116 0x13a41d781ca81bf 0x10a42e18093076a 0x1cb44d4873108d2) (w 0x2a439a872900ca 0xbf431c85dd01be 0x18bc3fd88770c62 0x123a08ac6370c46))))))) (q (q (q (q (q (q (w 0xed408a8349029a 0x18bc43b84910e5e 0x19439689a90a72 0x1cd4394808b0d52) (w 0x1a1439580df0152 0x1cda08ac7290882 0x26a429c8145080a 0x1c94032872d0152)) (q (w 0x45439183950e62 0x22c35480df0e6a 0x22e20f885880cb 0x1eca054c52d002d) (w 0x2a406fc6a10216 0x21ac0fb813c822b 0x121413885690ca6 0x25ec4cd413d89d2))) (q (q (w 0xfe405e827103ee 0x4f4216845f0586 0xc2c15c84850d06 0x764023867f05de) (w 0x42c08a8579020a 0x107c1fb4047802e 0x4140858801137e 0x25406d41158af2)) (q (w 0x4bc08a833f04d6 0x21c2023c017008e 0x12bc14982410c3a 0x10c1eb8579020a) (w 0x42c341804700ca 0x14c434b4043802e 0x5c0858043008f 0x2560e783248087)))) (q (q (q (w 0x1f1206dc19304dd 0xa1c1388003049a 0x1a2c29a883c822b 0x14c3fa412f8d22) (w 0x14e27488770ff6 0x19209ec19100c9 0xa9404641918956 0x72e1708200811b)) (q (w 0x1bfc2aa82650245 0x10c08b875a839b 0x76e2b68556839f 0x4e20ddc0a50375) (w 0x119203cc43100f2 0x1bec24a8041077a 0x1ecc0e78771033e 0xf2414a857500ea))) (q (q (w 0x110c36a41398246 0x15d409183c90272 0x1b5209cc5751322 0x1ad40a68691141a) (w 0x4e449584230246 0x4e62ba81cf0ee2 0x23420f1c15b0d21 0x1fec27380a512c2)) (q (w 0x12542ea8041039a 0x1b5437d82e713ce 0x48422d86b503c6 0x1ecc0e78771033e) (w 0x52414a857500ea 0x246c2ba89910272 0x135435a40418aea 0x8840cf89010d22))))) (q (q (q (q (w 0x1ea2090c1cf0ee2 0x48424a8499060e 0xf241b980410f4e 0x146427b87a88243) (w 0x19209cc4950932 0x13dc28c81cd894a 0x78e2ba83c90242 0x186a0fec4af00c9)) (q (w 0x99c2a0807d067a 0x146c27384bf0aca 0x1ea423481fd0a32 0x18bc43b87fb03c6) (w 0xb9c09081390a72 0x67c2ba87830f56 0x1043d381cf0ee2 0x1a4203ec3c9074e))) (q (q (w 0x15d428883b90fbe 0x1a42090c4af0792 0x12fc239833b0652 0x14e431882fd0242) (w 0x1dc40cf80410f4e 0x228c3ad4121839e 0x124c3d985330342 0x1ea4295834f09ee)) (q (w 0x12bc090852508d2 0x1e9c29c86390b0e 0x73c3b8819f0082 0x1f9c15887b28243) (w 0x1ad40cf82a313ce 0x56c36a814909aa 0x1ea424c85388273 0x279c14a826a83c7)))) (q (q (q (w 0x4e429587b304aa 0x175c0a4815b0daa 0x1e9c31881e30cc2 0x48a09cc19f0082) (w 0x20fc48480fd076e 0xf5c2518139135e 0x1e9c31881e30aea 0x76a09cc19f0082)) (q (w 0xa7c091897109b2 0x1264090806483b7 0x1e9c0ed852b0f52 0x1f436a40418082) (w 0x1043d98575141a 0x21fc49b846e80fb 0x23842b484e70a32 0x175424a87290ff6))) (q (q (w 0x67c37f89e70df6 0x135435a813910ae 0x15d422f842d0292 0x56c36a82e707ae) (w 0x10602087b3031a 0x48c02082950ab5 0x9b2020c07d0aea 0x64c032407d816a)) (q (w 0x1f0203ec07d0243 0x71c03241238a5a 0x36e06d80648273 0x4642bd84cf00c9) (w 0x18d20c9c16f0856 0x44403e81930856 0x1ac2ac8846838f 0x167c03c811300da)))))) (q (q (q (q (q (w 0x152c325863f0b42 0x14b43e0853b05de 0x7ec29a83fb0eba 0xa5415980870212) (w 0x52407887b90e06 0x1c24338841504d6 0x218c0ac880f02d6 0x100c185868d038e)) (q (w 0x18d405682e3027e 0x1ae03e81110326 0x211a02ac05500c9 0x192036c431085e) (w 0x1fcc16987b50056 0xfe421682d50ca2 0x1054069801306a6 0x6c4032402b8e12))) (q (q (w 0x1f629887b680f3 0x12bc4c0402b8056 0x4c02b806508a6 0xd4c01587bd0012) (w 0xd1c1d983de8027 0x15c1a9800908c6 0xd4c1fc85ab00ca 0x34c2b08013027e)) (q (w 0xd8a009c16b02b2 0x48a015c39b072e 0x4e088806b0026 0x6da043c19500c9) (w 0x4e03581110026 0x3c62bd82350655 0x34c009816f1329 0x9b2009c11100d6)))) (q (q (q (w 0x2d406d406b815a 0x3bc013811881b7 0x14ec1a841099346 0x44e0e180648223) (w 0xd9a091c89500c9 0x126c03e413f83fa 0x112422385a882b3 0xa94141831082d7)) (q (w 0x6561d882388327 0x6c629088e10746 0x70e0a8814d0cb9 0x71e33e814d0cfd) (w 0x2b400d814d0da5 0x16c32e41db816a 0x78e35186d302a2 0x53c00d805b0cb5))) (q (q (w 0x3bc06381e3029a 0x6e0a480e91346 0x14d402881c30d69 0x6c0ed80b901da) (w 0x524368401b8292 0x2b40a3825480a3 0x1440668271016a 0x2cc066401b8036)) (q (w 0x7c417f40518036 0x2cc074403f807e 0x1b5205cc1490036 0xdec02d866f029e) (w 0x3bc02880b901aa 0x6e0a4801b0166 0x18d405a83d50e55 0x14600d80d1018e))))) (q (q (q (q (w 0x2d4072802704d9 0x18d2013c0510292 0x2cc072803f0b7a 0x1814338403f810a) (w 0x9c01f86b702a2 0x6c185814900a2 0x2b44ce863480b7 0x1adc0a8867100b6)) (q (w 0xc2c0a486d7007e 0x9e01380510036 0xa3c35b80b31139 0x144013812d029a) (w 0x14d434881490036 0x9e2ba808a8037 0x19201fc00d066d 0xf5c0ec40518382))) (q (q (w 0x21621e81a680b7 0x5aa045c44901b1 0x1e5400940b9887e 0x33625c8476818f) (w 0x281a06cc47905f1 0xa1432640e58506 0x1d62b68074828f 0x272a0b5c3450605)) (q (w 0x26bc04c41a78512 0x70625a85ce8133 0xdda031c28700c5 0x59c12441c3870a) (w 0x61e053818683b3 0xcba080c14d0201 0x53c1b041db8506 0x7c6141835883c7)))) (q (q (q (w 0x6ea01ec4970079 0x8ec03241bb855e 0x84612080648403 0x19210ac4a100c9) (w 0x129c0324227895a 0x8e61218064846b 0x192119c23300c9 0x1a4032406780ce)) (q (w 0x17602e806480d3 0x19202cc05900c9 0x1840324197832e 0x6fe0df806480c3) (w 0xd9a032c1c500c9 0x4640fe862d00d2 0x4fa01fc03f0672 0xbbc0c0411980d2))) (q (q (w 0xfe006803e827f 0x9fc12882070361 0xb841d1815704f6 0x4f402841b18a76) (w 0x8e40b941c58402 0x81e1eb897482e7 0x50a0dec50f0379 0x77211dc0ff0872)) (q (w 0x62a0eec2010466 0x162406185a30002 0x16c414b82a10b1a 0x9ec0d2825d04be) (w 0x93414182790296 0x271a000c5950b0e 0x1a407340c3854a 0x65c1a280348317))))))))) (q (q (q (q (q (q (q (q (w 0x1a40fe8368806b 0x1ec410687b28403 0x3b4068803e8483 0x15401f40d1937a) (w 0x147431583f88487 0xc142b280bd085a 0x18e42c382ef0302 0x14e431787fb10ee)) (q (w 0xa24081418189d2 0x97e15083788493 0x1d72132c1170d11 0x4fe05e80d5027e) (w 0x1d742e2828513b1 0x46206ac0d5027e 0x158409685ab068e 0xa541478648827f))) (q (q (w 0x26442ae81830636 0x4a2136c4d31362 0x7c061829510c6 0xf8c1a1807307d2) (w 0x17442ca87f3038a 0x195c32881a1034a 0x1fb430184870d6e 0x1efc29d871b00f6)) (q (w 0x10b4226840704da 0xd142d4867507f2 0x4641c983c707b6 0x4b42b080690402) (w 0x11ac29887b70f0e 0xbbc142824d0952 0x31401f401f85e2 0xf1c10040738196)))) (q (q (q (w 0x1e92062c5a908ba 0x16401f40cb8a5a 0x105411f411980c2 0x124a094c2a3014a) (w 0x112a11fc35500f2 0x1b5a12bc25904ae 0x96621680b90e36 0x2042136c2ef0dad)) (q (w 0x1b5c067827f80d2 0x14c43db81810517 0x5643e08013050a 0x32c34987730f7a) (w 0x4fc13f429385e2 0x2414980cb0f82 0x1a4c069835307f2 0x1b5c1c980b88563))) (q (q (w 0x32c3e0801f0952 0x15c14987730026 0x1a4c069835307f2 0x84409c40578562) (w 0x2c02f83670066 0x15c14987730d26 0x7c03489808017 0x4c14980cb0f82)) (q (w 0x9fc349800b0ee6 0x2e349800b0cea 0x5ea019c1fd0525 0x1940d082790c1e) (w 0x4c12682850422 0x27406380e680af 0x60c0cb88190cea 0x84403281390342))))) (q (q (q (q (w 0xa4c02b87b50026 0x1dcc34985350eba 0x2c1a485310f6e 0x2e34980690066) (w 0x1d7400582ef0515 0x1a4c06587c10a6a 0x12a419a400b8f4a 0x14d43d240338682)) (q (w 0x4cc15186f680af 0x69c35b405f8292 0x884047821c818f 0x7cc17b85d90292) (w 0x206c4d882a306b6 0x27443384270d6e 0x3fc201809b0812 0x1f0400587031092))) (q (q (w 0xfe424a80570eba 0x4b417981c31286 0x5643de80330172 0x26ca04dc7a50196) (w 0x26e24a809b032e 0xc6426b81bd0271 0xdac0bdc1970902 0x5643de8495068a)) (q (w 0x107435b41bd8f4a 0xa5415184d30387 0x9341dd86490f7e 0xa3c2418183010e) (w 0xb84143836b07b6 0x2c3e080570eba 0x32c0ac87bd092a 0x70a0f9c7a50136)))) (q (q (q (w 0x19243df82950546 0xf0c35b41c38776 0x70c10ec14d051e 0x21c23d824d003e) (w 0xb8414387030306 0x1e9400580cb0f82 0x1c0c10e41c38dae 0x219c040421d8dae)) (q (w 0x2063d2870306a6 0x87404081070d6d 0x2c06587c1003e 0x5ca00fc6d70f4a) (w 0x3ac07681390166 0xc2c0f981c3003e 0x125402b875d0016 0x1e940ac87bd0066))) (q (q (w 0xcc06281bd0136 0x1e9438181590f7a 0x16a422e8308803f 0x70c4d840818e06) (w 0xd9c12c80b90f7e 0x1d74143801f07f2 0x32c3e0800b00ae 0x1e9425480330102)) (q (w 0x88425481388137 0x1e9404d821d0c9e 0x1f0402b875d050e 0x7c00586d70196) (w 0x207405082ca8173 0x7fc05c8183010e 0x1ee436b821d0c9e 0x21dc31c85950b0e)))))) (q (q (q (q (q (w 0x14c43db809b0c5e 0x1f0400f85390f4a 0x1d7400582870196 0xb2404340b980ae) (w 0xeb420140c58306 0x12fc424853b01fe 0x26c423f83450f7e 0x2e409680c50906)) (q (w 0x12a401980810136 0x1fcc31c87a50e06 0xa1c00f85390c62 0x1f0400580570eba) (w 0x25a41d4409b8196 0x1f405cc7fb133e 0x14e4317809b0f7a 0x1d741708287003e))) (q (q (w 0x2c06587c100ae 0x354227401f8f4a 0x1b5c33a80cb0f82 0x1ef203ec7a5019e) (w 0xd140ac836b02f6 0x1f424a87a50cea 0x14c4419401f803e 0x524125407d803e)) (q (w 0x2d409080ef04de 0x27443380c68137 0x1bdc05f89fe818b 0x314073814900be) (w 0x47c01b8205017a 0xb843dc8787049a 0x18e42ca85870c6e 0xa1c29c862f10ee)))) (q (q (q (w 0x1f0400580570eba 0x1edc04d80c78196 0xb84004801d0a62 0x15c3ae828700fa) (w 0x7606587c10016 0x1ef436b813f07f1 0x18bc29887b70172 0x1f400f82870a72)) (q (w 0x1d74170801d0cea 0x32c3e0800b00ae 0x7f42bf409b86a6 0x21244c0802b0aae) (w 0x1adc41c85a9084a 0x27406181a70f7e 0x4b4045805f01ce 0xc2c38180110136))) (q (q (w 0x14e431c859505c2 0x2c00f828700fa 0x7433a80cb0f82 0x4602b875d049a) (w 0x6a406380a70d89 0x1bdc18a829711fe 0x4406280e70292 0x9344618037117e)) (q (w 0x161c2ee82e10f72 0x18bc3fd86390b2a 0x1d74143807d0a72 0x2c00f87b500ae) (w 0x7433a80cb0f82 0x1ef405c87b68023 0x21244c081fd046a 0x19d400880eb015a))))) (q (q (q (q (w 0x1f429c862f003a 0x1d7417082870e06 0x2c06587c100ae 0x1fec0d8400b803e) (w 0x18c431785870fe6 0x2c3d240118c72 0x60c028400b8d26 0x1a4005401d8342)) (q (w 0x7e02e803e8017 0x44a015c00b0d25 0x1bda02bc139041e 0x13cc414405f826a) (w 0x61423a407d85ca 0xab426688f7099a 0x26e0fe89ce8117 0x3c00a8019007d))) (q (q (w 0x5620f8419001f 0x86200cc43b0f35 0x7f404d85110466 0x64404389b08137) (w 0x276c34d803e818b 0x356157811c818f 0x11fa07fc90d001d 0x7a083c4df027a)) (q (w 0x7d409c401f80aa 0x69408a411d83de 0x1aea08ac64105be 0x108c0ec413d80de) (w 0x99434f413f8ada 0x5ce0b188a682b3 0x138a0bdc05b11d9 0xdac24083cd023a)))) (q (q (q (w 0x1ad208ec345032e 0x2444068418582ca 0x4543ff40d180d2 0x374050803501ce) (w 0x6963ad824d0dde 0x19ba068c16501a1 0x39403186b5027e 0x111436a852f0eb6)) (q (w 0x18e42ca829f00b6 0x15b43d782890a72 0x34411381a4827f 0x23435a87a702ca) (w 0x4fc3d882a50252 0x1ea43d7869100d2 0x16542c385dd0c62 0x4fe14485390c72))) (q (q (w 0x1ec410181290309 0xa2403480410402 0x15bc34881fd07ae 0x102c0dd413f827e) (w 0x2140b2845f0d6a 0x1ac401982030676 0xf5c14480690402 0x1a4403a87b10ade)) (q (w 0x126c24c87af0f4e 0x32c3d4813f092a 0x1d629687710a5a 0x1d5201ac2270069) (w 0xcf437840858a6a 0x61620a854e827f 0x59c1b4841b0579 0x341ec80671386))))))) (q (q (q (q (q (q (w 0x1f9c14a83dc82cf 0x16c35a84450daa 0x14bc14f83f50eb6 0x1243b8819f0ada) (w 0x1ad41938184834b 0x6c60b2837c830b 0x6943d884c10309 0x6c402487a70a02)) (q (w 0x7a41b4418580d2 0xf5c2b780410d62 0x1e9c0c287af03fa 0x18e42ee80690092) (w 0x18bc43b86310fe6 0x1a443b8819f0a72 0x1d4065852d0f52 0x1ea424d87ae830b))) (q (q (w 0x1260248690834b 0x14b43d484990f4e 0x6c203ac075030a 0x13402b418580d2) (w 0x2a4065404d8226 0x65c32f407580ea 0x32e29580748153 0x11f2089c05b08cd)) (q (w 0xf8c2cb41b1893e 0x4c34441bd84a6 0xa941f741c38eaa 0x1dd4009869483b3) (w 0x7be15288a883d3 0x7ce14482850ea9 0x1b7c35f82a30f09 0x21c0c8805083eb)))) (q (q (q (w 0x80e06b803e83ff 0x83e05580b10bf5 0x12e425b83a3144d 0x50c07b801e8433) (w 0x65e0cb84808287 0x1eda10ec469030d 0x289405c406f80de 0xc42125c2e10b8a)) (q (w 0x26f401f425385ea 0x1a448881b704b3 0xf5c47641b782ca 0x9e63fd882884cb) (w 0x16a0cbc345032d 0x16e21f846101f2 0x7540828019001d 0x5b444f41d58aea))) (q (q (w 0xa2e218884684ff 0xa3e14e82ad0b5d 0xb3a01ac0610069 0x3415d4061801a) (w 0xa5e00683808527 0xad214fc00d08b9 0x3415e42b1801a 0x57e006815e8567)) (q (w 0x212215ac00d0585 0x340ee42bb801a 0x6ac14f8550801b 0x6e20d5c575020a) (w 0x28c00341b9856a 0x7a003c24d013e 0x27e07680e90156 0x28e1e3834d0401))))) (q (q (q (q (w 0x77606080bf0b09 0x161c4c780c104f5 0xa0c12688c50c96 0xea060c2a505be) (w 0x16fc06a42bd83a2 0x14d434440d58222 0x6fc0fc81388223 0x50e0a180e683f3)) (q (w 0xb1201ac0b10069 0x10540dd40b18506 0x476113811c8377 0x1de20d4c0370351) (w 0x1f743ec83a30086 0xa0e25c84b7144e 0xa320e7c1cf0ee1 0x93c12282eb0262))) (q (q (w 0x18bc3fd8639053a 0x73c3d841318a76 0x564021869e839f 0x916065876a82b3) (w 0x3a127c0cb0fa9 0x32c3f2428d886a 0xb1606586e28587 0x1f02163c0cb0f01)) (q (w 0xa2421b42c98196 0x20b402f814a8597 0x18e42c382e1023e 0xa2429c862f0ff6) (w 0xa240ef84b280bf 0x17c06141df8542 0x1f22150c2a50a76 0x1aea08bc7b5022e)))) (q (q (q (w 0x1e92037c7d300de 0x37c3e042cf839e 0x230a06fc2c30196 0x1f2a0d4c2e10352) (w 0x32c3f142d58196 0xb8e06587b285b3 0xb1a141c2830f71 0x147408640df81be)) (q (w 0x8641d181e70ad2 0x32c361410d85c2 0x4dc265895883cf 0xb961088884826f) (w 0x23a4198804b11e5 0xe243f988770ff6 0x8dc29c86310c5e 0x14ec28084e90936))) (q (q (w 0x8de00b87708097 0x14ec33e807b0221 0x80a178c0cb0d42 0x106c14f83f90052) (w 0xbc40aa80e304ca 0xa61eb843f13a6 0x1a2c09781c70961 0x278c03d868902ee)) (q (w 0x80e33f853b0cfa 0x14d40a781ed0d11 0x140c10380670cb2 0xa2434c868d0d2e) (w 0x7f4014867f05ce 0x7b606586a10d3a 0x104c20681311171 0x226437d853909c2)))))) (q (q (q (q (q (w 0x7b423484990116 0xb9c144853b0d1a 0x1a740fe80290cfe 0x702045c0cb0d42) (w 0x10c442b87f3031e 0x175c1c8840d07da 0x279c46a84b104a6 0x63e17382890a76)) (q (w 0x59c019843b0519 0x63a0e0c1fd00ce 0x1a540e08659029e 0x80c33f868d0116) (w 0x1a8434e81fd0052 0xb44148408b8196 0x1a2c0f6c57b02d2 0x1a8401482030116))) (q (q (w 0x1a741eb81fd0196 0x1a2c0f6867c8053 0xf5c01482a5055e 0xa634886930d3a) (w 0x98c22a85d90221 0x8842ba80cb0d42 0x10b404c408b8356 0x4bc22a81711416)) (q (w 0x1a84345867f05ce 0x9c00741ed8196 0x41421180610032 0x22c0f640198aea) (w 0x8e400c867d0546 0x6ac34582210466 0x1a7c0fe81590aea 0x1a4434e80290d26)))) (q (q (q (w 0xa6298897a8033 0x115401486ef0221 0x18600c86910a02 0xa8c34581590d25) (w 0x18633e8061055e 0x22e07b80d70235 0x59c0458197007d 0x12fc2608695044e)) (q (w 0x92c345815901c2 0x1a6434685390c5e 0x1a24280802913a6 0x10fc03081550a6a) (w 0x64298869709d2 0x7dc34880cb0d42 0x432014c6910a6a 0xa4349408b83be))) (q (q (w 0x270c11186588053 0xea4029842d0076 0xb9c0e8825f13ca 0x108c34585dd0ff6) (w 0x1a7c0ac86390c5e 0x13a402581810a72 0x1a64410869712f6 0x140434880cb0d42)) (q (w 0xa433f80610032 0x66c0fb40198d26 0x32c35040198032 0x14cc29a87a88053) (w 0x35e018877680c3 0x6ca07bc5310f4d 0x11c41f485290c8a 0x59e12d825d08da))))) (q (q (q (q (w 0x14ec15282e1063a 0x1d6c3d98237049a 0x65e065802b0f4e 0x65c0d9c2070055) (w 0x18400c8069092a 0x1ec402082ce832f 0x65c0d981ed8056 0x65e00c8069092a)) (q (w 0xa1412482070eb9 0x1a40308495032e 0x14c43d741978032 0x59a0cbc1970367) (w 0x93429d831d054a 0x17620b3c2e1050a 0x6ac05282a30442 0x1ddc0b3861700de))) (q (q (w 0x1f0c3e887610062 0x65c3db824f0f52 0x59e03084950032 0x39e07380c10ffd) (w 0x97406e816507da 0x1ec048831d0d6a 0x14ec152803f05c2 0x19844ed8237049a)) (q (w 0x1ebc3ad81ed0f66 0x14c4065802b0492 0x11ac00c868d00d2 0x222a048c16700c2) (w 0x8840d540d981b2 0xa8c0dd85d90fa6 0x10d406c86bb1422 0xda43bb800f0676)))) (q (q (q (w 0x31c05180330d62 0x1a41eb80310d36 0x1f443b082850032 0x2443db824f0f52) (w 0x246030849502ce 0x39a06ec49d01ed 0xfb40508165006a 0x35405886b5013a)) (q (w 0x1a4280868d0a8a 0x6406587b3046e 0x14140bf81a881ab 0x17642e287fb044a) (w 0x29415185bb145a 0xf141b440e781ca 0x87c02740f7869e 0x2ac01f8355047e))) (q (q (w 0x68405e812b0316 0x6403488c3023e 0xf640228088809f 0x884337865f00a2) (w 0x22d410981e30306 0x8dc00b80690eb6 0x41c0d880cb0f66 0x49a00bc0190daa)) (q (w 0x142022c0ab01f6 0x8fc11e893908f6 0x2a401f405180f2 0xa5420e804500a2) (w 0x171442b85d5002e 0x3c07c804f0b8e 0x1ad40b2842301ee 0x3543d881b101ce)))))))) (q (q (q (q (q (q (w 0x1a406582370f66 0x1eac01582490eb6 0x12742808061092a 0x5e04880dd0032) (w 0x2c41f680a10181 0x5cc01f40458d1a 0x27c06480d3003e 0x5e2988016803f)) (q (w 0x59404e87ff01d1 0x1aec0588045006a 0x1f34073806f027a 0x1d84142824f0f6e) (w 0x1f0c00c850100c2 0xd600b8091093a 0x42c0b7811d04b1 0x1a434d8035146e))) (q (q (w 0x5c3db87a90f86 0x640488501093a 0xd608086d4802f 0x1d6c29c81cb05c5) (w 0x14629987a8808b 0x7b411b868d008a 0x6401582490f5e 0x1a41034045802e)) (q (w 0x1c0d34061839a 0x9342ca868d0202 0x18e42c382e1006e 0x1d52003c2890a72) (w 0x11203cc7690216 0x1c03740898a62 0x165429a87610542 0x5c14485390c72)))) (q (q (q (w 0x1f4406b8091849e 0x11602280190112 0xeb411b40898056 0x13a04fc53b0982) (w 0x8d40b2804f81ee 0x1d6c00386b500d2 0x1fcc04f82cf0a66 0x14e431c86310b0e)) (q (w 0x92401585010ac2 0x1ea417187a70032 0x24204fc089002e 0x27a054c09f0a62) (w 0x13bc0f040b18a62 0x18c42c0829d055a 0x1a3429c820d01c2 0x1f4c260853b0f9a))) (q (q (w 0x1d82060c0190216 0x30414280d58a6a 0x2a405887c30eee 0x22604f8089002e) (w 0x224054c531049d 0x13a044c02b013e 0x640b2856100d2 0x161c10a80070d6a)) (q (w 0x5c12485390c72 0x14043d485330eb6 0x8dc1718089008a 0x7e00f8018802f) (w 0x352022c531002d 0x7c29d86bb00f6 0x1ddc085816f0fa6 0x6400b80450122))))) (q (q (q (q (w 0x5e01580170152 0x5a022c163003d 0x17c377404f890a 0x7bc00e88a080bf) (w 0xa9412682850a76 0x10b424388ae803b 0xfb41f284610dea 0x7f402f801d0816)) (q (w 0x8840b2806907ae 0x9433687a50f5e 0x6434682a505c2 0x1ad412682850f52) (w 0x1d43d9853b00f6 0x16ca012c103009e 0x1bec17681310aee 0xa2429d868d05ce))) (q (q (w 0x1fcc31c85dd054a 0x534258405f8c62 0x261435a86d5082a 0xa943d2806901a2) (w 0x13c03a87b30512 0x40c00c80250eb6 0x21dc3fd808a804b 0x18e431785dd0b2a)) (q (w 0x13a40ed85390346 0x1e9402087af034a 0x1ea403a87b30032 0xa2401287b1009e) (w 0x261401a86b48113 0x10403480d1034a 0xa24044875b0f4a 0x13c03a87b30032)))) (q (q (q (w 0x9608180250f62 0xe44173805f05b5 0x14ec1d682a50a96 0xaea01ac6310fe6) (w 0x3a409582010156 0x1b043f0816507ae 0x1f1a020c0250032 0x16c434d858b030e)) (q (w 0x27405586ef007e 0x59426a80e90256 0x9340f980190d1a 0x414491880680bf) (w 0x17c0fa857503fa 0x434273848b0082 0x1c3fd82191002 0x230c2ca85dd03be))) (q (q (w 0x18dc43b824d040a 0x4b405e82e1006e 0x18e42c3811f017e 0x14e4317824b0056) (w 0x17e012801703e6 0xcf41f8839104cd 0xf8c0de8541108e 0x42d881870b16)) (q (w 0x13c424586ef0596 0x1a34074810d013a 0x1fec10c86310bde 0x230c2ca85dd03be) (w 0x21dc00b824d040a 0xb8401b86370c5e 0x18e42c3811f017a 0x17c09981f30a72)))))) (q (q (q (q (w 0x199a000c019000e 0x10b401d89c30446 0xea4029825f03a2 0x13543b384e913ca) (w 0x40417386ad0846 0x86431c85dd0032 0x1e29c862f0ff6 0xdfc1df822b0b39)) (q (w 0x144c04c84610cce 0x74c0ad843f056a 0x18dc31180070d9a 0x943ae80170a72) (w 0x7cc00087690032 0xba41cd809a8003 0xf5c0fe80a306d6 0x1df447c810500d2))) (q (q (w 0x643b9877f0302 0x13c01280cb002e 0xf441da8774800f 0x25c14b835d0efa) (w 0x46c0bd88ed031a 0x274c15a80e90a26 0xd2421f815b019e 0x1c367801903a6)) (q (w 0x43aa87730efe 0x7cc29c862f10ee 0x162a000c025002e 0x1a6c2d882d5043a) (w 0x3a404e820f0dde 0x32c3ee81f30d1a 0x594122824d058e 0xdc05e80bf0032)))) (q (q (q (w 0x93416e82df04f6 0x3940f38587002e 0x14e431c8595058e 0x4164824503e6) (w 0x16c1624007804a 0x79c2118165000e 0xb1c16182c901ca 0x165400c8001048a)) (q (w 0x940f985390c72 0x4cc02d86ac8003 0xd4094840b0d9a 0xa9403e875d1132) (w 0x18e42ca80190542 0x5c29c862f0ff6 0x60c2af4007804a 0x61c40e84bf0eea))) (q (q (w 0x26dc0ee81251182 0x122c2c7829d051e 0x20a4218877d017e 0x12c13d88bb006e) (w 0x161c34682ef10a6 0x18bc3fd86390b2a 0x93431887f3019a 0x14ec2e48539028e)) (w 0x6b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,864791192335614005),(1,1491011),(2,14020097521897586565149),(3,450648562306814641706434494517),(5,1835161),(6,16174760113),(7,14631420108),(8,62642445476902687780620717695296790550),(9,12953264180),(10,139103322218702),(11,835637),(12,1245237),(13,100609676443681),(14,4705954824049179895105176274919477),(15,968380033495441461),(17,596749970605233053198351302801),(18,1753141),(19,1139543211977056444),(20,1245310),(21,224),(22,108313439338637),(23,103364361871412),(24,132506252222617),(25,132506520756360),(26,31904048074374090404807800181301354527),(28,309519165776192828636427362333),(30,108210888704664651759919182),(31,9798992004),(32,76170628346162928647839772),(33,139103321989175),(34,968380033294082101),(35,14429651046),(36,15369682996),(37,314474553079791145833554419743),(38,8560325187529149284488),(39,1892405),(40,14362796134),(41,124826276857169123924754470),(42,10268778631),(43,8560325178182092259462),(44,1122439),(45,8302025743295558443165),(46,10268778629),(48,1085494518890553497),(49,4169432570757424341009),(50,127555161342088),(51,1187977),(52,1253513),(53,90170222338100),(54,2576128491666883062675690609803295),(55,126452159528988),(56,16107708528),(57,87421443301508),(59,389300641935232441916208542080267184160785),(60,68010010273013839327395894),(61,563017027322028061),(63,1080982118807576628),(64,72846340929957786736492680),(66,118210385412150),(67,15369281588),(70,1032479775865302696976884105269),(73,7261894951168312449307894360694816),(74,633902074024950218950148726942),(81,132505581248665),(86,84122639949876),(87,86321663205428),(89,86321931657268),(90,84122639835188),(91,86321663090740),(92,1022603457747123634779745738814),(93,702643465285042229),(97,11363757335096324431892),(98,139104396025908),(99,8892362091552159506578),(101,255),(102,1711473419906539573),(108,557140120662387137728065200262),(109,103364361756724),(111,8456732736),(112,2576175538829796663166556833333304),(113,8302034746649542385821),(114,1387144423049437213),(120,8892344059559652221088),(124,123709756268701),(126,1044960471835836614),(127,77380144799409572540940448),(129,1753152),(130,1153060607929049303),(132,8855180337290299998354),(133,1139534415212847257),(136,14429650998),(137,1153045214430707872),(138,435612943490875102521545636290161168080914),(139,1026926830194491492),(140,1196169),(142,9298240002969364922501),(143,11437553318590417379350),(144,11074052148),(145,132504104517768),(151,12886147129),(153,88520953937948),(155,940942028867070225683328049229),(156,127555161325704),(157,40047212550011432053880776452055957536),(159,13134590744420477059149),(160,9445746393866707402911),(161,549702807322814799190749790356),(162,933445177628144475216412164125),(165,93694038668630720283656213),(169,1013394038529761332),(171,14020088513049668362285),(172,123708011380860),(174,1013430876867125393),(175,1085491218207727668),(176,1080950232232017972),(181,1085493418908516485),(186,8302030241949530955840),(187,123708011634800),(188,1044962121102794887),(190,1612349146651205670),(191,1720444884026351671),(192,4361032535711079418520640812392479),(194,123705595469876),(196,1315079681447600132),(199,21104030011614790321829462489478463519),(200,16175145189),(201,96718677547956825695363104),(202,33854018585813373099032620),(204,1153045214430683343),(205,1499288),(206,628946386224138682986409435189),(207,14361829433),(213,9335137996365679485104),(214,12953329694),(215,15385156547615750807578),(217,16108019824),(218,1035927981531652230),(219,123709487816857),(220,76473118406819921463533776),(221,4611992298939935531037),(223,127555161342116),(224,8892362091552159539345),(225,100059853537332),(226,8892375604547246407816),(227,711654513232584737),(228,1769972931565568044),(231,123709420437568),(233,1013428126947205273),(234,9335137992517187502295),(235,1085494518890553540),(236,37782769078492557694378032),(238,14647012062339440762884),(240,567611759503734256304188129306130849841196),(242,842263300809064500),(243,10470015004),(244,125351036977204),(245,16912449588),(246,132505513697404),(248,19647258425753688349073437),(249,105565330546741),(252,8560325178182897877156),(254,1974505),(255,8892362064610836152372),(256,132505111412889),(260,1035932929870848134),(261,2576175538829796654158257865637944),(262,4686036004056255135800),(264,16174817457),(267,572025875844210717),(275,1908965),(279,4686036004056255397944),(280,684629065969598492),(281,16174686383),(282,1908967),(283,15101247552),(285,68010157882999076662984851),(287,130857454854279),(288,76776087668371803072856120),(289,84122438541444),(290,12214845494),(291,63473212974265539158703144723340951583),(298,963854442897129524),(299,309519165776233356085137137684),(304,309521886043794943481771081757),(306,8892344074404871012511),(308,12617809972),(309,12617678900),(310,1008893186472927287),(311,103365100077108),(315,38388006967746290789105719),(316,1860056473481887806),(318,980482363435267818592701521951),(319,123705327009937),(320,1013431426018943109),(321,210023767572587),(325,21103644603739337658778825546034151455),(329,139100905914420),(335,119861197504711),(344,9445746381770133455005),(345,68010268689594547740868765),(346,1139534415615680711),(347,5152356033651285831228276227997750),(348,16107044928),(349,118210855846020),(350,63473212937128244490034498712673550375),(351,106115557072948),(352,106115556941876),(353,16912466044),(354,10604232734),(355,12885934144),(356,1835134),(358,139100905775156),(361,14020097521898996146268),(362,15301853284),(364,16107159664),(365,4686036001856560807992),(366,93695551342177711003418671),(369,1753214),(370,8892402627797768077505),(372,596757224676839743213832044608),(374,123315119551120690450546719),(379,38385793119740276307656724),(381,968380033428299912),(382,3416421),(386,38387564205356127059689528),(397,141304224686144),(400,38388006967746293205024828),(403,963875883843559485),(406,9298240004618901233828),(427,1013428127551135879),(431,1153045206041075745),(434,9335137992517052792977),(442,139098758258740),(447,1157564204669861942),(449,38388006751547669480865821),(454,13134644792563942072388),(455,14130777986341253455964),(462,132506520756388),(466,87971198967860),(468,124826276857169123924820030),(487,113945944467105218839371798),(489,968361341596360756),(512,126035018123768025208995866),(520,1153060607525888052),(533,968361891083739188),(552,1139534415749677217),(555,1139536612691542068),(556,139098758209588),(567,1153060607593242676),(618,1139543211976663193),(624,4686036005155766779960),(629,108203030288100962167349295),(641,172884213855163229083058753705734876659768),(704,113945944521174806136946767),(707,3547447),(708,1751958533056086060),(714,3547445),(720,3547423),(729,1842030525603495980),(737,111234310058345647269781549),(738,3383607),(745,3252551),(748,38385793119740276307787796),(750,3547457),(755,14610298737421724516418),(756,13134590746619634556996),(767,279807698323500494243930701892),(772,309521886228302928163606331430),(773,3449191),(777,1035953269224841246),(779,1135033565236396137),(780,1135039062928752745),(785,3481969),(798,68010268698597895616839708),(807,38387231988296573209804831),(816,1085494518890045575),(822,314474552710676099483480530992),(832,114861087508177387602190381),(838,67),(845,1031448024155627655),(850,1044960471164297352),(856,1085495068646211720),(891,3837215535396253270048),(893,38387231988298772769931295),(921,981897982156128310),(951,34155991619648670170087441),(957,1135037413527691436),(962,3837215534296405893149),(966,1080989267109158966),(968,131956832239721),(982,869283249036443676),(1011,96716463916146683877253149),(1013,1080990366620786742),(1017,3416445),(1021,3383679),(1022,3137917),(1024,123709488226454),(1033,1153054010859307228),(1039,118210385723456),(1041,1245286),(1045,122060220317831),(1049,126459139850345),(1050,1085495068646228104),(1052,1139531116677685405),(1054,100065759207481),(1057,3023207),(1059,262470492037476332793191841836),(1069,9445872508949925167261),(1073,88521223381056),(1083,3383655),(1089,1013398437112578076),(1095,14093884498192558989367),(1100,4686036001856426573880),(1106,314474552304843224613311152160),(1113,38388006967746293204910118),(1117,11437260579666835972134),(1120,1711437685778645084),(1126,8855464076159572877366),(1137,869299192425062449),(1139,1878069767848763421),(1151,115463853326510728799461423),(1158,9445818456958974943392),(1159,9445746396066401747101),(1162,87971199107205),(1164,68010157747890537482051728),(1166,1035953270835454006),(1167,9445818464106740195504),(1177,13577375657532561612848),(1186,9297978754048064987190),(1190,14020097521898996146236),(1193,1720444884831576111),(1199,14093884498193834369086),(1201,96718751605150747711701024),(1205,1720444884026376251),(1212,314474552304843223513531080736),(1213,131956831617129),(1216,1044960471164190852),(1218,1013410532143865992),(1227,87971601784967),(1231,14093884491596093440062),(1237,9445818463007429894320),(1238,13134590746619634556964),(1245,1013430876867518624),(1246,87971199082632),(1257,123709487833223),(1262,37782769078492557694197789),(1264,38387231988298772769923101),(1265,85772108537949),(1268,96716463925153882997776413),(1271,6161955648646058254365),(1278,633897843965317323446612262942),(1284,9445746396612265189471),(1287,819740897712709653),(1291,1144040764491153513),(1294,126459139260521),(1299,876598),(1304,1035953271506542656),(1307,1080990367291875392),(1308,1080989267780247616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720434 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x74c21f80f90565 0x1abc44180350d9e 0x1c3aa877311ce 0x406680170032) (w 0x7cc29c86310fe6 0x77413e4007804a 0x64c0ec808d0d02 0x1a3416f811504f6)) (q (w 0x18c43f982fd0bba 0x161c12682dd054a 0x165406180a70142 0x50a01ac5390c72) (w 0x52c067843f05ae 0x2740b28035058a 0xb2407280c303ce 0x40038245058e))) (q (q (w 0x18e42c38595002e 0x7cc01280190a72 0x10406480c68003 0x13c3df86170c32) (w 0x9400080170936 0x2c00c40078032 0x940db80188017 0x41414f8200806b)) (q (w 0x1ae42ba83d70066 0x1c00580350d7e 0x5c24d849900d2 0xd600c80250002) (w 0xa8c0a680a505ed 0x20e40404035806a 0x1adc3de86d70066 0x1b7a01bc4951066)))) (q (q (q (w 0xee21184d500b6 0x1afc0e982b504c9 0x1c01b803b0d46 0x5c24d804f00d2) (w 0x6409980250002 0x23c0e2802c800f 0x8ec48c82210412 0x33c0ad800f0bb2)) (q (w 0xf5c05186b1014a 0x1b840ce80c70d36 0x13c3df86170c32 0x43c01284950196) (w 0xb600c80690546 0x19dc400801502b9 0x47c0d580bd0dbe 0x17642e281510442))) (q (q (w 0x39405285bb05ee 0x126c24a802d0016 0x1c1518025002e 0x412003c001006a) (w 0x28c399875d06fe 0x1fac24d80690066 0x1c3b08769123a 0x4012804f0032)) (q (w 0x1dcc18d8104800f 0x1a40518033001e 0x1c3bf8a31146e 0x4012804f0032) (w 0x8041f98460800f 0x640b2802507ae 0x15f44878112805b 0x32c00c8165005a))))) (q (q (q (q (w 0x1182016c545004a 0x63c0078149086a 0x1ae405183d70066 0x74205802d0d7e) (w 0x1a4005866d0442 0x126415284950d1a 0x6401280170936 0x17542448278805b)) (q (w 0xa9401689e903e2 0x3a016c01705c2 0x18f430984350066 0x1a402783d704ca) (w 0xd601289bb0032 0x5044fe890f0d7d 0x102c01a857d0dbe 0x4cc3368221003a))) (q (q (w 0x151424a80cb0d1a 0x1a401280170936 0x14ec03d800b0032 0x1c00081f3005a) (w 0x6ec06c86ac8017 0x1ac421a82010676 0x1d74063869b07ae 0x1a401980a30e66)) (q (w 0x64005891d0fd6 0x12540f9804f004a 0x1182005c0070002 0x218c1eb843502ea) (w 0x1ec17486af0ee6 0x28dc03480a30066 0x14ec00587551462 0x940278019000e)))) (q (q (q (w 0x752003c001092a 0x79c0dd82c3002a 0x10d4100833b01b2 0x31c34d83d70d62) (w 0xcc051800f0592 0x285c24d806905b2 0x125400387d5058e 0x13c00c81f30002)) (q (w 0x48a000c0250196 0x60445d82b90342 0x18e42c3830b05de 0x1a401282850a72) (w 0x7c35140078032 0x6403482fb0f5a 0x11400c400b804a 0x85c370401d804a))) (q (q (w 0xbec00586d70216 0x5c00c8069000e 0x27bc0324007804a 0x125400c80690272) (w 0x5c24d82b90422 0xbec136400b8616 0xc400586b6803f 0x74185849b0572)) (q (w 0xc400f8019002e 0x1c24d82b900d2 0x9400b80190616 0xe401882b8800f) (w 0xb2400e81e7082a 0x1a3400b800701be 0x1e000830b0032 0x233412b83e704c1)))))) (q (q (q (q (q (w 0x12c08e875f056e 0x283c20a86cd0176 0xbec07789bd00e2 0x13c3b080690062) (w 0x14ec085816f0ec6 0x32c3b5830b00f2 0x943ae801d0d5a 0x14d400380010032)) (q (w 0x2f405c4001804a 0x13a4170862f079e 0x2e0008048800f 0x15a00bc0010189) (w 0xafa00cc03f00ba 0x4137401d8002 0x9600080ac803f 0x622016c0010169))) (q (q (w 0x416640318002 0xd600082928067 0xe9201bc00107a5 0x420840398002) (w 0x106000842a8077 0x8c2022c00104d1 0x422b40498002 0x13e00084588097)) (q (w 0x7aa02bc00108dd 0x403f405b8002 0x17e000825480bb 0x2ba032c00104d5) (w 0x405940718002 0x1e600082c080eb 0x2da03dc00102c1 0x40af407d8002)))) (q (q (q (w 0x206000815280ff 0xdd2044c00103c9 0x4043408b8002 0x4e0008012810f) (w 0x482017c001005d 0x400d408d8002 0x1ae000806a8037 0x612047c00101b5)) (q (w 0x40f440918002 0x26600081c2812f 0x62000c00103fd 0x21c03582270d36) (w 0x5c3de869d0137 0x5e02d84850016 0x15402688350055 0x21c242806b0032))) (q (q (w 0x1641b440198322 0x1f402480710576 0x106c0b54059821e 0x274c1328119007e) (w 0x5240a7867f006e 0x3400f82950276 0xf5c32c80590112 0x32c35080870382)) (q (w 0x1660c88693107a 0x19c01181b50001 0x5440e3865913a6 0xe0c4bc82210292) (w 0x16433e89e30556 0xb8441e83d7073a 0x32c3508087090a 0x600b80190d26))))) (q (q (q (q (w 0x6fc0fc821b123d 0x4345857b0422 0x1a4c0c88087090a 0x600c86910032) (w 0x5e3de84850135 0x2a00cc32d0089 0x6000869d002e 0x1cc01f802501d1)) (q (w 0x31a00bc9970072 0x652011c08700d6 0xb6c270829b0552 0x5344bc40398a06) (w 0x2c011802a80b3 0x1054155805880cf 0x5e0ad801680b3 0x19e00080671045))) (q (q (w 0x403381b30fa1 0x1b8402186ce8003 0x1d74011876680cf 0x43ad80010d12) (w 0x8e00385388003 0x12c04d869712f6 0xac02180010a02 0x12a035c53100b6)) (q (w 0x16c021806b050e 0xb8413b404b8056 0x21c280801880d7 0x402582270a8a) (w 0x6607981ae8003 0x103c1f080f50801 0x2a025c541085e 0x14c404d40018002)))) (q (q (q (w 0x2c06586a100e3 0xc52000c0010592 0x1d72039c2df029a 0x4344800100e2) (w 0xea415e805280e3 0x1d6a029c7fb09d2 0x2c29a800100e2 0x2e175896a8003)) (q (w 0x23c01782bb1301 0x1c60fe800100d2 0x9401682bb0d49 0x40fe806901d6) (w 0xfc046801e804b 0x23401f402d80f6 0x16002867c80f7 0x6ac03882330069))) (q (q (w 0x6e44094071892a 0x42ba83d703fa 0x10ec00a805680fb 0x360d5807d001a) (w 0xd4c02680c900f5 0x8040fe8069004a 0x9c4242802587ae 0xac3d387c70d2a)) (q (w 0x14c43e1404d8002 0x43d3804d00af 0x3f41a68280809b 0xdc0718265007e) (w 0x44e983d702aa 0x13429a875e806f 0x4da026c0010f4e 0x7b4348407b8932))))))) (q (q (q (q (q (q (w 0x3c1ab803e810f 0x414013808f005e 0x541b240898aea 0x5240a7890d0cb6) (w 0x22414a87e70dee 0x14e431c85dd0aea 0x114441540158116 0xfc069805501da)) (q (w 0x1e1414a808f005e 0x22c17080150d7e 0x9c401240558056 0x2454121408d8056) (w 0x56c067804101da 0x236298808c8137 0xac04d80550dbe 0x216c0cc800e80ab))) (q (q (w 0x15d421180330076 0x15d408280fe801f 0x16dc116808302e2 0xa9c14c80270392) (w 0x1cc3c288ff052a 0x161c2ee830b025a 0x19f431787fb0c72 0x16c29c869d001e)) (q (w 0x10fc03e400f8056 0x15434e800f0cfe 0x14e431787fb0506 0x3e02d802b0ac2) (w 0x9e03885310fa1 0x9c01dc5311439 0x134015800f0932 0x1eba007c00100b6)))) (q (q (q (w 0x3e0078027810e 0x1ab4366829513c1 0x22c29a808900e2 0x1d9a02ac02b0136) (w 0x44402a80718a6a 0x3e02d8027001e 0x14d4012c0610049 0x24435a40278056)) (q (w 0x156170802b13ba 0x154030c0170da9 0x52445240558056 0xc9c02f841501de) (w 0x24403486610d6a 0xb8402a84990f52 0x156026830b0056 0x10bc01c807b108d))) (q (q (w 0x138416d89530762 0x1fec17e82e70c9e 0x18e42ee89630c5e 0x14e431887f302ae) (w 0x18401cc04d0a76 0x17e00d87ab0056 0x1d6c02f849900a1 0x1a34026802700aa)) (q (w 0x24435f4027801e 0xac04d86df00b2 0x3c01387af00e2 0x1ec1288246804f) (w 0xe409a801104f6 0x55c17e86390b0e 0xb8429d86310fe6 0x14e431787fb111e))))) (q (q (q (q (w 0x278c0024011809a 0x19fc0fe8036800b 0xac447842d0022 0x1a6434e86910d1a) (w 0x1fcc002862f0ff6 0x3c01385390c62 0xec01386910222 0x1600080270d22)) (q (w 0x4c3be808d0205 0x40c0098085000a 0x7f4172400f800a 0x7404a401187ae) (w 0x13842738010803b 0x1fc33f82ef02b2 0x1dec0eb40278056 0x9c24a8a1d1356))) (q (q (w 0x1584108807f003a 0xac0ac85450af6 0x1a74081800104e2 0x7600780050d16) (w 0x1a2c00e81770131 0x16002802b001e 0xac2006c5750019 0x15ec0b4807901e2)) (q (w 0x7f4006400f8422 0x760db812e801b 0x4ba007c02b001e 0x14d4015830b004a) (w 0xac006805a804f 0xde13a8076801b 0x12fc2b287fd1181 0x440fe851b09ce)))) (q (q (q (w 0x84417789e307ae 0x94097867f0af6 0x264015800d0a76 0x1400780270a6a) (w 0x1fc04d812e801b 0x36006802b000a 0x14006819f046d 0xa1c3b3400d8056)) (q (w 0x1400985350efa 0x3434e800d0f5e 0x19f400986ae800b 0x1a640098778801b) (w 0x1c11a806e801f 0xd4c24e85391302 0x1a4434a86890012 0xac048802d0232))) (q (q (w 0x13c01980050a02 0x1ba004c00100b6 0x127429c80070a62 0x2435c86b50d5a) (w 0x8a004c001000a 0x400287a70936 0x1a4405e827e8023 0x1dbc00383cf0cde)) (q (w 0x125c274802b0a72 0x440a682e7000a 0x402b87a68023 0x5b43b786728047) (w 0x1404015805d0a62 0x5e401f4025800a 0xa5404083d9005e 0x1dbc37d82350cde)))))) (q (q (q (q (q (w 0xb9c00280250f52 0x8c002849d0056 0x5b433340239046 0x2474344805d0ede) (w 0x8c24280110eb6 0xb9c00285010056 0x260048001029a 0x14e400385310db5)) (q (w 0x1b6436a86cd093a 0x260008009000a 0x11a008c02b002e 0x1a5424e8539000e) (w 0x400280110d22 0x1d6c04d8688800f 0x1e0158009000e 0x1ac04885310d75))) (q (q (w 0x1bda004c02b000a 0xac16d889906be 0x4429887908023 0xaac00080050a02) (w 0x14042a2857d0012 0xb842b0830b000a 0xc9c2058a088013 0x1274120822f05b6)) (q (w 0xb8400487a70982 0x140400385450afa 0xac2b0830b000a 0xaa40f040098002) (w 0x13b431880118536 0x38429c820d09de 0x289c3af88cd093a 0x9600080050a02)))) (q (q (q (w 0x18c42c084ef0021 0x127429c80e1041a 0x2434a86990982 0x14ec3468005004a) (w 0x14a003c001000e 0xb9c01185c30126 0x6c03489850daa 0xac0038271144e)) (q (w 0x18c417e86390bba 0x18dc311862f10ee 0x1e9c002849d0a72 0x66c00385350002) (w 0x11441fc4007800e 0x23c01f82bb01a6 0x188c2e14009805e 0x175c2ed805305fa))) (q (q (w 0xd418981fb0baa 0x199c1158009052a 0x174298816d0ec2 0x14280878d0ebe) (w 0x26c14386cd05ce 0x1b340a680010056 0x26c1438a270d5a 0x74015805b000e)) (q (w 0x4601580070616 0xb9c19085310ec1 0x143af89450d9a 0x42a2802b0136) (w 0xc2c00e8011050e 0x4ba008c02b000e 0x14d4008401b8616 0x1e003819f0036))))) (q (q (q (q (w 0xc14005813f0515 0x13a423484eb0b86 0x1fec43b863105fa 0x14e431b86230c5e) (w 0x207c1778005093a 0x22c367800d0096 0xac021868b0136 0x18c402d800f0d1a)) (q (w 0x25c002849d0a72 0x14d404c400b8002 0x10c3af400b8016 0x43e48775022e) (w 0x1c00581ce8023 0x168c018400b8056 0x13a40be401b8b12 0x1de41054023800a))) (q (q (w 0x1424d84e90eea 0x4c34a40258002 0x2c0018025004f 0x112012c001000e) (w 0x25344d682950306 0xbf43f980250982 0x1424d85390c62 0x42400f40258016)) (q (w 0x1a2c44180750082 0x1abc00285010056 0x14e41068145052a 0x1dd43bc8a390982) (w 0xc00280070a02 0x9c00fc0010016 0x12403240278002 0x5142738235047e)))) (q (q (q (w 0x4c007869701c2 0x14e4260820d052a 0x1c0018005093a 0x2c012801f004e) (w 0x1c08140038a6a 0x210c01e40038006 0x179c11485d31266 0x267c0bf8431108e)) (q (w 0x13a400387790eda 0x6a005c2ef000a 0x26b42f485c30042 0x195417e80190c46) (w 0x17fa007c0050ca2 0x10bc00583c1067a 0x1de424e800f133e 0x11a400284e9000e))) (q (q (w 0x5fc036400b85de 0xbbc00284e9133e 0x8c1768036801f 0x168400c860b0b66) (w 0x3c32b86510ca6 0x7ec00584c50986 0xbbc3348295006a 0x34033816d0012)) (q (w 0x1d5400e809b00ba 0xc0028501025e 0x1dfc3bc876d0022 0x207c29a802b000e) (w 0x4c0ac4009800e 0x257a004c0090056 0x14c43bb8415071e 0x26c00686cf05de)))))))) (q (q (q (q (w 0xc0978755003a 0x1c3ba80090056 0x2e29a8001000a 0x238a006c001012d) (w 0xbbc30488b3035a 0x13a429d82d704e6 0xfac1c6400f800a 0x19443f982d305fa)) (q (w 0xc005800f12be 0x3404c80050012 0x4c0234003800e 0x40c29a80030016) (w 0x416a4003800e 0xc01440018006 0xb6400a802a800b 0xa1c171802900b6))) (q (q (w 0x91416f80010932 0x5b401540078006 0x1404031867b00ba 0x32c01482e3000e) (w 0xc0008499048a 0x1b8c04d802a800f 0xa417180cb000e 0x5c16240078006)) (q (w 0x2440f382ab0f0a 0x9141648003000a 0xc00080070932 0xc29a82e28003) (w 0x14c43ea40018002 0x32c00187b30002 0x1e0400986a08003 0x6580030002)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h42 h44 h60 h64 h92 h100 h106 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u44 (R u42 Z2226 42) 44) 60)
  have u48 := (R u60 (R u44 (R u42 Z2235 42) 44) 60)
  have u12 := (R u60 (R u44 (R u42 Z2239 42) 44) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720434 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1133 21),Z2299,Z3778⟩,⟨(R Z352 u69 69),(R (R Z1388 u89 89) u92 92),(R Z2590 u113 113),(R Z3920 u12 12)⟩,⟨Z660,Z1596,Z2859,(R Z3999 u48 48)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1898 101),Z3317,Z4078⟩⟩,⟨⟨(R u1 Z45 1),Z1182,Z2370,Z3828⟩,⟨(R u42 Z469 42),Z1511,Z2677,(R Z3939 u12 12)⟩,⟨Z713,Z1652,(R u57 Z2925 57),(R Z4018 u20 20)⟩,⟨Z936,(R u101 Z1940 101),Z3467,Z4101⟩⟩,⟨⟨(R u65 Z118 65),Z1226,Z2416,Z3874⟩,⟨Z529,Z1538,Z2764,Z3959⟩,⟨Z772,(R u100 Z1750 100),(R u57 Z3117 57),Z4037⟩,⟨Z1038,Z2027,Z3569,(R Z4140 u48 48)⟩⟩,⟨⟨(R u100 Z183 100),(R Z1313 u58 58),(R Z2483 u108 108),Z3899⟩,⟨Z593,Z1560,Z2802,Z3979⟩,⟨Z814,(R (R u100 Z1865 100) u108 108),Z3211,Z4058⟩,⟨(R u21 Z1078 21),(R u57 (R u42 Z2070 42) 57),Z3644,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1143 21),(R (R Z2325 u105 105) u125 125),Z3784⟩,⟨Z402,(R u60 Z1407 60),Z2601,(R Z3924 u12 12)⟩,⟨(R Z668 u69 69),Z1605,(R Z2881 u64 64),Z4003⟩,⟨(R Z904 u20 20),(R u37 Z1907 37),Z3323,(R Z4086 u48 48)⟩⟩,⟨⟨(R u65 Z65 65),Z1198,(R Z2380 u106 106),Z3835⟩,⟨(R Z480 u12 12),Z1515,(R u100 Z2685 100),(R Z3943 u20 20)⟩,⟨Z721,(R Z1657 u92 92),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4024 u20 20) u43 43)⟩,⟨(R Z959 u20 20),(R u37 Z1959 37),Z3501,(R Z4126 u43 43)⟩⟩,⟨⟨(R u65 Z128 65),Z1231,Z2426,Z3878⟩,⟨Z542,Z1542,Z2768,(R Z3963 u20 20)⟩,⟨Z777,Z1765,(R (R Z3180 u58 58) u64 64),Z4043⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2045,Z3575,Z4146⟩⟩,⟨⟨(R u100 Z187 100),(R (R (R Z1336 u89 89) u92 92) u122 122),(R u57 Z2490 57),Z3903⟩,⟨(R (R Z614 u92 92) u108 108),Z1566,Z2811,Z3983⟩,⟨Z819,(R (R u100 Z1869 100) u108 108),(R (R Z3236 u59 59) u64 64),Z4063⟩,⟨(R u85 Z1103 85),(R u44 (R u42 Z2121 42) 44),Z3668,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1157 85),Z2339,Z3810⟩,⟨Z406,(R u85 Z1481 85),(R Z2618 u59 59),(R (R Z3930 u12 12) u43 43)⟩,⟨Z694,(R Z1629 u64 64),Z2906,Z4008⟩,⟨Z922,(R u37 Z1913 37),Z3328,Z4090⟩⟩,⟨⟨(R u65 Z70 65),Z1214,Z2402,Z3859⟩,⟨Z496,Z1520,(R Z2695 u124 124),Z3947⟩,⟨Z728,(R u37 (R u1 Z1672 1) 37),(R u123 (R u121 Z3039 121) 123),(R Z4028 u20 20)⟩,⟨Z972,(R u37 Z1972 37),Z3524,(R Z4131 u43 43)⟩⟩,⟨⟨Z172,(R u57 Z1248 57),Z2465,Z3882⟩,⟨Z546,Z1547,Z2778,Z3967⟩,⟨Z791,(R u100 Z1799 100),Z3199,Z4048⟩,⟨(R u85 Z1064 85),(R u100 Z2050 100),Z3591,Z4150⟩⟩,⟨⟨Z291,Z1341,Z2554,(R Z3909 u48 48)⟩,⟨Z618,Z1573,Z2823,Z3987⟩,⟨Z824,(R u37 (R Z1888 u5 5) 37),Z3299,(R Z4069 u43 43)⟩,⟨(R u85 Z1107 85),(R (R u42 Z2142 42) u58 58),Z3710,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1167 85),Z2358,Z3823⟩,⟨(R u65 Z443 65),Z1503,(R u60 Z2649 60),(R Z3934 u12 12)⟩,⟨Z700,Z1634,Z2910,Z4014⟩,⟨Z927,(R u101 Z1936 101),Z3412,Z4095⟩⟩,⟨⟨(R u1 Z103 1),Z1219,Z2412,Z3864⟩,⟨(R Z507 u106 106),Z1532,(R u37 (R u21 Z2720 21) 37),Z3953⟩,⟨Z748,(R u101 (R u65 Z1698 65) 101),(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64),(R Z4033 u20 20)⟩,⟨Z1021,(R u101 Z1996 101),Z3547,(R Z4135 u48 48)⟩⟩,⟨⟨(R u100 Z177 100),Z1290,Z2475,(R Z3895 u12 12)⟩,⟨Z556,Z1554,Z2793,Z3973⟩,⟨Z809,Z1817,(R (R Z3206 u122 122) u125 125),Z4052⟩,⟨(R u85 Z1069 85),(R u100 Z2055 100),Z3616,Z4158⟩⟩,⟨⟨Z309,(R Z1363 u59 59),Z2579,Z3916⟩,⟨Z648,Z1584,Z2840,Z3991⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1892 101),Z3306,Z4073⟩,⟨(R u85 Z1112 85),(R (R Z2218 u105 105) u108 108),Z3752,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1140 21),(R u101 Z2304 101),Z3780⟩,⟨Z353,Z1395,(R (R Z2591 u113 113) u122 122),(R Z3921 u12 12)⟩,⟨Z663,Z1600,Z2863,(R Z4000 u48 48)⟩,⟨Z883,(R u101 Z1901 101),Z3318,(R Z4083 u43 43)⟩⟩,⟨⟨(R u65 Z62 65),Z1190,Z2371,Z3829⟩,⟨Z476,Z1512,(R u100 Z2679 100),Z3940⟩,⟨Z715,(R Z1653 u92 92),(R u57 Z2926 57),(R Z4019 u20 20)⟩,⟨Z954,(R u101 Z1941 101),Z3488,Z4102⟩⟩,⟨⟨(R u65 Z125 65),Z1227,Z2417,Z3875⟩,⟨(R (R Z534 u12 12) u43 43),Z1539,Z2765,Z3960⟩,⟨Z773,(R u100 Z1751 100),(R u57 Z3118 57),(R Z4040 u43 43)⟩,⟨(R Z1039 u92 92),(R (R Z2033 u36 36) u48 48),Z3570,Z4141⟩⟩,⟨⟨Z184,(R Z1314 u58 58),(R Z2484 u108 108),(R Z3900 u20 20)⟩,⟨Z596,Z1561,Z2803,Z3980⟩,⟨Z815,(R (R u100 Z1866 100) u108 108),(R (R Z3232 u59 59) u64 64),Z4059⟩,⟨(R u21 Z1080 21),(R u57 (R u42 Z2074 42) 57),Z3645,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1144 21),Z2329,Z3787⟩,⟨Z403,(R u21 Z1449 21),Z2607,(R Z3925 u12 12)⟩,⟨(R Z669 u69 69),Z1606,(R Z2884 u64 64),Z4004⟩,⟨(R Z906 u20 20),(R u37 Z1908 37),Z3325,Z4087⟩⟩,⟨⟨(R u65 Z66 65),Z1202,(R Z2381 u106 106),Z3837⟩,⟨Z486,Z1516,Z2686,Z3944⟩,⟨Z723,(R Z1658 u92 92),(R u123 (R u121 Z3036 121) 123),(R (R Z4025 u20 20) u48 48)⟩,⟨Z967,(R u37 Z1960 37),Z3517,(R Z4127 u43 43)⟩⟩,⟨⟨(R u65 Z129 65),Z1232,Z2427,Z3879⟩,⟨Z543,Z1544,Z2770,Z3964⟩,⟨Z779,(R (R Z1787 u36 36) u43 43),(R (R Z3181 u58 58) u64 64),Z4044⟩,⟨(R u85 Z1060 85),Z2046,Z3577,Z4147⟩⟩,⟨⟨Z261,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2541,Z3904⟩,⟨(R (R Z615 u92 92) u108 108),Z1569,Z2813,Z3984⟩,⟨Z820,(R (R u100 Z1870 100) u108 108),(R Z3261 u125 125),Z4064⟩,⟨(R u85 Z1104 85),(R u44 (R u42 Z2128 42) 44),Z3670,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1158 85),(R u42 Z2346 42),Z3816⟩,⟨(R u1 Z408 1),(R u85 Z1487 85),(R Z2643 u113 113),(R (R Z3931 u12 12) u48 48)⟩,⟨Z695,(R Z1630 u64 64),Z2907,Z4009⟩,⟨Z923,(R u101 Z1932 101),Z3331,Z4091⟩⟩,⟨⟨(R u65 Z71 65),Z1215,(R (R Z2404 u43 43) u48 48),Z3860⟩,⟨Z497,Z1527,Z2700,Z3948⟩,⟨Z730,(R u37 (R u1 Z1677 1) 37),(R u123 (R u121 Z3040 121) 123),(R Z4029 u20 20)⟩,⟨Z985,(R u101 Z1986 101),Z3525,(R Z4132 u43 43)⟩⟩,⟨⟨(R u100 Z174 100),(R u57 Z1251 57),Z2469,Z3883⟩,⟨Z547,Z1550,Z2790,Z3968⟩,⟨Z804,(R u100 Z1800 100),Z3200,Z4049⟩,⟨(R u85 Z1065 85),Z2051,Z3596,Z4152⟩⟩,⟨⟨(R Z296 u69 69),Z1346,(R Z2562 u58 58),Z3911⟩,⟨Z621,Z1580,Z2824,Z3988⟩,⟨Z827,(R u101 Z1889 101),Z3300,(R Z4070 u48 48)⟩,⟨(R u85 Z1108 85),(R u123 Z2213 123),Z3713,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1168 85),Z2359,Z3825⟩,⟨(R (R Z455 u89 89) u105 105),Z1504,(R u60 Z2652 60),(R Z3935 u12 12)⟩,⟨Z704,Z1640,Z2911,Z4015⟩,⟨Z929,(R u101 Z1937 101),Z3427,Z4096⟩⟩,⟨⟨(R u1 Z104 1),Z1221,Z2413,Z3866⟩,⟨(R Z510 u106 106),Z1533,(R u101 (R u85 Z2736 85) 101),Z3954⟩,⟨Z749,Z1712,(R u57 Z3106 57),Z4034⟩,⟨Z1034,(R u101 Z1997 101),Z3563,(R Z4136 u48 48)⟩⟩,⟨⟨Z178,(R Z1310 u58 58),Z2476,Z3896⟩,⟨Z559,Z1557,Z2794,Z3974⟩,⟨Z810,(R u100 Z1845 100),(R (R Z3207 u122 122) u125 125),(R Z4055 u43 43)⟩,⟨(R u85 Z1073 85),(R u100 Z2056 100),Z3617,Z4159⟩⟩,⟨⟨Z333,(R Z1364 u59 59),Z2586,Z3917⟩,⟨Z651,Z1587,Z2842,Z3992⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1894 101),Z3310,Z4074⟩,⟨Z1129,Z2276,Z3756,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u21 Z1141 21),(R u101 Z2311 101),Z3782⟩,⟨Z400,(R u60 Z1398 60),Z2594,(R (R Z3922 u12 12) u20 20)⟩,⟨(R Z665 u69 69),Z1601,Z2866,Z4001⟩,⟨Z901,(R u101 (R Z1904 u69 69) 101),Z3321,(R Z4084 u43 43)⟩⟩,⟨⟨(R u65 Z63 65),Z1191,Z2375,Z3830⟩,⟨(R u42 Z478 42),Z1513,Z2680,Z3941⟩,⟨Z719,(R Z1654 u92 92),(R u57 Z2927 57),(R Z4020 u20 20)⟩,⟨Z956,Z1957,Z3491,(R (R Z4124 u43 43) u48 48)⟩⟩,⟨⟨(R u65 Z126 65),Z1229,Z2418,Z3876⟩,⟨Z539,Z1540,Z2766,Z3961⟩,⟨Z775,(R u100 Z1754 100),Z3158,(R Z4041 u48 48)⟩,⟨(R Z1040 u92 92),(R u100 Z2042 100),Z3572,Z4143⟩⟩,⟨⟨(R u100 Z185 100),Z1331,(R Z2486 u108 108),Z3901⟩,⟨(R Z612 u92 92),Z1562,Z2804,(R Z3981 u20 20)⟩,⟨Z816,(R u100 Z1867 100),(R (R Z3233 u59 59) u64 64),Z4060⟩,⟨(R u21 Z1083 21),(R u44 (R u42 Z2118 42) 44),Z3663,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1154,(R u42 Z2335 42),Z3789⟩,⟨Z404,Z1470,(R Z2615 u59 59),(R Z3926 u12 12)⟩,⟨(R Z670 u69 69),Z1608,(R Z2885 u64 64),Z4006⟩,⟨Z920,(R u37 Z1910 37),Z3326,Z4088⟩⟩,⟨⟨(R u65 Z68 65),(R Z1205 u20 20),Z2382,Z3854⟩,⟨Z488,Z1518,(R u100 Z2689 100),Z3945⟩,⟨Z724,Z1659,(R u123 (R u121 Z3037 121) 123),(R Z4026 u20 20)⟩,⟨Z969,(R u37 Z1961 37),Z3519,(R Z4128 u43 43)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1239 57),Z2432,Z3880⟩,⟨Z544,Z1545,Z2771,Z3965⟩,⟨Z780,(R u100 Z1796 100),(R Z3183 u58 58),Z4045⟩,⟨(R u85 Z1061 85),(R u100 Z2048 100),Z3579,Z4148⟩⟩,⟨⟨Z262,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2545,Z3905⟩,⟨(R (R Z616 u92 92) u108 108),Z1571,Z2814,Z3985⟩,⟨Z821,(R u37 Z1873 37),Z3293,Z4065⟩,⟨(R u85 Z1105 85),(R u44 (R u42 Z2130 42) 44),Z3690,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1159 85),(R u42 Z2348 42),Z3817⟩,⟨(R u65 Z434 65),Z1500,Z2647,(R Z3932 u12 12)⟩,⟨Z697,(R Z1631 u64 64),Z2908,Z4010⟩,⟨Z924,(R u101 Z1933 101),Z3339,Z4092⟩⟩,⟨⟨Z87,Z1217,Z2409,Z3861⟩,⟨Z499,Z1529,(R u37 (R u21 Z2710 21) 37),(R Z3951 u43 43)⟩,⟨Z731,(R u37 (R u1 Z1678 1) 37),(R u123 (R u121 Z3041 121) 123),(R Z4030 u20 20)⟩,⟨Z988,(R u101 Z1987 101),Z3540,(R Z4133 u48 48)⟩⟩,⟨⟨Z175,Z1288,Z2470,Z3884⟩,⟨Z548,Z1551,Z2791,(R Z3971 u43 43)⟩,⟨Z807,(R u100 Z1801 100),Z3204,Z4050⟩,⟨(R u85 Z1066 85),Z2052,Z3614,Z4153⟩⟩,⟨⟨(R Z298 u69 69),Z1349,(R Z2563 u58 58),Z3913⟩,⟨Z622,Z1582,Z2829,Z3989⟩,⟨Z830,(R u101 Z1890 101),Z3304,Z4071⟩,⟨(R u85 Z1109 85),Z2214,Z3715,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1169 85),Z2365,Z3826⟩,⟨Z459,Z1507,(R u60 Z2658 60),(R Z3936 u12 12)⟩,⟨Z707,Z1646,(R u57 Z2923 57),Z4016⟩,⟨Z930,(R u101 Z1938 101),Z3428,Z4099⟩⟩,⟨⟨(R u65 Z116 65),Z1223,Z2414,Z3868⟩,⟨Z512,Z1536,(R u101 (R u85 Z2742 85) 101),Z3956⟩,⟨Z751,(R u42 Z1729 42),(R u57 Z3111 57),Z4035⟩,⟨(R Z1036 u92 92),(R u101 Z1998 101),Z3564,(R Z4137 u48 48)⟩⟩,⟨⟨Z181,(R Z1311 u58 58),Z2477,Z3897⟩,⟨Z564,Z1558,Z2796,Z3976⟩,⟨Z812,(R u100 Z1850 100),(R (R Z3209 u122 122) u125 125),(R Z4056 u48 48)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2057,Z3619,Z4160⟩⟩,⟨⟨Z334,(R Z1365 u59 59),(R (R Z2588 u113 113) u122 122),(R Z3918 u12 12)⟩,⟨Z654,Z1588,Z2856,(R Z3997 u43 43)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1895 101),(R Z3312 u124 124),Z4075⟩,⟨(R u21 Z1130 21),(R u37 Z2278 37),Z3763,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1142 21),(R u101 Z2317 101),Z3783⟩,⟨Z401,(R u60 Z1401 60),Z2598,(R Z3923 u12 12)⟩,⟨(R Z666 u69 69),Z1603,(R Z2880 u64 64),Z4002⟩,⟨Z903,Z1905,Z3322,(R Z4085 u48 48)⟩⟩,⟨⟨(R u65 Z64 65),Z1197,(R Z2378 u106 106),Z3833⟩,⟨(R u42 Z479 42),Z1514,(R u100 Z2683 100),Z3942⟩,⟨Z720,(R Z1655 u92 92),(R u57 Z2928 57),(R Z4021 u20 20)⟩,⟨(R Z957 u20 20),Z1958,Z3500,(R Z4125 u43 43)⟩⟩,⟨⟨(R u65 Z127 65),Z1230,Z2421,Z3877⟩,⟨Z541,Z1541,Z2767,Z3962⟩,⟨Z776,(R Z1763 u106 106),(R (R Z3179 u58 58) u64 64),Z4042⟩,⟨(R Z1041 u92 92),(R u100 Z2043 100),Z3574,Z4144⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1335 u89 89) u92 92),(R Z2487 u108 108),Z3902⟩,⟨(R Z613 u108 108),Z1563,Z2806,(R Z3982 u20 20)⟩,⟨Z818,(R (R u100 Z1868 100) u108 108),(R (R Z3234 u59 59) u64 64),Z4061⟩,⟨(R u21 Z1085 21),(R u44 (R u42 Z2119 42) 44),Z3665,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1156 85),(R u42 Z2336 42),Z3792⟩,⟨Z405,(R u85 Z1475 85),(R Z2616 u59 59),(R Z3927 u12 12)⟩,⟨Z671,(R Z1628 u64 64),Z2901,Z4007⟩,⟨Z921,(R u37 Z1911 37),Z3327,Z4089⟩⟩,⟨⟨(R u65 Z69 65),Z1213,Z2398,Z3858⟩,⟨Z491,Z1519,(R u100 Z2692 100),Z3946⟩,⟨Z725,(R u37 (R u1 Z1666 1) 37),(R u123 (R u121 Z3038 121) 123),(R Z4027 u20 20)⟩,⟨Z970,(R u37 Z1969 37),Z3521,(R Z4129 u43 43)⟩⟩,⟨⟨Z139,(R u57 Z1242 57),Z2434,Z3881⟩,⟨Z545,Z1546,Z2776,Z3966⟩,⟨Z785,(R u100 Z1797 100),(R (R Z3184 u58 58) u64 64),Z4046⟩,⟨(R u85 Z1062 85),(R u100 Z2049 100),Z3589,Z4149⟩⟩,⟨⟨Z288,(R (R Z1339 u89 89) u122 122),Z2551,(R Z3908 u43 43)⟩,⟨(R (R Z617 u92 92) u108 108),Z1572,Z2815,Z3986⟩,⟨Z822,(R u37 Z1875 37),Z3298,Z4066⟩,⟨(R u85 Z1106 85),(R u42 Z2135 42),Z3708,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1166 85),Z2349,Z3820⟩,⟨(R u65 Z437 65),Z1501,Z2648,(R Z3933 u12 12)⟩,⟨Z698,(R Z1632 u64 64),Z2909,Z4013⟩,⟨Z925,(R u101 Z1934 101),Z3341,Z4094⟩⟩,⟨⟨(R u1 Z102 1),Z1218,Z2411,Z3862⟩,⟨Z502,Z1530,(R u37 (R u21 Z2716 21) 37),(R Z3952 u48 48)⟩,⟨Z747,(R u101 (R u65 Z1692 65) 101),(R u60 (R u44 Z3072 44) 60),(R Z4032 u20 20)⟩,⟨Z1019,(R u101 Z1995 101),Z3546,(R Z4134 u48 48)⟩⟩,⟨⟨(R u100 Z176 100),Z1289,Z2471,Z3886⟩,⟨Z551,Z1553,Z2792,(R Z3972 u48 48)⟩,⟨Z808,Z1809,(R (R Z3205 u122 122) u125 125),Z4051⟩,⟨(R u85 Z1068 85),(R u100 Z2054 100),Z3615,Z4155⟩⟩,⟨⟨Z308,Z1362,(R Z2565 u58 58),Z3914⟩,⟨Z645,Z1583,Z2838,Z3990⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1891 101),Z3305,Z4072⟩,⟨(R u85 Z1111 85),(R u123 Z2216 123),Z3735,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1171 85),Z2369,Z3827⟩,⟨Z465,Z1510,(R u100 Z2676 100),(R Z3938 u12 12)⟩,⟨Z709,Z1647,(R u57 Z2924 57),(R Z4017 u20 20)⟩,⟨Z932,(R u101 Z1939 101),Z3458,Z4100⟩⟩,⟨⟨(R u65 Z117 65),Z1225,Z2415,Z3873⟩,⟨Z524,Z1537,Z2753,Z3957⟩,⟨Z759,(R u42 Z1732 42),(R u57 Z3112 57),Z4036⟩,⟨(R Z1037 u92 92),Z2011,Z3566,(R Z4139 u48 48)⟩⟩,⟨⟨(R u100 Z182 100),(R Z1312 u58 58),(R Z2482 u108 108),Z3898⟩,⟨Z592,Z1559,Z2797,Z3977⟩,⟨Z813,(R u100 Z1851 100),(R Z3210 u122 122),Z4057⟩,⟨(R u21 Z1077 21),Z2061,Z3620,Z4161⟩⟩,⟨⟨(R Z349 u69 69),(R Z1366 u59 59),(R (R Z2589 u113 113) u122 122),(R Z3919 u12 12)⟩,⟨Z657,Z1591,Z2858,(R Z3998 u43 43)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1896 101),(R Z3315 u124 124),Z4077⟩,⟨(R u21 Z1131 21),(R u37 Z2290 37),Z3776,(R u21 Z1131 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
