import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2743082 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 17046683715) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557171361) (lf 66528037642341)) (node (node (lf 24740957921293) (lf 3309933) (lf 24740957921293) (lf 24740957921293)) (lf 11611185293) (lf 5436448837) (lf 140203907735783)) (node (node (lf 5838725143) (lf 100066027552796) (lf 5838725143) (lf 5838725143)) (lf 92484965266054652776169490) (lf 6107586579) (lf 8523833403)) (node (node (lf 105014166282395) (lf 11274993704) (lf 105014166282395) (lf 105014166282395)) (lf 106115557187741) (lf 69825364418591) (lf 3244301))) (node (node (node (lf 4630618117) (lf 3244363) (lf 4630618117) (lf 4630618117)) (node (lf 100616656707719) (lf 136354475212896) (lf 100616656707719) (lf 100616656707719)) (lf 811075) (lf 132506789388457)) (node (node (lf 96217938927759) (lf 3539315) (lf 96217938927759) (lf 96217938927759)) (lf 16040468655) (lf 8707854109071898083468) (lf 62129856946225)) (node (node (lf 2214780937) (lf 98966650126366) (lf 2214780937) (lf 2214780937)) (lf 1499191) (lf 991319) (lf 139104060407996)) (node (node (lf 6509830175) (lf 125356405981236) (lf 6509830175) (lf 6509830175)) (lf 9298023808194401632412) (lf 12986944728738600452128) (lf 3440925))) (node (node (node (lf 4764803079) (lf 3539287) (lf 4764803079) (lf 4764803079)) (node (lf 101716168319113) (lf 16108052592) (lf 101716168319113) (lf 101716168319113)) (lf 47834057990151) (lf 1941613)) (node (node (lf 7674638256168252850316) (lf 3506557) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695672337) (lf 13893165199) (lf 958563)) (node (node (lf 102815008776339) (lf 12080021539) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184565) (lf 68725718491165) (lf 141304358969537)) (node (node (lf 123708011454623) (lf 15772074038) (lf 123708011454623) (lf 123708011454623)) (lf 69823216672799) (lf 106993846205060452603936802) (lf 3457321))) (node (node (node (lf 1140924423) (lf 3195235) (lf 1140924423) (lf 1140924423)) (lf 1925295) (lf 127557309071496) (lf 139104127590573)) (node (node (lf 3556941829) (lf 9664225296) (lf 3556941829) (lf 3556941829)) (lf 132503030833321) (lf 14027448465) (lf 2089209)) (node (node (lf 121506572230797) (lf 15436374118) (lf 121506572230797) (lf 121506572230797)) (lf 68723839311931) (lf 123709890863261) (lf 3162371)) (node (node (lf 55528894308389) (lf 139650862661696) (lf 55528894308389) (lf 55528894308389)) (lf 9371810785588751548590) (lf 1062977070777794724) (lf 3391797)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 15435874390) (lf 30239724216359) (lf 30239724216359)) (lf 106115288670369) (lf 13282160193960349040680)) (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 7315497029) (lf 140203907735727)) (node (node (lf 47830836371475) (lf 10469687324) (lf 47830836371475) (lf 47830836371475)) (lf 11363716799950764785700) (lf 1802388) (lf 14020088513050675347548)) (node (node (lf 7010483411371519295630) (lf 11275165736) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139100906021021) (lf 105785658223678075989245982) (lf 3358995))) (node (node (node (lf 78582687194285503361908741) (lf 3440973) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 8486285992611741450374) (lf 15301697636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55530505150469) (lf 16712081641)) (node (node (lf 113811198828687) (lf 3424633) (lf 113811198828687) (lf 113811198828687)) (lf 16040583343) (lf 7449747535) (lf 13577312605488510795824)) (node (node (lf 172041) (lf 10603905054) (lf 172041) (lf 172041)) (lf 1396146124410372118) (lf 6241869907) (lf 1720444884832075870)) (node (node (lf 6509830173) (lf 131953475846196) (lf 6509830173) (lf 6509830173)) (lf 69823350956091) (lf 141302345490593) (lf 3408159))) (node (node (node (lf 4765048839) (lf 3178845) (lf 4765048839) (lf 4765048839)) (node (lf 8560118009301034123428) (lf 16913358972) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15503843527) (lf 68727060930637)) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (lf 62126769446929) (lf 8781650092566125265038) (lf 1007699)) (node (node (lf 981886983952621714) (lf 12885426211) (lf 981886983952621714) (lf 981886983952621714)) (lf 1116998273120780468) (lf 12839492372788972978204) (lf 141304224751857)) (node (node (lf 864779649745649808) (lf 139650191573046) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115691405495) (lf 59930162274341) (lf 3195179))) (node (node (node (lf 2751602697) (lf 3424613) (lf 2751602697) (lf 2751602697)) (lf 3288703013) (lf 12175328519692063703106) (lf 9298226494919463764140)) (node (node (lf 12147925139) (lf 125353990062096) (lf 12147925139) (lf 12147925139)) (lf 106114751733905) (lf 15101206733) (lf 2089143)) (node (node (lf 121508719730829) (lf 16107462768) (lf 121508719730829) (lf 121508719730829)) (lf 35738221977645) (lf 16980353181) (lf 3252619)) (node (node (lf 55528894275589) (lf 15033983072) (lf 55528894275589) (lf 55528894275589)) (lf 11806208975238779502624) (lf 13208364209916567371814) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 56627600613383) (lf 16643981398) (lf 56627600613383) (lf 56627600613383)) (lf 9445602264933595545760) (lf 136905372803303)) (node (node (lf 918828892453707908) (lf 3457393) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243495) (lf 14832771277) (lf 131407143362735)) (node (node (lf 100615985488019) (lf 10469859356) (lf 100615985488019) (lf 100615985488019)) (lf 103916265447573) (lf 6376054867) (lf 114852565098911132447113276)) (node (node (lf 8191210140627843072142) (lf 138549740404776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557073053) (lf 123710025097375) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3227987) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 138553766936676) (lf 26940786663433) (lf 26940786663433)) (lf 13758931077) (lf 9150666052579048063144)) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 5302181903) (lf 141303419347121)) (node (node (lf 32437673631771) (lf 10604077086) (lf 32437673631771) (lf 32437673631771)) (lf 855785096552431766) (lf 14832853147) (lf 14093884496544365527102)) (node (node (lf 6509830161) (lf 105565330604086) (lf 6509830161) (lf 6509830161)) (lf 35738356146207) (lf 141302345375905) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3342685) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034107016) (lf 138554572243056) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277897) (lf 110016382146554406048989228)) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 62128917192781) (lf 679987)) (node (node (lf 51129237020685) (lf 1597603) (lf 51129237020685) (lf 51129237020685)) (lf 4094124083) (lf 123709890977949) (lf 141304224686273)) (node (node (lf 417827) (lf 123158187999296) (lf 417827) (lf 417827)) (lf 106115691372703) (lf 107598678076773038304034852) (lf 3326251))) (node (node (node (lf 11342520455) (lf 3408231) (lf 11342520455) (lf 11342520455)) (lf 7315234853) (lf 1925325) (lf 62129856897071)) (node (node (lf 12147925125) (lf 136349106503696) (lf 12147925125) (lf 12147925125)) (lf 7084346957107568115856) (lf 123709085556881) (lf 17249018089)) (node (node (lf 8117414157133615939724) (lf 16912769148) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723839311917) (lf 69825498701915) (lf 3350935)) (node (node (lf 95119098552453) (lf 15436636262) (lf 95119098552453) (lf 95119098552453)) (lf 1441187619047604256) (lf 1071984270166769830) (lf 3473719)))) (node (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 126458870415456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1597507) (lf 136904835915945)) (node (node (lf 9961593105863934074886) (lf 3391859) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449600047) (lf 15906480325) (lf 9372026984762365821102)) (node (node (lf 100066162565254) (lf 138548935098396) (lf 100066162565254) (lf 100066162565254)) (lf 103366442524820) (lf 5839052823) (lf 139104127525053)) (node (node (lf 18144022470673) (lf 12080144436) (lf 18144022470673) (lf 18144022470673)) (lf 139100905971885) (lf 1144036915530023070) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3408215) (lf 13221798021) (lf 13221798021)) (node (lf 10920940892388331929608) (lf 136354877866086) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 15369609413) (lf 876643)) (node (node (lf 97317584773257) (lf 3391869) (lf 97317584773257) (lf 97317584773257)) (lf 35737416605737) (lf 14966989007) (lf 9445818464107209818288)) (node (node (lf 10404369013426501148690) (lf 138549069316126) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115288719529) (lf 68725987057755) (lf 141304359002337)) (node (node (lf 106113677910173) (lf 123157516910646) (lf 106113677910173) (lf 106113677910173)) (lf 69823216705591) (lf 9445746397716005126304) (lf 3227943))) (node (node (node (lf 11208417415) (lf 3342687) (lf 11208417415) (lf 11208417415)) (node (lf 1417379) (lf 139654889193596) (lf 1417379) (lf 1417379)) (lf 127557309087940) (lf 132507057823949)) (node (node (lf 1946329107) (lf 92368640737296) (lf 1946329107) (lf 1946329107)) (lf 132504104607919) (lf 12396644407632502292496) (lf 8121131061)) (node (node (lf 85837127663781805736230924) (lf 15033720928) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819325083) (lf 15101305037) (lf 141303956119745)) (node (node (lf 1351717) (lf 15772155968) (lf 1351717) (lf 1351717)) (lf 140200686117023) (lf 129757943210180) (lf 3178801))) (node (node (node (lf 11342585993) (lf 3539303) (lf 11342585993) (lf 11342585993)) (lf 12685025453) (lf 1794243) (lf 69826438291503)) (node (node (lf 3691175955) (lf 10469269532) (lf 3691175955) (lf 3691175955)) (lf 3959857203) (lf 132506252353681) (lf 8523849851)) (node (node (lf 86440483642843358226989070) (lf 100066832859176) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 68723570810909) (lf 69825364451415) (lf 3522821)) (node (node (lf 99517413499013) (lf 16643981379) (lf 99517413499013) (lf 99517413499013)) (lf 106115691389089) (lf 57731273498665) (lf 3211583))))) (node (node (node (node (node (lf 155655) (lf 3440961) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 17047249022) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197728441) (lf 62129454227497)) (node (node (lf 42333143965709) (lf 3342701) (lf 42333143965709) (lf 42333143965709)) (lf 15906218149) (lf 6241787981) (lf 132507192058063)) (node (node (lf 3691175943) (lf 105563585773596) (lf 3691175943) (lf 3691175943)) (lf 1482805) (lf 12470404365078690807826) (lf 8255135803)) (node (node (lf 122606352326811) (lf 123156577386536) (lf 122606352326811) (lf 122606352326811)) (lf 139101174472891) (lf 69825364353055) (lf 3211535))) (node (node (node (lf 2483200005) (lf 3260747) (lf 2483200005) (lf 2483200005)) (node (lf 127005875314855) (lf 138553498501216) (lf 127005875314855) (lf 127005875314855)) (lf 1614019) (lf 16712016101)) (node (node (lf 113810124972175) (lf 3252619) (lf 113810124972175) (lf 113810124972175)) (lf 11745419407) (lf 1695823) (lf 62129722695729)) (node (node (lf 270359) (lf 100066161770526) (lf 270359) (lf 270359)) (lf 34638307680295) (lf 991329) (lf 1153060608667254972)) (node (node (lf 35736342749201) (lf 126455917625396) (lf 35736342749201) (lf 35736342749201)) (lf 1564735) (lf 141302345490653) (lf 3490077))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160357) (lf 16643981419) (lf 128105521160357) (lf 128105521160357)) (lf 56630687883271) (lf 68727060930661)) (node (node (lf 7674638256168252850312) (lf 3539325) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416572945) (lf 16040845519) (lf 958547)) (node (node (lf 120407194820755) (lf 12080930868) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280873) (lf 12839492374438441861196) (lf 141304358904033)) (node (node (lf 123705863938193) (lf 131953610063926) (lf 123705863938193) (lf 123705863938193)) (lf 69823216607263) (lf 1876069) (lf 3506473))) (node (node (node (lf 2751537159) (lf 3342691) (lf 2751537159) (lf 2751537159)) (lf 1532067) (lf 647245) (lf 9298240007368016167084)) (node (node (lf 29139004465157) (lf 13087408144) (lf 29139004465157) (lf 29139004465157)) (lf 106114751766673) (lf 132506252353743) (lf 2040039)) (node (node (lf 121508719730843) (lf 1925155) (lf 121508719730843) (lf 121508719730843)) (lf 33539064504349) (lf 139103322218653) (lf 3187075)) (node (node (lf 55528088969221) (lf 704579) (lf 55528088969221) (lf 55528088969221)) (lf 9371806279240076607646) (lf 1892455) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 876630) (lf 56628003282983) (lf 56628003282983)) (lf 141300197695665) (lf 136904835916005)) (node (node (lf 112710479126669) (lf 3375473) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 5167947789) (lf 132507191861423)) (node (node (lf 47832446984211) (lf 123155772080156) (lf 47832446984211) (lf 47832446984211)) (lf 11363716799950764785684) (lf 1605780) (lf 14020088513050675347516)) (node (node (lf 8191075032088930599054) (lf 15771959336) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557138605) (lf 140202833862875) (lf 3490067))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 15772450916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1459208065340948484) (lf 136905372803241)) (node (node (lf 927828394321764486) (lf 3449251) (lf 927828394321764486) (lf 927828394321764486)) (lf 16040452239) (lf 5436465167) (lf 13577312605488242360368)) (node (node (lf 1261025489326342152) (lf 123155906297886) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 1396149973036613654) (lf 6376087635) (lf 1720444884832075838)) (node (node (lf 35736342732817) (lf 136351522422836) (lf 35736342732817) (lf 35736342732817)) (lf 35738356211759) (lf 141302345474257) (lf 3490079))) (node (node (node (lf 9597689991) (lf 3195229) (lf 9597689991) (lf 9597689991)) (node (lf 8560081976655523119240) (lf 17046683755) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13893165191) (lf 68727060930605)) (node (node (lf 5570207763) (lf 3441023) (lf 5570207763) (lf 5570207763)) (lf 91882494649641645491191848) (lf 1712209) (lf 1007667)) (node (node (lf 1286173) (lf 12886237248) (lf 1286173) (lf 1286173)) (lf 1116998273120780456) (lf 12839492374438441746460) (lf 141304224751841)) (node (node (lf 1335331) (lf 12885450816) (lf 1335331) (lf 1335331)) (lf 106115691405471) (lf 107598678076773038304280644) (lf 3244331))) (node (node (node (lf 9740061023700435124228) (lf 3457381) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4094042157) (lf 1695949) (lf 1957999)) (node (node (lf 99516339626117) (lf 126453501706256) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607913) (lf 16174948557) (lf 1892535)) (node (node (lf 6936696433977169445004) (lf 16643981347) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738221977629) (lf 139103053652125) (lf 3293443)) (node (node (lf 88253503491431971867082756) (lf 15301640259) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441187619047702576) (lf 13208337187768711561254) (lf 3359031)))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 16912449622) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933595480224) (lf 16175145191)) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (lf 3154436111) (lf 15906513101) (lf 140203773255855)) (node (node (lf 100615985488007) (lf 15771861020) (lf 100615985488007) (lf 100615985488007)) (lf 101716973625493) (lf 5839151175) (lf 14020088509751603462204)) (node (node (lf 8191210140077751713934) (lf 139649252048936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139101174472877) (lf 140202833862815) (lf 3424537))) (node (node (node (lf 10000375941) (lf 3277139) (lf 10000375941) (lf 10000375941)) (node (lf 10920688686960707141640) (lf 139653278580836) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1876165) (lf 1925227)) (node (node (lf 82209907429028706310520840) (lf 3187075) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 62125695688745) (lf 7449862223) (lf 9445818464107210014928)) (node (node (lf 50029859676187) (lf 15771877406) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719541) (lf 14967070875) (lf 1153061708313116862)) (node (node (lf 6510092321) (lf 12214362166) (lf 6510092321) (lf 6510092321)) (lf 69823350956079) (lf 1153045214564942032) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3211615) (lf 10134610055) (lf 10134610055)) (node (lf 385069) (lf 139654083887216) (lf 385069) (lf 385069)) (lf 14027382921) (lf 110016824881924623630434348)) (node (node (lf 10403111059) (lf 85771570872336) (lf 10403111059) (lf 10403111059)) (lf 97318524493969) (lf 62127843418129) (lf 13651140117477859147826)) (node (node (lf 51131384569869) (lf 704547) (lf 51131384569869) (lf 51131384569869)) (lf 8254906427) (lf 16980353243) (lf 141304224555201)) (node (node (lf 811043) (lf 125357211287616) (lf 811043) (lf 811043)) (lf 140200686117047) (lf 130307766132933) (lf 3391789))) (node (node (node (lf 92918464454789) (lf 3424615) (lf 92918464454789) (lf 92918464454789)) (lf 7315365933) (lf 1695939) (lf 69826572574799)) (node (node (lf 810733704834072708) (lf 138548129792016) (lf 810733704834072708) (lf 810733704834072708)) (lf 8855301943827497320616) (lf 16175079633) (lf 17249018041)) (node (node (lf 8117414157133615890572) (lf 17046683683) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311901) (lf 69825498701911) (lf 3416479)) (node (node (lf 99517145063557) (lf 1925187) (lf 99517145063557) (lf 99517145063557)) (lf 1441187618913386528) (lf 1908841) (lf 3506487)))) (node (node (node (node (lf 873787397950718084) (lf 3342663) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 15033262176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 565315) (lf 15638257833)) (node (node (lf 87420906365063) (lf 3424627) (lf 87420906365063) (lf 87420906365063)) (lf 91277957943850287122137102) (lf 15906611405) (lf 9372022478413690945710)) (node (node (lf 2214780949) (lf 139648446742556) (lf 2214780949) (lf 2214780949)) (lf 101167217803412) (lf 52232641470535) (lf 140754468831452)) (node (node (lf 35736342749213) (lf 13087703092) (lf 35736342749213) (lf 35736342749213)) (lf 139100905971869) (lf 1843297) (lf 3244315))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 10920940892388331913224) (lf 138553901154406) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 15369543813) (lf 1007723)) (node (node (lf 6493974569610265067656) (lf 3416479) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941055115281) (lf 16040730831) (lf 9445818464106941382832)) (node (node (lf 87421711769747) (lf 139648580960286) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184567) (lf 68725718605853) (lf 141304359002305)) (node (node (lf 123705863954589) (lf 125356540198966) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705567) (lf 1153045214564843680) (lf 3375401))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 114362498449544) (lf 139104396091597)) (node (node (lf 3556941843) (lf 98965710602256) (lf 3556941843) (lf 3556941843)) (lf 132503030849681) (lf 12396716465226540220432) (lf 8389566565)) (node (node (lf 121506840682651) (lf 15301640227) (lf 121506840682651) (lf 121506840682651)) (lf 1548349) (lf 16980386013) (lf 141303419248833)) (node (node (lf 29140078370853) (lf 131954281152576) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309471) (lf 129757943210148) (lf 3309873))) (node (node (node (lf 756683911430455428) (lf 3178857) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686285) (lf 1925339) (lf 110620845065368920025317422)) (node (node (lf 5838659603) (lf 10940022812) (lf 5838659603) (lf 5838659603)) (lf 3557187603) (lf 8855446076609906966672) (lf 8389615707)) (node (node (lf 86441664234464075638292494) (lf 105564391079976) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 68723570745373) (lf 52232909938719) (lf 3547567)) (node (node (lf 125906229502117) (lf 16644595832) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744825) (lf 66528037642343) (lf 3277119))))) (node (node (node (node (node (lf 548883) (lf 3473729) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 15033172054) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557105825) (lf 66527500738601)) (node (node (lf 9887797121271134789636) (lf 3211631) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906349229) (lf 7315529805) (lf 132507192058031)) (node (node (lf 5838659591) (lf 10469531676) (lf 5838659591) (lf 5838659591)) (lf 33538661834789) (lf 14832672917) (lf 2072701)) (node (node (lf 105014166282391) (lf 125355600674856) (lf 105014166282391) (lf 105014166282391)) (lf 103916399665309) (lf 105784551419033653416149022) (lf 3457297))) (node (node (node (lf 4630683653) (lf 3293515) (lf 4630683653) (lf 4630683653)) (node (lf 127004935774343) (lf 139653010145376) (lf 127004935774343) (lf 127004935774343)) (lf 1630403) (lf 136904835899561)) (node (node (lf 113810124955783) (lf 3375481) (lf 113810124955783) (lf 113810124955783)) (lf 16040452263) (lf 5436465223) (lf 13577312605488510992464)) (node (node (lf 188425) (lf 105563719991326) (lf 188425) (lf 188425)) (lf 1396149973036711974) (lf 1794139) (lf 2089087)) (node (node (lf 2214830097) (lf 12080472116) (lf 2214830097) (lf 2214830097)) (lf 35738356244535) (lf 123710025212065) (lf 3522845))) (node (node (node (lf 2617434119) (lf 3391835) (lf 2617434119) (lf 2617434119)) (node (lf 101716705222793) (lf 16644923512) (lf 101716705222793) (lf 101716705222793)) (lf 12027664488512300269574) (lf 62129722662989)) (node (node (lf 7674638256168252833928) (lf 3359103) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446953) (lf 14966972559) (lf 958515)) (node (node (lf 981871590655615122) (lf 12214255651) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184553) (lf 12839366271999406604316) (lf 141304358904001)) (node (node (lf 123708011454621) (lf 136351656640566) (lf 123708011454621) (lf 123708011454621)) (lf 96111964126363120197550110) (lf 59930430972003) (lf 3522857))) (node (node (node (lf 1140924421) (lf 3375461) (lf 1140924421) (lf 1140924421)) (lf 1925307) (lf 745549) (lf 8855504637150434525356)) (node (node (lf 99516339626131) (lf 9664380944) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607917) (lf 123709085573265) (lf 2039991)) (node (node (lf 103914654638229) (lf 1925283) (lf 103914654638229) (lf 103914654638229)) (lf 68723570860085) (lf 16980353229) (lf 3195139)) (node (node (lf 55528894341157) (lf 1597526) (lf 55528894341157) (lf 55528894341157)) (lf 1581121) (lf 57731273252903) (lf 3473717)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 30239321546759) (lf 1925206) (lf 30239321546759) (lf 30239321546759)) (lf 7121298999747529801888) (lf 15638257893)) (node (node (lf 774704907479523460) (lf 3408241) (lf 774704907479523460) (lf 774704907479523460)) (lf 4228259887) (lf 7315628109) (lf 140203773452495)) (node (node (lf 47832447049751) (lf 125354795368476) (lf 47832447049751) (lf 47832447049751)) (lf 11363716796102272647188) (lf 14765555860) (lf 14020088513050675216444)) (node (node (lf 8191210140627843104918) (lf 131952670539816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 123710025195679) (lf 3293463))) (node (node (node (lf 10000343173) (lf 3211601) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 131956697071716) (lf 1384489) (lf 1384489)) (lf 1679557) (lf 16175145129)) (node (node (lf 927837191354318991) (lf 3473785) (lf 927837191354318991) (lf 927837191354318991)) (lf 8781505959783715618958) (lf 6375989319) (lf 13577312604388730732592)) (node (node (lf 1269787) (lf 125354929586206) (lf 1269787) (lf 1269787)) (lf 11437260579116744491030) (lf 104576584825608357357961242) (lf 1720444884831944766)) (node (node (lf 53330676293661) (lf 138550545711156) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 123709890896033) (lf 3522847))) (node (node (node (lf 10134560903) (lf 3277149) (lf 10134560903) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 17047576702) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15503777927) (lf 68726792429645)) (node (node (lf 82814444134824463330082835) (lf 3473791) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 91882494582086001678942224) (lf 62128917192783) (lf 811091)) (node (node (lf 51131384569883) (lf 1597475) (lf 51131384569883) (lf 51131384569883)) (lf 1116998273120764072) (lf 15101305051) (lf 141304224751809)) (node (node (lf 303139) (lf 13087801408) (lf 303139) (lf 303139)) (lf 140200686117051) (lf 107598678076773038304280612) (lf 3260715))) (node (node (node (lf 92918464454791) (lf 3539301) (lf 92918464454791) (lf 92918464454791)) (lf 7315267629) (lf 1679555) (lf 69826572574823)) (node (node (lf 10537312389) (lf 15771762704) (lf 10537312389) (lf 10537312389)) (lf 132503030800529) (lf 14027432081) (lf 2039929)) (node (node (lf 8117288054694580748428) (lf 16644333688) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311925) (lf 9298167940976811278492) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 15302418532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441187619047702560) (lf 13208364209916567142438) (lf 3408183)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 56628540137479) (lf 17046683734) (lf 56628540137479) (lf 56628540137479)) (lf 9445602264933327044768) (lf 132506789404841)) (node (node (lf 17043571204103) (lf 3539313) (lf 17043571204103) (lf 17043571204103)) (lf 7449468967) (lf 14027432077) (lf 9372026984762366017742)) (node (node (lf 86871553228934) (lf 131951865233436) (lf 86871553228934) (lf 86871553228934)) (lf 103915996881045) (lf 6376054855) (lf 141304224653501)) (node (node (lf 1318945) (lf 100067638165556) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 140202699612319) (lf 3473689))) (node (node (node (lf 11074117765) (lf 3342675) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331929636) (lf 15772467302) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1613957) (lf 893035)) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416622097) (lf 7449731087) (lf 9445818464107210014896)) (node (node (lf 10404224882845128286226) (lf 131951999451166) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974313) (lf 122060556427418) (lf 141304359002361)) (node (node (lf 53330676293649) (lf 13087719478) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956063) (lf 1013431976714698912) (lf 3162407))) (node (node (node (lf 11208351879) (lf 3244383) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380318609442) (lf 138555109113976) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 15638077637) (lf 110016824868412175078228012)) (node (node (lf 84672462880915) (lf 86871082516496) (lf 84672462880915) (lf 84672462880915)) (lf 132503030849705) (lf 62128917192721) (lf 8389599349)) (node (node (lf 85835946946058649289785356) (lf 1335382) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12819341499) (lf 14832853149) (lf 141303956250849)) (node (node (lf 1351843) (lf 126456722931776) (lf 1351843) (lf 1351843)) (lf 106115691307167) (lf 130307766132901) (lf 3522861))) (node (node (node (lf 9731907717) (lf 3457383) (lf 9731907717) (lf 9731907717)) (lf 90673421238059478307602444) (lf 1794255) (lf 69826572574767)) (node (node (lf 1237015) (lf 139647641436176) (lf 1237015) (lf 1237015)) (lf 8855301943827497320592) (lf 15101206673) (lf 16712016057)) (node (node (lf 1302559) (lf 17046986878) (lf 1302559) (lf 1302559)) (lf 33538661785629) (lf 69825498701903) (lf 3449251)) (node (node (lf 125906229469349) (lf 16107044931) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421857) (lf 62129454243941) (lf 3522871)))) (node (node (node (node (lf 1409359877) (lf 3162443) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 15772418144) (lf 100617059377319) (lf 100617059377319)) (lf 581699) (lf 136905372803301)) (node (node (lf 96216999387271) (lf 3473779) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 14832738445) (lf 1974385)) (node (node (lf 1543675913) (lf 10940039198) (lf 1543675913) (lf 1543675913)) (lf 103366241058964) (lf 12617996332616565440534) (lf 140754468831420)) (node (node (lf 2214846481) (lf 12080300084) (lf 2214846481) (lf 2214846481)) (lf 139100905906333) (lf 6510338141) (lf 3277083))) (node (node (node (lf 1006706695) (lf 3473751) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222821) (lf 139653412798566) (lf 101716705222821) (lf 101716705222821)) (lf 1630279) (lf 1941739)) (node (node (lf 7674566190327676371080) (lf 3441021) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695672361) (lf 14966972615) (lf 9445818463007429755056)) (node (node (lf 102815008792731) (lf 11274616867) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297257) (lf 68725987057741) (lf 141304358969585)) (node (node (lf 106113677910161) (lf 126456051843126) (lf 106113677910161) (lf 106113677910161)) (lf 34638307647519) (lf 1153045214430625952) (lf 3408169))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925293) (lf 127556637982856) (lf 139104396091565)) (node (node (lf 1946329093) (lf 100065222246416) (lf 1946329093) (lf 1946329093)) (lf 106114751766697) (lf 15101206735) (lf 8389566517)) (node (node (lf 86322065875085) (lf 15302156388) (lf 86322065875085) (lf 86322065875085)) (lf 35738222026805) (lf 15101304989) (lf 9482770506747171700928)) (node (node (lf 55528357437477) (lf 136352327729216) (lf 55528357437477) (lf 55528357437477)) (lf 105015642808479) (lf 127558718357668) (lf 3227955))) (node (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (lf 15906250925) (lf 1053962173398220994) (lf 110621361578709332567638062)) (node (node (lf 2080563207) (lf 92369446043676) (lf 2080563207) (lf 2080563207)) (lf 3959873587) (lf 6107619411) (lf 8389615675)) (node (node (lf 86441664369572614550798358) (lf 11274838056) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 95507501207548606221221916) (lf 69825364451359) (lf 3383707)) (node (node (lf 125906229436549) (lf 16912449603) (lf 125906229436549) (lf 125906229436549)) (lf 106115691323553) (lf 62129454243881) (lf 3309887))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506497) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 15301640278) (lf 1368103) (lf 1368103)) (lf 141300197728433) (lf 66528037642281)) (node (node (lf 86321394720901) (lf 3285391) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 6241755205) (lf 140203907735759)) (node (node (lf 5838921751) (lf 13087506460) (lf 5838921751) (lf 5838921751)) (lf 11363464594523139899412) (lf 1802436) (lf 68726792364093)) (node (node (lf 105014166282383) (lf 126455112319016) (lf 105014166282383) (lf 105014166282383)) (lf 139100906021045) (lf 105785658228184424664121374) (lf 3522833))) (node (node (node (lf 4630814725) (lf 3342667) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360903) (lf 126459138850916) (lf 100617059360903) (lf 100617059360903)) (lf 1613893) (lf 15638241449)) (node (node (lf 113811198697607) (lf 3408249) (lf 113811198697607) (lf 113811198697607)) (lf 12819226767) (lf 6376005711) (lf 13577312605488510992432)) (node (node (lf 270357) (lf 10603749406) (lf 270357) (lf 270357)) (lf 1396149973036711958) (lf 6376104027) (lf 69826438225983)) (node (node (lf 4362346525) (lf 15772057652) (lf 4362346525) (lf 4362346525)) (lf 35738356244511) (lf 141302345490641) (lf 3359007))) (node (node (node (lf 4764917767) (lf 3490139) (lf 4764917767) (lf 4764917767)) (node (lf 6789194545579406164104) (lf 16912449643) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12027736546106338197510) (lf 62129722662957)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (lf 62125695639569) (lf 16040714383) (lf 1007715)) (node (node (lf 981886983818403986) (lf 12215148598) (lf 981886983818403986) (lf 981886983818403986)) (lf 864792845495992488) (lf 12839492374438441861148) (lf 141304358772929)) (node (node (lf 123708011454609) (lf 138550679928886) (lf 123708011454609) (lf 123708011454609)) (lf 96114251522628260181950494) (lf 59930430971941) (lf 3162411))) (node (node (node (lf 2751537157) (lf 3391845) (lf 2751537157) (lf 2751537157)) (lf 1053944579064430754) (lf 745551) (lf 9298240007368015970476)) (node (node (lf 10537312403) (lf 123154966773776) (lf 10537312403) (lf 10537312403)) (lf 132503030833297) (lf 132505178595473) (lf 2089191)) (node (node (lf 121506572181645) (lf 16107044899) (lf 121506572181645) (lf 121506572181645)) (lf 68723570860061) (lf 14832738461) (lf 3227907)) (node (node (lf 55528357404677) (lf 15033172035) (lf 55528357404677) (lf 55528357404677)) (lf 35738356260913) (lf 13208364209916567371846) (lf 3506485)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 16107044950) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933595545776) (lf 128108608659625)) (node (node (lf 918828891648401540) (lf 3441009) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 100344827939109294114897932) (lf 140203773452463)) (node (node (lf 84023517546408279781031942) (lf 126454307012636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11363716799950764670996) (lf 14765555860) (lf 14020088513050138345532)) (node (node (lf 8191210140627843104910) (lf 136350717116456) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139101174472885) (lf 140202833862863) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3293521) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 136354743648356) (lf 26940786663461) (lf 26940786663461)) (lf 15369609413) (lf 16712016041)) (node (node (lf 927837191354310790) (lf 3506553) (lf 927837191354310790) (lf 927837191354310790)) (lf 1450033) (lf 7449731143) (lf 141303419347153)) (node (node (lf 17044376608787) (lf 126454441230366) (lf 17044376608787) (lf 17044376608787)) (lf 12819292327) (lf 14967087323) (lf 1720444884026638398)) (node (node (lf 4362346513) (lf 139650057355316) (lf 4362346513) (lf 4362346513)) (lf 69823350956087) (lf 141302345474209) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3293533) (lf 11208302727) (lf 11208302727)) (node (lf 8560118009301034123400) (lf 136355548954736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1035941177349128326) (lf 68726792429613)) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (lf 91882494649641645491191824) (lf 62127843434513) (lf 811059)) (node (node (lf 51131384602653) (lf 1335363) (lf 51131384602653) (lf 51131384602653)) (lf 4228358203) (lf 139103322218715) (lf 141304224686305)) (node (node (lf 319523) (lf 12885606464) (lf 319523) (lf 319523)) (lf 106115691372719) (lf 107598678058756990325784612) (lf 3309867))) (node (node (node (lf 9731907719) (lf 3359079) (lf 9731907719) (lf 9731907719)) (lf 4094009381) (lf 1794253) (lf 62129856897103)) (node (node (lf 12147990677) (lf 131951059927056) (lf 12147990677) (lf 12147990677)) (lf 132504104607889) (lf 132506252353741) (lf 206716307144808)) (node (node (lf 8117414157133615939732) (lf 16912449571) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221912093) (lf 1826911) (lf 3326211)) (node (node (lf 99517413531813) (lf 15435874371) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779502624) (lf 13208364209366475784230) (lf 3424567)))) (node (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 125359358771296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9445602263833815416992) (lf 16712016103)) (node (node (lf 25840603766799) (lf 3359091) (lf 25840603766799) (lf 25840603766799)) (lf 4228243471) (lf 14832738501) (lf 8855513644349823500462)) (node (node (lf 100066162565266) (lf 136349911810076) (lf 100066162565266) (lf 100066162565266)) (lf 103366442524836) (lf 6376054807) (lf 141304224522429)) (node (node (lf 2214846493) (lf 105565196386356) (lf 2214846493) (lf 2214846493)) (lf 103915996946589) (lf 140202699514015) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 10920940888539839889416) (lf 131956831289446) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 15369543813) (lf 909419)) (node (node (lf 82209907429036952849055752) (lf 3375485) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446959) (lf 14027448519) (lf 8892402629997261095088)) (node (node (lf 10404369013426366930962) (lf 136350046027806) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136901614297269) (lf 1810525) (lf 141304359002353)) (node (node (lf 88521357631633) (lf 12214517814) (lf 88521357631633) (lf 88521357631633)) (lf 34638576148511) (lf 1153045214564941984) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 1433773) (lf 139654620758136) (lf 1433773) (lf 1433773)) (lf 15637979273) (lf 139104396091621)) (node (node (lf 1220629) (lf 10939924496) (lf 1220629) (lf 1220629)) (lf 106114751783057) (lf 12396716473473078771788) (lf 8121131109)) (node (node (lf 85837127663781805736280084) (lf 15033172003) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107355) (lf 139103053766813) (lf 141303956250817)) (node (node (lf 1368227) (lf 12885778496) (lf 1368227) (lf 1368227)) (lf 140200686117039) (lf 128108474179749) (lf 3457327))) (node (node (node (lf 11342520453) (lf 3506535) (lf 11342520453) (lf 11342520453)) (lf 11879686309) (lf 1925327) (lf 69826438291535)) (node (node (lf 2080563219) (lf 86871887822876) (lf 2080563219) (lf 2080563219)) (lf 3691421747) (lf 16174948497) (lf 140754200363192)) (node (node (lf 52229017165847) (lf 98967321215016) (lf 52229017165847) (lf 52229017165847)) (lf 68723570810925) (lf 69825498701855) (lf 3514795)) (node (node (lf 125905424130181) (lf 16107724912) (lf 125905424130181) (lf 125905424130181)) (lf 141300197744829) (lf 66527500755045) (lf 3178813)))) (node (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 96218610196615) (lf 131956428636256) (lf 96218610196615) (lf 96218610196615)) (lf 680003) (lf 16175145189)) (node (node (lf 113809185431687) (lf 3506547) (lf 113809185431687) (lf 113809185431687)) (lf 12819243183) (lf 15906480269) (lf 62129856946281)) (node (node (lf 188437) (lf 92369580261406) (lf 188437) (lf 188437)) (lf 846777897163456660) (lf 794711) (lf 140754468700348)) (node (node (lf 4362346527) (lf 123157382692916) (lf 4362346527) (lf 4362346527)) (lf 7084401006900703232156) (lf 53332690051153) (lf 3293467))) (node (node (node (lf 2617319431) (lf 3490135) (lf 2617319431) (lf 2617319431)) (node (lf 97318121808009) (lf 16107044971) (lf 97318121808009) (lf 97318121808009)) (lf 56630687948871) (lf 1958123)) (node (node (lf 7674638247921714299016) (lf 3473789) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446957) (lf 16040714439) (lf 1007733)) (node (node (lf 120407194837147) (lf 11275624488) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703145) (lf 68725987057693) (lf 141304358969569)) (node (node (lf 123705863954577) (lf 12214689846) (lf 123705863954577) (lf 123705863954577)) (lf 69823216672815) (lf 6913040483) (lf 3424553))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 127557309087880) (lf 139104127590605)) (node (node (lf 3557007381) (lf 105562780467216) (lf 3557007381) (lf 3557007381)) (lf 97318390276241) (lf 16174948559) (lf 7852564533)) (node (node (lf 121506572230805) (lf 15435874339) (lf 121506572230805) (lf 121506572230805)) (lf 35738222026781) (lf 139103322218701) (lf 9482770506746634698944)) (node (node (lf 29139809902597) (lf 138551351017536) (lf 29139809902597) (lf 29139809902597)) (lf 140200551833759) (lf 129757741613220) (lf 3375413))) (node (node (node (lf 15944059559941) (lf 3260777) (lf 15944059559941) (lf 15944059559941)) (lf 12684992677) (lf 1679437) (lf 110621361574202983892762670)) (node (node (lf 3691241495) (lf 98966515908636) (lf 3691241495) (lf 3691241495)) (lf 3691405331) (lf 5839151123) (lf 8523833435)) (node (node (lf 86441664369572614550765582) (lf 13087604776) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557187765) (lf 69825364418639) (lf 3227913)) (node (node (lf 6641602578041397330052) (lf 16913031292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557171377) (lf 66527500754985) (lf 3375425))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x66c52dc3ad07d9 0x1c842b4891694bb 0xc7a52fc35b06d6 0x298607581f9072e) (w 0x298e07581f3063d 0xf04532c6f90e59 0x9fc140816a94cf 0xf341eb826682d7)) (q (w 0x29a6364872c879b 0x2234433c8bb10cd 0x29b6463883694d7 0x1e3c537c8c70fd5) (w 0x29ce2bb8a6694e3 0xc9253ac8bb1171 0x7b412a83bf0412 0x1d8c3b487af0f96))) (q (q (w 0x29de00387610ece 0xc9a53cc66d0e55 0x1fcc3968a7b8d96 0x20fc3ba87771196) (w 0x163423e47759076 0xbdc1934a7d8b22 0x2312540c10d14ff 0x2a1645b8a83918e)) (q (w 0x1be42c0870d0e5a 0x3c421a850a950f 0x2a2e53a888c9513 0xc2a546c6a50e12) (w 0x1b0c1b58a8f81be 0x1d2c4e846c38da2 0x1d644ef4a918e9a 0x24e2549ca911446)))) (q (q (q (w 0x2a5651189df0382 0xf2e1e583d504cd 0x22921eac5bf0bcd 0x1c7a54bc8c5118e) (w 0x7044ee4a998e76 0x1e8254dca21126e 0x20023d0c7e31156 0x18a45294a9d9176)) (q (w 0x277a54fc6f70dc2 0x278239ac7410e6a 0x1cd639a8a590e9a 0x207a550c3450ded) (w 0x13cc2d94aa3916a 0x2a9e1c78a98954b 0x225e3be88970da5 0x2aa639c83990e3d))) (q (q (w 0x2aae50c86e31441 0x1aaa3f1c8ab0fc5 0x1cec4ee4aad8bf6 0x1cd639a8a5514ae) (w 0x1bda39dca6f0fbd 0x25e44e28aaf8c5e 0x2ace31385d89563 0x1f8242ec85f10b9)) (q (w 0xc1c1f48ab5953a 0x2ae62168506956f 0x7bc0fa8a2b04cd 0xebc3964abb83aa) (w 0x2afe1a18aae957b 0x1ffa560c55b0b65 0x1ce438f4ac3918e 0x2b1e279845e958b))))) (q (q (q (q (w 0x1ffa564c8c7116d 0x1f8c1874acb94de 0x2adc1f486c51006 0x2b3631486f6956f) (w 0xc92567c2dd04cd 0x143a14bc2970526 0x1fac1924ad1885a 0x2b5627985bc95a7)) (q (w 0x1c8256bc2f70619 0x1ca41e34ad98c82 0xc1a56dc6cb05f2 0x2852183c30f0d8a) (w 0x231c445430f8dc2 0x1aac56fc86f15bb 0x1db63b6878c95c3 0x1e8a3c6cacb07e1))) (q (q (w 0x22ec44647778eee 0x2b8e53586ac8f47 0x11a43e788571049 0x3a418c4ae584aa) (w 0x2ba6074801a95cf 0x1c7a575c38f0e3d 0x1dc43e84aed86b6 0x22ec45347d184aa)) (q (w 0x16c1264aef8fc2 0x2bce36785ce95e3 0x142257ac39b0e3d 0x9dc1334af78ad2) (w 0x2bee45d87e095f3 0x27ee4b689fb0035 0xcc257ec0e70a1d 0x2b0c4624aff843a)))) (q (q (q (w 0x1c7a581c3f11603 0x190439145a98b52 0x2c1e45588a8960b 0x2c2e3778b099006) (w 0x231c4374b0d87e2 0x1cb2588c865161f 0x1f3c12a4b138dfe 0x2b162ad8ac48f9f)) (q (w 0x16da462cadd1189 0x23143954add8a62 0x186c112824e962b 0x2c6625f869a962f) (w 0x1aca58dc75b0d75 0x125c23e4b1d8932 0x16ec2de84bd0a5e 0x2c8617586ba963f))) (q (q (w 0x1fb2591cb0114f1 0xbdc3f083270ee6 0x93a592c6d915ae 0xfb2593c62d05d6) (w 0x1f8c45e4b299596 0xde4386830b0fc7 0x2cae36e80df0a7e 0x1c32596c8ab1179)) (q (w 0x2cc61838b2f8fc6 0x1c32574c0f115d1 0x159c5684b338a7e 0xabc0ca83f2966b) (w 0x2ce653788b6966f 0xfb259dc3af0649 0x2ca41924b3d8ffe 0x2a7445c4b3f875e)))))) (q (q (q (q (q (w 0x1ef25a0c3ed153b 0x200a5a1c7e11176 0x199a5a2c7bf1156 0x1dec4204b478932) (w 0x17725a4c7f50a3a 0x1dec4614b4b8866 0x11a45518884969b 0x20ea5a8c67b169f)) (q (w 0x2d34385483b9156 0x22ac3f74b4d8fea 0x1cb419287ef9196 0x1f2c451876696a7) (w 0xa0c3334b55800e 0x99a5abc5d90bba 0x22ac3df4b598732 0x2d625adc88f0f7f))) (q (q (w 0x22e43864b59870e 0x1fac1944b5d8ee6 0xbdc1844b5f8efa 0x2d8e45c870a96c3) (w 0x14d25b2c6c70b99 0xfc22abc13f0aae 0xbdc1924b67875e 0xe241ce826696d3)) (q (w 0x62c1ac83e08713 0x1dc43b7439d8322 0x9f43588b4687c3 0x7d42ed82510bba) (w 0x217c41f476f8686 0x20fe07283188ee3 0x180c5a3c1e10469 0x2db61d78b6896d7)))) (q (q (q (w 0x1c325a9c3af16a5 0xf242084b6f8df2 0x2dce45b870c96e3 0x2dd64dd86431385) (w 0xfb25bbcb410e19 0x2dee1858b79956a 0x2df635d827d0d65 0x1c2a5bfc6b30cd2)) (q (w 0x1b741f98b81953a 0x192c3854b8386da 0x2d8e3b98b62970b 0x1e625c3c6a10e15) (w 0xe441e547998ef6 0x2e260dc8417082a 0x1a5c5c1b90821 0x2b4a3b3c7690ece))) (q (q (w 0x4f40c647698efa 0xd843e888888efb 0x12243844ad386e2 0x2e3e15783f0971b) (w 0x1fd23e2c77b0f89 0x2e4e1928b918ef6 0x9523f4c77b0fd1 0x19043844b5596aa)) (q (w 0x2e5e0fd8316972b 0xc923e5c7cb04a9 0x1b1c2e54b998d9e 0x208641084689737) (w 0x99a5cec37f04cd 0x22425cfc397070a 0x216e42d88919126 0x16562ca813f0a69))))) (q (q (q (q (w 0x1ef25b5c2c516d5 0x1dec44a4ba190ce 0xc623bdc8090d5a 0x1e3459d4ba384fe) (w 0x3fc195478d875e 0x2e9e365872c974b 0x1d863b18761000d 0x1f023b1c3c11749)) (q (w 0x1a447247c19126 0x2eae1b983ec9753 0xcaa3c9c8ab0f25 0xcec4db4bad875a) (w 0x4044914baf939e 0x20de56188369763 0x1422561c2f70651 0x2ed606b8bb38a6e))) (q (q (w 0x2dda5dbc43b0bb9 0x1be459f83af0d8a 0x2eee09d816e9773 0x1c325dec0890181) (w 0x2f061858bbf8d96 0x1dce3b987e11172 0x352173c2e70181 0x2f0e07387e18276)) (q (w 0x1b7446087e71781 0x2f1646387ba9783 0x1d2435d47eb8fd6 0x2f2609f816e978f) (w 0xc225e5c0d10315 0x190c3844b7996f2 0x192c1bb870a979b 0x11a45518852979f)))) (q (q (q (w 0x2f4616183f29547 0x1a9a5cec38b1739 0xacc5e9c729118a 0x1cec1854bd58cea) (w 0xfc4565832a97af 0x177424c85da97b3 0x2f76213850e97b7 0x8d25efc55d1235)) (q (w 0x69c1f94be18f8a 0xed43964be386e6 0x1b3c2e64be58b02 0x1a9a5f4c30d17cf) (w 0xb5c5ce4b15962a 0xc5a5f5c4150822 0x2fb637b871d0baa 0x104420b82e30799))) (q (q (w 0x2fc605080c297df 0x116a5f9c66d0e51 0x4cc5724bf589ea 0x23143554bf78262) (w 0x2fee45588ca97f3 0x45600580090229 0x1c2c5fecb2d10d1 0xe3c5248b9c97ff)) (q (w 0xe041c882669803 0x1c2c564886e8703 0x1b6c2df86430bd2 0x300e0e284169593) (w 0x2b92602c7590ded 0x2ba2603c6770cf2 0x2b7c2f34ae9884a 0x22ac4474c098d4e))))))) (q (q (q (q (q (q (w 0x17a2605c8730d4e 0x302c2f44c0d840e 0x2b22607c6431817 0x303a564c6f90cda) (w 0x299a607c5bf0cda 0x1b4428e4c118b02 0x1fc441e832d1827 0x1cc4365832c907b)) (q (w 0x22ac44988cb0fe2 0x1a9a60ac87310ea 0xf3c1c04c1794d6 0x2dc260cc415082e) (w 0xb9416c82670702 0x1b1c2f34b719832 0x4342c0883c9833 0x1fd4196483d8782))) (q (q (w 0x23442f4880b0d9e 0x4342c08c11182a 0x13a42de47f58782 0x17a260ec55f1837) (w 0x22ac4344c15982a 0x1c445fe85cc90d3 0x307e36d864f03ba 0x21ca610c6291481)) (q (w 0x29f44904bfb97f6 0xf2a53ec99b134e 0x308e208841705ca 0x16ea43ac89310e9) (w 0xdec60f4c2589c6 0x21be5e2886e983f 0x4bc04a809716a9 0x6640be817f0262)))) (q (q (q (w 0x25e321870a812b 0x1bda435c89310d5 0x10525e2c7550c22 0xe2c5ce83cb053a) (w 0x105c17183ca984f 0x2841564c298822 0x2e7461383cb05ae 0x99a613cc290716)) (q (w 0x105c1e483cf05ca 0x2cb44544c2b8822 0x1c7a596c70d1153 0x30be3a98c2d8ab6) (w 0x173a618c3c904cd 0xbc18f4c33884e 0x195c38e4c35805a 0x2be614f8af8986f))) (q (q (w 0x30e63848a8b0d59 0x30ee30f84f30d75 0x1a61ec49f0121 0x2045fb43e187c2) (w 0x2fde0cc815702b2 0x104261fc6f91871 0x2e72620c35b0746 0xf3c5ce4c4385b2)) (q (w 0x23d2622c417082a 0x1fd2623ca53058e 0x2840c847f58cda 0x312e04d80c29893) (w 0xe82543c3b5150d 0x7f418d4c4d84be 0x3146580872e989f 0x17a21f7c66d07de))))) (q (q (q (q (w 0x2e8c18d4c538b7e 0x233c3b8851c9747 0xa0c2af866498ab 0xc5c38e871f17da) (w 0x81c1d1833098af 0x316e33686a698b3 0x1e8e45c87a30d4d 0x5ca404c80b1011)) (q (w 0x16fc2f548b9806a 0x142c219820098bb 0xb1c5284c5f8636 0x184c22f4c6191e6) (w 0x4408b4c6389e6 0xf2c20a41178232 0x22ac43941198382 0x31962ad850890e7))) (q (q (w 0x99a633c56f0b6d 0x1182634c3930706 0x202c3d64c6b896e 0x31b637c872a8f5b) (w 0x2f92637c44d18c5 0xdcc4804c718df2 0xdcc4874c73938e 0xed45814c759476)) (q (w 0x15645ab4c7798e2 0x310c6154c798a1e 0xb9420b4c2b988a 0x16045324c438716) (w 0xd41408200988b 0x18fc34d403583aa 0x1a5631f86948d37 0x1a5a227c425089d)))) (q (q (q (w 0x75c11546978c7e 0x75e0eb82288457 0x1992114c63f0d31 0x18f433346658c7a) (w 0x198e31e86628ccf 0x802334c63d0cd1 0x7540ff420183aa 0x80e0ea820283ff)) (q (w 0x2c62102c1d50409 0x75457c46998c7e 0x2c663aa8acc95f3 0x194a32ac6350ca9) (w 0x18d432846538c6a 0x85e0e782168ca3 0x86210dc1cf0435 0x7441804219839e))) (q (q (w 0x140e20f85028603 0x111a222c41d0889 0x7340f54447883a 0x19f631b867c83d7) (w 0x19fa215c41b0855 0x18dc33d467f8c6e 0x170631c85c08cf7 0x2b5a0f6c1cd03d9)) (q (w 0x1c458b4ad78db2 0x2c7e2118b1e962f 0x303a614c1bd1851 0x17d45644c0f8bea) (w 0x301e31b8c069593 0x2b6a613c1bd184d 0x73453b4adb85ee 0x1dae3b5800694ef)))))) (q (q (q (q (q (w 0xa2003c765000d 0x1e2406640298ef2 0x3363c580cc8ecb 0x9523bcc7c704a9) (w 0x1f3412a47898f92 0x1e2e3e9827484ab 0xa6a13ac7d504e9 0x1f74180429b8fae)) (q (w 0x1f1e40e84688603 0x11a23e4c81f08d1 0x209423447cd9046 0x11a641384688fa7) (w 0x123a3eac82b091d 0x20c4281448f9052 0x1f7641985028faf 0x14b2281c8350a05))) (q (q (w 0x2114296481d9086 0x14b6423852c903f 0x1702411c8630b81 0x226436945c190c2) (w 0x209e44d86d2904b 0x1b4a414c8a10da5 0x2274369482b913e 0x1e9e46387a68da7)) (q (w 0x20723b2c8c70ec9 0x22ec3c5481d918e 0x207e45d881e8f17 0x1e12412c8bb1049) (w 0x224c14d47859126 0x209e45588268537 0x1eaa3cbc85f0f2d 0x217c06647ab90be)))) (q (q (q (w 0x1f5642f87d4819b 0x1e92296c85f0a59 0x202c3c347a59016 0xa640580288f0f) (w 0x1ed213ac80b04e9 0x22cc3bc47b59166 0x1f1e45987c68ef3 0x1a405c8b51095)) (q (w 0x22d43c44007916a 0x1f2645a87c88f13 0x1dfa2e0c8b50b81 0x228c3d8477f9146) (w 0x1ee645187b88f63 0x205a407c8a3101d 0x228c18048179146 0x1f5e45187d68603))) (q (q (w 0x952418c88710fd 0x221c3e64255910e 0x1e7e42b879e8f9b 0x2062408c8571021) (w 0x215c417481990ae 0x20ce42b884e905f 0x1f4a3b5c8570ed5 0x11cc00d47d390ae)) (q (w 0x108e211801a88e7 0x6a41ac94d0035 0x109400d44198832 0x11b6236801a884b) (w 0x6a23cc4790035 0x27b400d484392fe 0x211e4e6801a908b 0x6a425c9ff0035))))) (q (q (q (q (w 0x27dc00d484f9406 0x217e4f2801a90af 0x6a430c9b50035 0x27a400d486393e2) (w 0x221e4cd801a90ff 0x6a449c8e30035 0x6423e401b920e 0x22664a8847c8033)) (q (w 0x11f2007c00f08f9 0x259444c4015802a 0x72e0e5883488fb 0x208a20cc94f0831) (w 0x74c2e0482383a6 0x20d649f88428b83 0x211a421c95d1089 0x25c442548459296))) (q (q (w 0x212e4ba884e908f 0x217a427c96910ad 0x251c430485792aa 0x21864b0886290bf) (w 0x221a431c95910fd 0x235c449487f9286 0x6e47d801a910f 0x2fa23b7c6250edd)) (q (w 0x2c2c1f9489383c2 0x2a0456583e89133 0x7842e8489b875a 0x7845798308913b) (w 0x22861da8b0c913f 0x228e1b5836d1231 0x22ae17d82f916a9 0x22ce183830b03be)))) (q (q (q (w 0x187c45ac43308c1 0xbc10048bb89e6 0x227a463c31b1746 0x227e36f8afb10ce) (w 0x3c00a801913f5 0x2f9c18448d7948a 0x230c45e87e910d2 0x78430186430e16)) (q (w 0x1b6c04b48e38dba 0x241e5c88326812f 0x25362c5858f0029 0x254633282850e3d) (w 0x5f404b814d0e11 0x234446487ad14ea 0x1be42c083c11822 0xf04540414d8c86))) (q (q (w 0x1bbc577830a92c3 0x109c285496585ee 0x266e58483ec92ff 0x1bba4dac36b1131) (w 0x27361da899b9336 0x2796279862d08bd 0x27a64d4866d1345 0x27b61da83ad1391)) (q (w 0x29724f8c2c91619 0x7cc18d49f79616 0xdb41b988fe93ff 0x25464a8871a9407) (w 0x2bbe36a86d71461 0x1c6c283849912a1 0x1d92584c55b15e7 0x1b6c0a64765825e)))))))) (q (q (q (q (q (q (q (w 0x226e1b5889a829b 0x2c2e17b8bd71501 0x2d6c3564b0d875a 0x1f9443585cc96b7) (w 0x180c47183090d8e 0x2f9e32181e10dbe 0x104416b82e31861 0xf3c20a4be9882e)) (q (w 0x2fa463482d71863 0x31ee2b4871e97d3 0x238e47186cb17cd 0x2f9e14f82a70175) (w 0x10aa63ec037062d 0x31fe3e381e3101a 0x14f426685cd0b96 0x1c4c35686c70df6))) (q (q (w 0x219c53a8891012e 0x180c1f98801100a 0x320616286430db6 0x29d42e686c70e11) (w 0x1992641c6db10ce 0x6cc6404c858506 0xc5c24d8c84990f 0x2d52642c71d0e3e)) (q (w 0x99a644c20b0422 0x1d9a645c2e305ae 0x83c2f44c8d81f2 0x2c4a647c5bf0cda) (w 0x13442344b138ae2 0x19143524c91899a 0x32561078c529927 0x1a9a64bc2c507e5)))) (q (q (q (w 0x8d264cc6350c6e 0xf8264dc1cf039a 0x11a264ec06700c6 0x1ab435586450ce6) (w 0xbf407c8326993f 0x83410487d107c2 0x8ec11c81e303ba 0x328e17f83269943)) (q (w 0x32746504ca581f2 0x180c5174c9d994a 0xccc18b4ca18c0e 0x32a63688326994f) (w 0x32ae0ec805f0475 0x327a656c0350639 0x327664e8b131922 0x17aa64fc2770401))) (q (q (w 0x32c62df8caf841e 0x32ce1e085770e5d 0x32d607480f10831 0x142265bc44b08b5) (w 0x32ee2b48cb981de 0x1daa65ec5651571 0x2b846474cbf81b2 0x19b42f34ae18cda)) (q (w 0x2112661c5bf1983 0x331600780150032 0x212a663c6cb0649 0x3326526800f002a) (w 0x332e04380750189 0x1032625c06f1895 0x13840624ccd8666 0x26c04480ba999f))))) (q (q (q (q (w 0x33361e88ccc99a3 0x7340e985cd12b5 0x32360818c8c99a7 0x5f266ac0ff064d) (w 0x33664688cd78f5a 0x27f466dc6430b95 0x337620d842113d6 0x18d431d870b148d)) (q (w 0x338637c809699bf 0x1c221bec7f706f9 0x1bf438647f78c76 0x27ea672c36719c7) (w 0x1ca2625cccb1896 0x148c5084ce78df2 0xa34147872a99d3 0xa34147872e99d7))) (q (q (w 0xb3c3bc87d899db 0x194e1368652859f 0x33be21583e11025 0xc62678c41b004a) (w 0x18e42e64cf38666 0x1fde31a87f68c73 0x33d60e781cd046d 0x17aa67bc36119c5)) (q (w 0xa2c6294047808e 0x21ac4564cf9851e 0x11e022804699f7 0x1aea67ec4810855) (w 0x16fc2e54cff8d02 0xccc1c783169a03 0x121c24685d09a07 0x194c3e888828ba3)))) (q (q (q (w 0x18dc39446538c6a 0x1c043964d058c76 0x18d431c4d078752 0x193c135870a8c73) (w 0x342e1d483ec9a13 0xfb2686cb9b0e15 0x802687c361074e 0x8c11b4d118cba)) (q (w 0x6400a88429a27 0x19c11d4d15801e 0x1f0411c4d1783c6 0x25c46004d198f2a) (w 0x27646624c01871e 0x346e2ba872c998b 0xca268ec7010e55 0x21d44564d1f81fe))) (q (q (w 0xe6432e871c9a43 0x3496444867a9a47 0x215a685c3611a15 0x283400c800f002a) (w 0x312e0db8c4a9a4f 0x342a1e3c7fb078d 0x8e23fdccf7153a 0xeac5a2c3f1168a)) (q (w 0x2e8c62f4cf78412 0xfb262fca8901d2 0x31441f84d299012 0x34ae5fd872e98a3) (w 0x2a0c19386cb1579 0x21bc11c4d2d94de 0x173c5d082369a5f 0x235a698c5bf041e)))))) (q (q (q (q (q (w 0x2a0c3964d338aca 0x34de5fe85ca9a6b 0x1b6c32684810e12 0x325425785ea8903) (w 0x34e610785bf0bf2 0x235a69dc66b0e61 0x29ca69ec4df09d6 0x2f2539c7630fde)) (q (w 0x28c273856d036e 0x2d045b744e788ea 0x21e269fc3af1683 0x350e1928d419722) (w 0x2dde29f837316ed 0x33da5c0cb8107d9 0x15c44104cf78562 0x1da43dd45718aea))) (q (q (w 0x293400c8cc88ed3 0x35165418a649993 0x16fc1078d2f0bd5 0x1e5c0954d478bf2) (w 0x2e726a5c7f31a93 0x30a46138beb0552 0xb6413341bd837a 0x75418b42a985ca)) (q (w 0x348e69183cc984f 0x6e07780f10035 0x1f3a643c373190d 0x193c25584db105e) (w 0x1c242d082fd0c9a 0x2174193817f0fee 0x233c5c887ad14ea 0x73c10488d11192)))) (q (q (q (w 0x1b6c37c8a7314ce 0x12ae1e080ff0aee 0x290400c8015109d 0x1334569867e89b7) (w 0x1a9c10782091902 0x33746698c990d5a 0x29bc43388910656 0xfc43ff8801100a)) (q (w 0x1b6c30182c50c86 0x1ffc53783268aef 0x1ab442d85a08fef 0x216e21884608b43) (w 0x2a741f9485d89da 0x2b4e037845e94e7 0x34b200dc0e90035 0x1d442e4d2d875e))) (q (q (w 0x1bc27b845e90bb 0x117c01884589a9b 0x353e1078bd88063 0x142a6a8ca6f0655) (w 0x31f418c4d5381d2 0x10c4276845a98fb 0xeb42bb443180ea 0x2c8c1f84d5581fe)) (q (w 0x35041954b238df2 0x314c11786a69aaf 0x2dfa6acc8910b9a 0x159438d4d5b8d0e) (w 0x2840604d5d8cb6 0x2e7c18c4d5f85b6 0x21cc4014d6181de 0x359637289b69ac7))))) (q (q (q (q (w 0x6cc6aa4d6799d2 0x2b9410482329aab 0x32b2119c64d0b8e 0x155469384e702d2) (w 0x24a4230842d0a12 0x1a447284ab09ee 0x1a74116859b00be 0x2ddc48480ef1766)) (q (w 0x1be41d78a070db6 0x359c50986e1142a 0x5a667489cf0366 0x349c0518cad0181) (w 0x6dc65c85670aaa 0x239425584f71252 0x1a7411682af0586 0x1be45bb890901de))) (q (q (w 0x359c1d78b4106b6 0x6cc5098a070db6 0x345c3b344ab939e 0x33dc3e58b45041a) (w 0x8cc1f888030f7e 0x32945898d1b0e12 0x29bc5418a750f7e 0xfc43ff88011006)) (q (w 0x5a45a083710956 0x24240778bb30ff6 0x285437c83af16ee 0x278c4a98ce90dc2) (w 0x273c6b381b31416 0x5a65038a130db6 0x28c0c781610179 0x1554693859709c2)))) (q (q (q (w 0x6dc1d18cb90ace 0x1a409288e50aee 0x6cc643890900be 0x355449489e31416) (w 0x273c6b38a130e4a 0x83c33f4161940e 0x1f1444882390d4e 0x1c2426688c3117e)) (q (w 0x10ac2e542339872 0x118c3e288671a2e 0x1ab42c48895111a 0x1b1c37d8c910b42) (w 0x204c42c88890466 0x35540b08cf70fa2 0x2ecc36d89530e4a 0xdc4643890901de))) (q (q (w 0x278c5058c8106c2 0x281c30182c50c86 0x273c0d98d671426 0x1c2454e83f082c3) (w 0x58450a86f9075e 0x321c48480ef1766 0x282c4f182c50c86 0x1b6c4e78d670366)) (q (w 0x5a20b0ca071426 0x33a40b08a0f0c52 0x1c7c188850882c3 0x141418e41698dee) (w 0x1c6425f820108b2 0x5a435e8bc70cba 0x8ce26f87491512 0x2d143ff81251aa1))))))) (q (q (q (q (q (q (w 0x349c11982af07e2 0x28242a985f9041e 0x1b8c0b483af197a 0x281c11686e1142a) (w 0x1d246b389cf0366 0x33a20b0cce902c2 0x224464e41698dc2 0x20145378a830f7e)) (q (w 0xebc1f887ff1006 0x180c1628169142a 0x278c4a98161141e 0x273c0d98a071416) (w 0x358c1f841619ace 0x1b8450a83af191e 0x185c5078a09058a 0x359c0b085f30c52))) (q (q (w 0x281c67489cf0366 0x5a61a086f682c3 0x1d5c3148ce902c2 0x24a2119cce902c2) (w 0x344418b44ab81fe 0x33a2266c71d18fa 0x32e448444e78dca 0x28222bbc5370a7e)) (q (w 0x2c3c64785898dc6 0x180c2bb8709116e 0x33a437c86430db6 0x8cc50784e7136e) (w 0x12ec11444e7940e 0x33a4273830e8aef 0x1d341c78c8489cf 0xd0411984e71426)))) (q (q (q (w 0xfc20b0cce902c2 0xeb4193423399f2 0x12422244e781fe 0x3fc1d6817e8b2f) (w 0x171e10a83288b43 0x1f3c3e5876b191a 0x12a425285e68ff7 0x30c01580c090b3)) (q (w 0x2d1613881ea8057 0x1c2a5d6c0ff1759 0x10cc1004bb386da 0x18a43ab86f6978f) (w 0x320626e85ba9873 0x1be45464c878b22 0x20944644c918cda 0x19b437c8bd2993b))) (q (q (w 0x536086814c97a7 0xcc24e81670121 0xce05e80c304f6 0x2c520b3c4bd089d) (w 0x16a224ec6430df2 0x156c28745a98b4a 0x32b632b871a962b 0x1af2674c64d0e21)) (q (w 0x34dc3894cf78cb2 0x344636f836d0c86 0x1cba68dc6410b95 0x13346424d378cda) (w 0x2ff65fe8712899b 0x8025e3c435178d 0x2a626a8c31b1746 0x1a9a54cc3950ad2))))) (q (q (q (q (w 0x1b8c4c34d55855e 0x1b6c66d4d678cda 0x23143524cdb8b7e 0x35ae3368bf31ad3) (w 0x105a6b6c4330a0d 0xa740eb4d6f8382 0x1af26b9c3311ae3 0x2fec3954d7589e6)) (q (w 0x2fa60e38be89aef 0x17321cbc397172d 0x16ea5cbc5bf0bea 0x10d42834d7989e6) (w 0x35f61b688e29af7 0x14226bfc7590b6d 0x1dd428e4d81996a 0x10626c2c5811b07))) (q (q (w 0x14c46bd850901a2 0xfac5c3872a9b0f 0x225c40088c9116e 0x107c17b836d104a) (w 0x2e1e1d786f90842 0x434638858118a9 0x143a62ac41f083a 0x24126c4c0ed086a)) (q (w 0x33ec2e54d8b86d6 0x36363a78aa499f7 0x16d267dccfb0ddd 0x36460e18d8f89ea) (w 0x1be41d788971679 0x16cc0ca87431402 0xbdc210841f0b6a 0x364e2798b3d86da)))) (q (q (q (w 0x2dca66bccd71081 0x107c17b836d112e 0x10746c24b738842 0x14726c2c10d083e) (w 0x335e20f841d19ae 0x1a1c6cac58f0e65 0x6400784189b2f 0x142a6cdc4e31b33)) (q (w 0x229c3774d9d8866 0x368637c88251b3f 0x7fa6d1c8671b3d 0xe543914da58506) (w 0x108420e8cae9b4f 0x36ae1ca871e9b53 0x278a6cdc4ef1b35 0x15a43904dad8a42))) (q (q (w 0x36c665a8d9c9b5f 0x2d2a483c9071081 0x10cc2f04db383ea 0x36de2ad8d7a9b6b) (w 0x147c4f14db98832 0x36e46dec9e71b77 0x36fe30b89ee9b73 0x21b25f0cbe110d9)) (q (w 0x1e840ab4dc18fd2 0x1f7c18547a18616 0xd0418c4897912e 0x371617b8cd49b87) (w 0x31946e3c51f13cd 0x36e66dc80d113c6 0x1b741bc80df0f41 0x1b8450047a185ee)))))) (q (q (q (q (q (w 0x764157824a9b93 0x1fdc1f64dcb840e 0x373e16183f09b9b 0x16da6cdc9f31b35) (w 0x1be455e4dd18aba 0x14dc6cd8b3c9ba7 0x1b745c38b7313ea 0x2d245404b3d8df2)) (q (w 0x249c4f183ad021a 0x15bc20f841d0b26 0x1be464e8dd29503 0x107c2b78a811402) (w 0x375636e82f70842 0x29e46ebcbfb0bcd 0x3766210841d0cda 0x10743368dd717e5))) (q (q (w 0x20926ebc6f90842 0xd044cc82f70dba 0x21d44668dd31396 0x1be4210841f10e2) (w 0x26646ea89ca9bb7 0x36a44be8343068a 0x18a437b856f1bb6 0x1b8c4f74ddb8eaa)) (q (w 0x37726edcddb1bbb 0x272c1b98bb9041e 0x26641a1834112fa 0x56c29b89050f42) (w 0x4b42dd85b3032a 0x376c58c87a18eaa 0x160466b4ddb9b36 0x2b844f54cd78782)))) (q (q (q (w 0x188c4be84cb055e 0x1bdc55785bb082a 0x272c49387590382 0x1cac1d183af0782) (w 0x19b42f38875119a 0x108420e86e313de 0x3772570c9fd0df2 0x1b7441288711b52)) (q (w 0xd044be899905ee 0x1be4210841f068a 0x7f45db4da993fa 0x249c09d84191bbf) (w 0xfc41b9819f120a 0x10661d7880907d6 0x272c1d78dd91bb9 0x376c4fa8ae11b52))) (q (q (w 0x27f437c8d871b7a 0x26cc6d689f91b72 0x36a6083851c95c3 0x2b842b78dd71bb9) (w 0x27e46c38ddb13ea 0x27f44d98dbd1b5a 0x17cc37b4ae19b72 0x37546c089989baf)) (q (w 0x375c3ac85a31396 0x180c20c89ea9b03 0x23441a1897d058a 0x17cc6ea8dd31332) (w 0x377220ccd810ade 0xd144be8dd78bfa 0x10666c084191396 0x360620f841d1b51))))) (q (q (q (q (w 0x278a6d4c3c11b89 0x20ac3b88ddb9b02 0x108420f82f70dba 0x272a6f0c56f0df2) (w 0x1dc44678dd302d2 0x1d546f089991bb6 0x17cc2b7841913ea 0xbdc36e882a82d3)) (q (w 0x106637c8421083e 0x31e2415cd9b0f41 0x180c4f58cb50866 0xd0c415897d13ea) (w 0x2b840b485f313e6 0x36f46c38db913fa 0x31e66d689f91366 0x27bc2fa8db113d5))) (q (q (w 0x1bdc3aa86e313ea 0x36f457085f318f2 0x27d263ccdad13f2 0xd14415897d1bae) (w 0x2cf44e587590dee 0x17cc0b48c791332 0x27e46c389b315c2 0x36f46dc89fd1b5a)) (q (w 0x20ae2ae850882d3 0x2b8606b80df120a 0x36b44fc81691b91 0x2cf60df85ba82d3) (w 0x376263cc4990cc9 0x29ac3524cb58bfa 0x1b745c34a6b8b96 0x361e0dd85b6970f)))) (q (q (q (w 0x31926cdc66d1401 0x156c37b871f0622 0x12e437085989b63 0x36e62db85bd0a66) (w 0x6543708cd71401 0x4344f3812d1b72 0x266266bc9e3124e 0x315420c89cb1b86)) (q (w 0x253428e8a010ee2 0x5426e85bb0ade 0x57c2b0815b13fa 0x5240a283570ac6) (w 0x27cc20e8cd70a62 0x4344f38011083e 0x272a0a2c9e3124e 0x1d6450089fd18aa))) (q (q (w 0x249c0a2873f0e96 0x27aa0a2c9e713c6 0x25f42fa80710ede 0xebc4cc8cb51bb2) (w 0x27d44e586f9170e 0x1d543ac8a0113fa 0x5264f9873f0e96 0x41c3d0856f1b05)) (q (w 0x32d44fa84f31632 0x107c20e8abf12fa 0x364a0adc3af0df2 0x2e1c5b989f50a6e) (w 0x56c4cc86dd1baa 0x37842dd415b8df2 0x2a844be415f89e6 0x17bc2f3820f0be6))))))))) (q (q (q (q (q (q (q (q (w 0x21d40af89f50cda 0x107417b86dd0da6 0x57e37c8421083e 0x83c1638c0f13d5) (w 0x25f4470862313ea 0x2afc0de86f71632 0x7040af89990682 0x27cc4a7815b1396)) (q (w 0xe3c58c8c5682b7 0x2e4459d415f8682 0x17bc36581bd90f2 0x108420e866d196a) (w 0x36c220cc3af041e 0x272c20c89f50c52 0x27cc55f897d02be 0x2c7c0c18ac08ac3))) (q (q (w 0xd1c03889e508c2 0x60e0b489f309e6 0x27ac3b7c55b1ad9 0x1fc443a85e70bea) (w 0x27d43368107064e 0x10741f283af0306 0x15844cc82f70842 0x5140ad89fd0dee)) (q (w 0x1b8c4f789e70292 0x60e4d9816913c6 0x5429985311afd 0x14c60e08c87183a) (w 0x18bc4fa841912f9 0x14c44e581830c52 0x5144f9815b13fa 0x1b8c4f789e70292)))) (q (q (q (w 0x37244d9816913c6 0x52621985d8828b 0xc2a0a2cdbb0289 0xc2a0adc2f70dba) (w 0xdac185416981ae 0x14c60e085b68307 0x5160a2852113f1 0x15863a985631b55)) (q (w 0x1e863778d210bcd 0xfb20a2c14513c5 0x335e1b98c57834e 0x2b72690c2f70615) (w 0x67c1f645338a66 0x143a6c1c3ad15bb 0x546cc4d938866 0x16442da4d9993e6))) (q (q (w 0x36e63a98aea9b57 0xc2a6ddc3af07d5 0x12ec3994dbd95f6 0x16346cc4dd58972) (w 0x107c6d04dd78b22 0x20943f64da18842 0x2dce37c8b729bb7 0x25826f0c4dd1b31)) (q (w 0x272a4b0c10d1692 0x28044fe89f5170e 0x1cfc3a587550eb2 0x360408389069693) (w 0x28041d789e305ee 0x241e2b789b31502 0x2ae2540c5590b79 0x22c0b84ab98ab2))))) (q (q (q (q (w 0x2e161b88b8482e3 0x27ba6f1c1c5068d 0x1b843718a011982 0x27e4210841d0be6) (w 0xc9a6f2cb0f1b5a 0x37a617b8de7875e 0x26644e58deb820e 0x83c4be8343068a)) (q (w 0x278c4f7866d0bde 0x107437086e31402 0x379437b85ef8842 0x27e44d98a6f161e) (w 0x1b8c4fc4de59b5a 0x21c42f74ded9b5a 0x1be441488251722 0xbdc210841f0dba))) (q (q (w 0x272c4838ac08bdf 0x179c2fe897d068a 0x27bc37b8421083a 0x37be6d689f91bda) (w 0xd144e581071bcd 0x37ce08383289be3 0x2e446f8897d041e 0x17bc4fe8def10f2)) (q (w 0x278c4d986f705ee 0x27bc3368dad13f2 0x10644e545ef9bda 0x26641a1834112fa) (w 0x27e437b85ef1bdf 0x26cc6f689ef1b5a 0x17be6d689f91b92 0x27e259ec5931679)))) (q (q (q (w 0x362a6f6cdad1b92 0x16cc66e830b0ac6 0x27ac48386df15c2 0x1f7c1a286251396) (w 0x36b44fc8de510ca 0x26cc17b85ef0be6 0xca408389e2920f 0xbdc483897d041e)) (q (w 0x19b42f388791722 0x10742f785f31bda 0x27e46f784211366 0x241e6f689b31b5a) (w 0x249c0e08dd70b75 0x106410789cb107a 0x2abc4be4419883a 0x21d448389e30832))) (q (q (w 0x10746f6866d0bce 0x36b44fc89b30842 0x36fc2f785f31572 0x10666d689f90bde) (w 0x17be5008961124d 0x107c20e858b0b1a 0x163c2f7483d8ade 0x107441e8d990b22)) (q (w 0x107e4f1856f083e 0x2e4419583af1b91 0x83c0838d811082 0xd0c1a0897d1396) (w 0x15bc4f1841f1332 0xdcc0dd8904883f 0x27f462a8bb9124e 0x1b8450089e31b62)))))) (q (q (q (q (q (w 0x25f44e5820f0c52 0x17be0ca83430682 0x1a468f80ff1a95 0x2414470892701be) (w 0x378c10781c70382 0xbdc0ca897d068e 0x2dca41ec9b31332 0x1b844fe8a010dba)) (q (w 0xd144e585370ab6 0x26646d689f9107a 0x16ec29b85ef1366 0x1b8c4f7841f0b66) (w 0x27e455c841913ea 0x27d458c89b31b5a 0x10666d689f90832 0xc5c20fc2850ccd))) (q (q (w 0x27ac1a181f50bb6 0x32d42f985f512fa 0x27f437c89f51bb2 0x2d244cc83af1bba) (w 0x1cfc50087591396 0x1d2c4d98ab90eaa 0x10666d689f90832 0x37840a2854d0a69)) (q (w 0xf046c241458832 0x162c2c68a01124e 0x51425c89e31b32 0x106427484191366) (w 0xb1435541459b8e 0x17be1b683088833 0x278a41ec24108b9 0x22c0624145828a)))) (q (q (q (w 0x238610382489083 0x117a482c43308b1 0x6b41f649078892 0x17746d285d8924f) (w 0x26ce279846092c3 0x141a4f7c55915a1 0x10746604ad18ab6 0xdb41f64ae18842)) (q (w 0x2dce03a845a9693 0x356a62ac1071361 0x32d63a1846b09c6 0x2b3a114c2a10451) (w 0x1442274acf85a2 0x330622c8461097e 0x33761dc83bf15c9 0x9fc6adc03903fd))) (q (q (w 0x85a6c0c5db0bb2 0x36162f385eb052a 0xc9a6c5c33d155d 0xe243904d998d8a) (w 0x35607480d49b4b 0x51a5e5c0cf1795 0x13a400a435986b2 0x3c26d4dbf89ba)) (q (w 0xb412344db9482 0x22ac1854dc7806e 0x1be41bc8b329157 0xaac26386969667) (w 0xca408389528d2f 0x326c3dd8a6f1b93 0x17cc3148967058a 0x17ba6ebc1d1039e))))) (q (q (q (q (w 0x17be36e81cd03a2 0x1afc3ff8a8317c9 0x376643785e897cb 0x334a6eec6430b99) (w 0x1b6c3218c9b1742 0x182c49e895b058a 0x259a305c5f30c32 0x19b42f44ba18c52)) (q (w 0x378607889fe99a7 0x266a6f1c52112a5 0x25aa6f2c3730336 0x37b63728de39bc6) (w 0x1b946f7c52112d5 0x37d627b84609be3 0x2e562ec85371729 0x326a6fbc5cf12b5))) (q (q (w 0x19b45d04df9858a 0x17cc0e981cf0bd2 0x36ce6d9895a9bf7 0x37226f1c74b1bc5) (w 0x31ba6e4c1d1039e 0x257c4b381cb00e2 0x17dc30080e9127a 0x2a244ad8c650c0a)) (q (w 0x30ca0e5c55b1ada 0x35b44ad8ad10dae 0x1fb4433855b0396 0x25140e981cd1b92) (w 0x1b844b941cb9bda 0x25ac6f18db09867 0x375c4a44dc98396 0x25ac6f1896302be)))) (q (q (q (w 0x37b44a28dc90396 0x57c317893c82bf 0x57e0e5896b1b92 0x57c0e5c51f12ad) (w 0xb145d0415f92a6 0x2e8669585e892c7 0x182e308860b12cd 0x1caa308c9631935)) (q (w 0x37ec4af49638fde 0x1b8437186f712e6 0x1b8c4af4c9b961e 0x326c4328b971a57) (w 0x326e0e686db0c86 0x256a6e4c6231809 0x57c4b78dc91936 0x2c644b34c9b8eb2))) (q (q (w 0x2cec4b94c9b9936 0x25140e881cf0dc2 0x2cee64d89491bda 0x257c6e4cdfb1865) (w 0x19b4695460b8c16 0x1cac37b875512ce 0x1b844b986f9075e 0x2e4443a88d10c16)) (q (w 0x326c4a48b3b0fe2 0x57c4b78ded128a 0x2d2c1898d9c8c17 0x2b1a59dc5f912b6) (w 0x17ac67a843d00be 0x257c53c89671676 0x74c37c83af0dc6 0xd0c49e815f12de))))))) (q (q (q (q (q (q (w 0x21d43e083411292 0xca45c888d10fe2 0x25143058953020e 0x30cc0e881cf1bda) (w 0x2b1c2f98610958f 0x41c19487f10f82 0xd0c1a0893d1292 0x25140e881cf0c16)) (q (w 0x3722305c9531bda 0x190c2e68865161e 0x257c4b3895b0db6 0x73430b86290c46) (w 0x17cc0af896f03a6 0x1be42b98bf28c23 0x1b84371897312be 0x17344328a83158f))) (q (q (w 0x74c0e686db0c86 0x255c0af896f12a6 0x73c6f94b3b8c16 0x2cec6d94c9b83a2) (w 0x73c6694b3b8c22 0x1d044b98d2b03a6 0x37e44a483410dee 0x234446587c510e6)) (q (w 0x2cee59d893d0c22 0x2b1a64dca6f1935 0x57c4b789531676 0x24f259dc60b12ae) (w 0x257c2fe85f51b66 0x184659d86110dc6 0x25cc37c857316a5 0x25140e881cf0dc2)))) (q (q (q (w 0x182c4ab89531bda 0x30e20afc15f12de 0x57c4a4860b8682 0x254c6f7861112ce) (w 0x57c2f7894082bf 0x10cc5ca8d928bdf 0x1b742f9860512b6 0x37da308c15f1282)) (q (w 0x7342858d9d084e 0x57c4a086dd03a6 0x256c2fc8d2a83a7 0x1846308896b1b3a) (w 0x1d5c4ab8ac712cd 0xd1428486f70aba 0x17cc308893d1bde 0x2e4447c88d103a6))) (q (q (w 0xc3419480d701be 0x25246f88945020e 0x7340e881cf0bde 0x2bec0af89410dba) (w 0x30ca0e9ca7510ce 0x74e0e98def0df2 0x25120f8c1f104a1 0x7440e78df11be6)) (q (w 0x1bba0e7c1d30fda 0x124c2ec41d18c0e 0x17be1ad8b0483a7 0x184624f82870cc9) (w 0x35c1838c9b0fbd 0x1c7c284894506b6 0x7343a5855b0dca 0x73c4b7815f1282))))) (q (q (q (q (w 0x35c5ee415f8396 0x73625c85bc8397 0x37ba0e7c4830a91 0x2cdc2de415f82be) (w 0x57c4a944b99aea 0x23e61e7833082bf 0x1ad435e84bb0d35 0x250606b8c64927b)) (q (w 0x1bba4a2c5371ad9 0x2fec5f949498bf6 0x255e5af87de92a7 0x256e0e184f51995) (w 0x1702411c4211045 0x17dc62e44218842 0x257e2fb8c528b83 0x330a4b3c5fd191d))) (q (q (w 0x1b7c44e496b8bea 0x226e0cd889a913b 0x34224b7c01718bd 0x67c2d049738db6) (w 0x2b1e3a58db08b43 0x2cca582c4771969 0xccc6154b338dba 0x2c2639c8b08966f)) (q (w 0x120259dc1ad16ed 0x1d1469144818906 0x2d7e3a98be896a7 0x224a4dac6d91369) (w 0x1b6c68648938dbe 0x2e562fc8d3096ef 0x25925f4c5f91929 0x1b546d049658db2)))) (q (q (q (w 0x17fc3028a269857 0x263c03c88f09867 0x263c03889fa98bb 0x323e0f78d0298bf) (w 0x16fc0f086df0b9d 0x57c06e8cbe992b 0x2bd62b48af49937 0x2d52308c61102e5)) (q (w 0xa341a780c9008e 0xca411a830d0612 0x2e443e287e916d2 0x2d560af820f05ee) (w 0x2d5411a826b0611 0x83c17b87c50fd2 0xa643b4823496ab 0x2fa410785f919f2))) (q (q (w 0x11c064876a8ed3 0xc342e78329004a 0x1eec57d886714de 0x51417b86df0f7a) (w 0x17e40f085bf0642 0xc32012c15f041e 0xbdc3f48b55003a 0x10aa5aac321028a)) (q (w 0x173c2e6801f0912 0x9411b8b5510da 0x17e436f87cf1022 0xbdc3b485bf041e) (w 0x57c5f4863703c2 0x1c0c2808828996b 0x2084407842a8a03 0x33ba407c4890e07)))))) (q (q (q (q (q (w 0x9b465a880f0a02 0x21b42e785cd0912 0xc840a286df16aa 0x8d45f486371a72) (w 0x17e42f582370082 0x14060af85bf041e 0x8da407c1e90619 0x1c8a5aac21100c6)) (q (w 0x147c4e74cbf8932 0x2b1e3148ac713a2 0x173a661c4f50b79 0x33be36f830d1b82) (w 0xc961a783510649 0xa345cccb990bd1 0xa842bb4cf5851e 0x34265158d148aef))) (q (q (w 0x197632e83990e45 0x13cc2ae81c50b79 0x214c2c347238eb6 0xbfc19445878f92) (w 0x1a3c2f848538216 0x2d965b280968d1f 0x32425fecbfd172d 0x644434c918c86)) (q (w 0x23b64768015001e 0x1aaa0e6c1cd0b6d 0x224a686c28b052a 0x14ac3ee4d1590ce) (w 0x1fde3fb83ea8a57 0x1bba691c3af05ee 0x2fe43974a97952e 0x12243238ae497f3)))) (q (q (q (w 0x34ae0af85cf0b9a 0x34c61e0810d0655 0x1ca25b9c43516e5 0x62a6d0c6ff0af2) (w 0x15fc5724db1837e 0xfaa6d9c15f0af2 0x2526e4c8c31012 0x57c5fb409582be)) (q (w 0x301e0af8c0697ef 0x3222459c15f1165 0x57c3b04c8982be 0x1e0af80068ec3) (w 0x1d9a1f0c15f07c1 0x57c3b5476782be 0x1f3e0af87ce8ed7 0x1f2a3e8c15f0fa1))) (q (q (w 0x57c3bc47cb82be 0x1e260af87888ef3 0x2b9212ac15f04a9 0x57c1674ae582be) (w 0x33c60af8cf0859f 0x3232329c15f0ca5 0x57c3fd4c8d82be 0x33760af8cdc8ff7)) (q (w 0x2b720afc15f1155 0x147c4c048ab876a 0x1b9437189bc95bb 0x1f363e6884c9baf) (w 0x2d2c50341cf839e 0x378e2198a06909b 0x26026f6c6e51201 0x23426f7ca0703c2))))) (q (q (q (q (w 0x9dc35b4d299a52 0x17d45d04df18506 0x1eca6f9c5bf0cda 0x85a3d9c1ed0ed6) (w 0x1cba6fbc7cb0f72 0x1b8c51e4df98afe 0x544314dfb8dc2 0x37f650e8019001e)) (q (w 0x300a6ffc3e108d1 0x1b3c2f44c038702 0x380e58783291c03 0x258c5b44e059722) (w 0x381e1098679077e 0xc3224bc497197d 0xbc1244cbf83c2 0x21242a2402f849e))) (q (q (w 0x8c3d94e098f8e 0x1a923d9c3090616 0x19cc3948e0b894e 0x22b444888a51506) (w 0x95c12f839e9c1b 0x3846147867a9c1f 0xc9c709cacb14b9 0xb422d4e15875a)) (q (w 0x232a70bc4350a1e 0x83c39582350f7e 0x386637c866d0bfa 0x386e17b8107064d) (w 0x387652082eb1315 0x283270fc63d0e39 0x388e5228e218a42 0x1fac11c4e258dc6)))) (q (q (q (w 0x38a61078b689c4f 0x38762fd85ff1c39 0x29e25d2c20f1749 0x148c6fe4e2b8df2) (w 0x52631e81489c5b 0x293224ec66d0939 0x15f46034e2f8dc2 0x1bda718c72b14ca)) (q (w 0xe3c38e4e338c3a 0x1b5436c8a49134e 0x2cb43774e358c7a 0x188c7114b2d8df2) (w 0x28ac31e84330bb2 0x29243a98e2c9c6f 0x11dc23886ef0daa 0x188c0a44e2d88f6))) (q (q (w 0x38ee3258ae49c73 0x388a71ec6230ded 0x83c11c4e3f8dc2 0x390e06d8cf09c83) (w 0x11c423b847b1a4d 0x9cc1b287ce9c8b 0xc242e680250ed2 0x1eec57d8867161e)) (q (w 0x1b7c0f082350f7a 0x269c10782f71492 0xffc1a089c11c3e 0x18cc157840b0676) (w 0x262c71b85f90b7e 0xee41398cb4804b 0x2bec17b8e290612 0x17343dd8b0f14de)))))))) (q (q (q (q (q (q (q (w 0x16fc0f087bd10ce 0x2f842e643ff8bf2 0x29046078a488c67 0x387a3b4c7570e9a) (w 0x2f861308a491802 0x2f846078c210ded 0x83c71f8a4d0ed2 0xabc4c586e51382)) (q (w 0x29123b4ce231c6e 0x8d2600ce210dca 0x27041078e4787fe 0x269c36f81e11802) (w 0x38dc2fc82af0ed2 0x1da671f8a4d1316 0x963b480251c45 0x1da601283451c45))) (q (q (w 0x522600c55b1439 0x300271bca2b0c4e 0x22b44488aad09aa 0xabc71a871b0dde) (w 0x11dc17488ed0c7a 0x2924336847108f6 0x941758a411c3a 0x38b271ace3f149a)) (q (w 0x1354556888f160e 0x387471a87531bfa 0x11dc17488ed055e 0x2934336847108f6) (w 0x941758a411c7e 0x1da455742e99492 0x29241748a450e9a 0x52451542e9804a)))) (q (q (q (w 0x38da0a4c5f30bea 0x22b44488c5b0c86 0x1b5470e84d58dde 0x38fc5268aaf148a) (w 0x941758a410ed2 0x13523b4c2e9055e 0x293452082af0daa 0x37f428f8d2689ab)) (q (w 0x13545228759111f 0x38fc17487690292 0x11c401282eb1482 0x28d2012c47b08ee) (w 0x291401281498dc6 0x2d0c11d40259c42 0x11c60e385bc85d3 0x1c2223bc0690471))) (q (q (w 0x36bc489447b8df2 0x356c2ec44d59492 0x1da631e825d0bb6 0xbd2476c4ff1049) (w 0x22826adc45f09ea 0x2aec2ed4daf833e 0x18f413282611456 0xdb41b584d484cb)) (q (w 0x173226ac35b0c7a 0x32e2137c26f04e6 0x2ad41f54abb8aba 0x12762fa849c9c3b) (w 0x1d543a58a411492 0xebc506851f143a 0x99437b86e51382 0x944ec82af0686))))) (q (q (q (q (w 0x38fc5268e21148a 0x348a132ce25146a 0x2764157810709aa 0x1b944e08e45004a) (w 0x38845228e3f149a 0x2872132c265134e 0x2834359851f09f2 0x135631e863f0de6)) (q (w 0x83c0f086df1c8d 0x13541784e218bf2 0x94130825d05e6 0x287428f8a0c85e3) (w 0xbcc17886f70eaa 0xbc6012826104ba 0x135617c82fb1911 0x996711826505e1))) (q (q (w 0x1bba178c1b307e1 0x14143904c898dae 0x7ac3d887ca9c4b 0xbcc34e8c209c5b) (w 0x994012826104ba 0x2912012c2650c5e 0x9650680250a42 0x2b9212ec7d11111)) (q (w 0x18f42ed42618ce2 0x2d1c4378c5284cb 0x2c3c4b3814885e7 0x37c0f083070fbe) (w 0x1da44c589131456 0x2f841a28395134e 0x18fc01286b51482 0xd6c37289c10c7a)))) (q (q (q (w 0x29243708a4d1c3e 0x1cbc2b98e448293 0x29043718a350cda 0x18f431f80250d6a) (w 0xfb43ff8a831802 0x18f438d8e1f06b6 0x27040a489d9075e 0x29243708a4d0dca)) (q (w 0x28742b1891290df 0x276443781b3034e 0x18f4524871b0292 0x2e5c5888cb48293) (w 0x238c1bb836503c2 0x28ac437c6dd0c86 0x262c3718a350ed2 0x27041a08345134e))) (q (q (w 0x29165948e1a8ed3 0x3912588c3af1c5d 0x2c440d98b29948a 0xd0c4d3836d1382) (w 0x1b940a4876913b2 0x18fc01286b51482 0x2c445944be18c7a 0xd0c4d3836d1382)) (q (w 0x1b940a4876913b2 0x18fc01286b51482 0x35c4154b298c7a 0x1b744e082f70616) (w 0x28741a189a706da 0x2ca40d3891317c2 0x1b940a4876913b2 0x18fc01286b51482)))))) (q (q (q (q (q (w 0x386c72249138c7a 0x269c48987df14de 0x1da44ec8b110686 0x9435a8a410292) (w 0x1b944e0863d0c7e 0x28ac0ec82649227 0x1b845268c0f1c32 0x1b8c1628a35041e)) (q (w 0x276458889131316 0x1ad452081490ed2 0x270431e863f004a 0x1be438541498dca) (w 0x5260a486f68c7b 0x1d6431fc51f1439 0x18fa35ace450292 0x18fe72281490e96))) (q (q (w 0x1eca3b4c1d90491 0x38a418583270192 0x2e1404b821505ee 0x1be436e836d16da) (w 0x29d446887e91722 0x3261d78e2b1192 0xb144c587690b99 0x16fc32185f5093a)) (q (w 0x232443380250db6 0x9923b4c6f914f2 0x28ac4d3898b03ea 0x81c3b480c9041e) (w 0x29e44688b910656 0x147c50e87551482 0x270450683af020e 0x1be437186e5146a)))) (q (q (q (w 0x5244f986e1149a 0x18fc52486b513b2 0x30820a4c1490de6 0xc243ef8b0f12ce) (w 0x524557898b03c2 0x38e451586df05ee 0x1b843728a4d1382 0xd6c4d386e3146a)) (q (w 0x9963a68e1f071e 0x22fc58788691ab1 0x18fe2df88b7117a 0x52235ac62f1315) (w 0x2fa435a47699842 0x19b45f988cb10e6 0x28d40a485730ed2 0x283437289c10dc6))) (q (q (w 0x29243708a4d0df2 0x35bc49947b384ca 0x9456487f506b6 0x83c557898a804b) (w 0x1ecc50e8769004a 0x293451a89c1141a 0x1b8437186f10dca 0x99452481490be6)) (q (w 0x943118a2a804b 0xf9c53c40258292 0x222c46680970d4e 0x21c4587887514ea) (w 0x99637c866d0c86 0x2b921f3c6b50291 0xfaa35ac6470c8a 0x2924642880906b6))))) (q (q (q (q (w 0x259c24e89a710f2 0x28d44e083af1c42 0x52437186f10dca 0x27643b482c50d3a) (w 0x1b8452683e7004a 0x1bd40a486231456 0x1b7c18440258292 0x372404b414983c2)) (q (w 0x38ac58083ea87cf 0x16fc0f08ddc8ed3 0x32343e547b38dba 0x24ce01b81fe9227) (w 0x262e2e78b450b95 0x1ca24d3c2f90611 0x10aa4e0c5750cee 0x4445e149d981c2))) (q (q (w 0x960128e2293e7 0x3822506c3a91a39 0x1d9a50ec4830a4e 0xfaa515c7cb041a) (w 0x149c3844a35858a 0xd943854a418df6 0x7042094a498dfa 0x2c461358ae4949b)) (q (w 0x2992594c6f917e5 0x1f2a5a2c6d5152e 0x2d22035c06b0efe 0xce420a477f8366) (w 0x2e163c487b69693 0x192438484830d49 0x22b444888a714ea 0x2e165c282189787)))) (q (q (q (w 0x1bba5f0c0d71b25 0xea43e74c01960e 0xf445a44c218766 0x356660c8a789693) (w 0x2fcc6b7c6c70bd1 0xa642f44dc98cda 0x8bc1844ddd8522 0x2e443f483eb16d2)) (q (w 0x8343b54e199012 0x12cc25386aa841b 0x27c60d789f0894f 0x1c2a70fc1bf0b79) (w 0xa2c10d4e238c9e 0x8ea10dc2370476 0x12411b4e2f80d2 0x38de3a9871e9c6b))) (q (q (w 0x8e271cc6fd0e15 0xdac1834e3f858a 0x7941834e4583c2 0xdc47114e4786d2) (w 0x8be1178c529c47 0x392630984f308b1 0x392e32b861f0d79 0x2b92726c3611c71)) (q (w 0x344a727c43f0416 0xda41834d13803a 0x19d43974e5183b6 0xbdc0ed8a769ca7) (w 0x26c02e4a7783c2 0x1c041a7872c9cab 0x269e1b289a69caf 0xec61d383b10f95))))))) (q (q (q (q (q (q (w 0xc1a384c6cb0e11 0x10321bac1db06ea 0x4240664e5984fa 0x9c411d40cd825e) (w 0x396e25f86b28213 0x7fa085c10b1945 0x941e646618cc2 0x99e0128266879b)) (q (w 0xf2a58fc025163d 0x945c443cb804a 0xe2601283889713 0x2d5a5cfc025173d) (w 0x945ce4b57804a 0xe060128380973b 0x308a5bfc02516fd 0x9459b4c23804a))) (q (q (w 0x2be60128af8966f 0x462614c0251851 0x946344119804a 0x2d660128b5898d3) (w 0x3a5f5c02517d5 0x945f7400f804a 0x322e0128c8a97df 0x6200ac0250029)) (q (w 0x944a64019804a 0x328e0128d60929b 0x2d4a154c0250551 0x945b84b53804a) (w 0x2d7e0128b5e96e3 0x36fa567c025159d 0x946d24d61804a 0x960128c029b4b)))) (q (q (q (w 0x2cda601c60d16ad 0x3c43f4dbf8eb6 0x397e08983309cbb 0x1f3a730c2c50d59) (w 0x1de41be4e638756 0x2b941db858686fb 0x13a4332458799ba 0x2aa42d9871b09e6)) (q (w 0x6442f4aa98e72 0x644234e65801e 0x13746b0800f1ccf 0x13746644e6989d2) (w 0x544304e6b89d2 0xf32736c00f0032 0x5472e4e6f8716 0xe0c5674e5d8032))) (q (q (w 0x3c00c88349ce3 0x10441e48ace9ce7 0x2b3c6184e75882e 0x2b3e73a838318d2) (w 0x1c4a618c5bf0b99 0x1b2c1844e7786da 0x3c00a8e669cf3 0xd741b487ce9ccf)) (q (w 0x39f61b988fc9cf7 0x173a73fc1af11a5 0x18b46ba4e818b7e 0xb5417082669d07) (w 0x3a16316824b05c3 0x3a1e0dd81c51249 0x2362744c1c11245 0xf6c1334e8b9b1e))))) (q (q (q (q (w 0x39c45a44e8d87ba 0x207e37d881e9693 0x39c6279862d0d75 0x3a3e1b481e50611) (w 0x39ca748c2b707d5 0x547324e73802a 0xf261e482669ccb 0x63210cc2910431)) (q (w 0x3a244dc418d80a6 0x18b46608e708523 0x88472f4e8985d6 0x7045a48e749d27) (w 0xb741e54b498ea6 0xf261e783c89ceb 0x2bfa74ac6750e55 0xa041024e9787ba))) (q (q (w 0x3a661258ccb018a 0x3a6e2c685911cb9 0x38463958e1107d5 0x3a6603c84f51d31) (w 0x99a5b8c75b16e1 0xfaa3bece8d0efa 0x19d43534e9d99d6 0xbc10282489d3f)) (q (w 0xf6e1ed8af89d43 0x27ea57cc2d10701 0x63a751c1130222 0x2a2c04b46978d2e) (w 0x139427888d69517 0x3a9e27c85bc9d4b 0x1ae2754c59111ad 0x1b46684eab8d16)))) (q (q (q (w 0x3ab63a78cac99a3 0x176a60cc66d1831 0x1662310c6570c42 0x1d5437b4eaf88de) (w 0x2e6c5e64eb18c56 0x3ace02d822a9737 0x3a7a75ac8091129 0x1fb41934eb799d6)) (q (w 0x18ac3a486f69d73 0xabc0ec88e09d77 0xbf464e8d1c91c3 0x1b2c3954c9d8e02) (w 0x334616f8cd09d7b 0x17742ed842f083d 0x7d43178b19062e 0x19c410985e89d7f))) (q (q (w 0x38ee3248e3a9d83 0x36ca761c74b155d 0xa543954ec58c9e 0x1ab425486a69d8f) (w 0x162c2c788d69d93 0x153c2af8e5c9d97 0x3a761d98e9c9d9b 0x113a74fc2b71d3d)) (q (w 0x12de22e8461096e 0x314a767c3b31bed 0x7645cb4ed19aee 0x3b5614e822a9da7) (w 0x1a5a1d8c7670761 0x13bc2de46978dce 0x235c299869689df 0x16dc2dd84911baa)))))) (q (q (q (q (q (w 0xf642c987330382 0x1a5e2c98d868a67 0x37fa0b6c13f02d9 0xfc26c3c443087e) (w 0x30a0dac1b50592 0xad46284dd58146 0x398e1d28e62856b 0xfba76bc3b51a6d)) (q (w 0x1ba452b43ef8592 0xecc15f8df69db3 0x20f42ee4edb8752 0xe261c4871e907b) (w 0x6e45c48e750821 0x3b7658785009ceb 0x3b7253bc1df14ed 0x173443688650f8a))) (q (q (w 0x3b7617b85bf03c2 0x399276fcc1d0cc9 0xe3c2664ee18b1a 0x35fa266c74d0682) (w 0x307474d8c871d9a 0x22ca6bfc1c10e9a 0xcec4ca48b386ea 0x4ec0b54e9b8682)) (q (w 0xc1c2f788928277 0x17be34185f082d7 0x26a2449c1c1123d 0x265a766c99f1632) (w 0x1a0c35d4ac7958e 0x176433085dc9dc7 0x3b96168840e8cc3 0x3b9e5878a831b91)))) (q (q (q (w 0x2fde0ac808317ed 0x2d22774c4490be1 0x323c1e44b498672 0x392e2798e4a991f) (w 0x3a8619c821d1d41 0x3b8a2f7c4490bdd 0xb6c5f84ee389be 0x30c62fc8c3097e3)) (q (w 0x2c045d34eeb90d6 0xebc59f83ed1ddb 0x195c6c08c369ddf 0x2af26c0c61d0e92) (w 0x305c5cb4ef19506 0x3bce2c885b2982f 0x1dac73d4ef589ba 0x2dac3f58b689def))) (q (q (w 0x34da3f5c3ab0412 0x3bee7148ef98fde 0x30a249c49312a1 0x124c38d4efd8386) (w 0x98633782608927 0x15ac276808b0941 0xc222b5c65f085e 0x3bb45bd4eff83b6)) (q (w 0xebc70e830a9ddb 0x184c2f74f0185ee 0x32562fc8c948bdf 0x35e223dc6d508f5) (w 0x1d3c7254d798eaa 0x348636c8d209c97 0x742329c26d0ca5 0x1b7c4074f038daa))))) (q (q (q (q (w 0x3c162fd8c5a901f 0x992783c5ff1c81 0x1b745e742658bea 0x1ece2fa87b2979f) (w 0x3a3a066c4ff0199 0x7145b84e8f8dbe 0x2ece36e8bb296e3 0x2f3273bc6dd1ced)) (q (w 0x3b0c75f4bcd8db6 0x2b3e19c8ace9d7f 0x38ea41ec6271079 0x18d435a4e3b8c6a) (w 0x361e20e8d868d6b 0x982299c7470a65 0x84c67a42618c6e 0xbce2fc82f299eb))) (q (q (w 0x3272761c5f91db9 0x17d460b4c9d8772 0x14060f08500982f 0x393a31fc5fd0c7d) (w 0x70c74c441d883a 0x18e631c8d2a9c9f 0xc62695c39b107d 0x3b761cd8e9981de)) (q (w 0x1c7c1428acd0cc9 0x141c24c86f70ba6 0x174e3a5855b0e36 0x334275fc3431d7d) (w 0x1b7c1ff4cd1836e 0x3b0e36f8ec287ff 0x3b8677a8ee10b65 0x16ca633c19518cd)))) (q (q (q (w 0x2e4a784c58d0a9e 0x34dc5d088d10d9e 0x13947394b938cda 0x3bae77587e49743) (w 0x3b5a785c6231465 0x1f042804f0d8b02 0x14642f54f0f961e 0x3c463f688710656)) (q (w 0x1a9a754c58d1d51 0x31243be427384e6 0x97433f477d9d1a 0x19fe0ef830c84bb) (w 0x3202624c4430a39 0x3bb41f64c818b1e 0x37a428c896a9ddb 0x23444658b9110e6))) (q (q (w 0x179c6a08de88a33 0x146469b85150a2e 0xebc2df866d0bea 0x83c6ab89668a33) (w 0x2dac1068e7a9aaf 0x16fc51c420d8fd6 0x6ec75485b88fd7 0x26142fb89868b73)) (q (w 0x13746d54b6b9866 0x3c4e5ac871e9867 0x23c278ac819088d 0xd743294f1780d2) (w 0x2bec433816a8ca7 0x7a40af416b83c2 0x3c6636f8e47060e 0x345278dcc211dd9)))))))))) (q (q (q (q (q (q (w 0x1bac4e24d1595f6 0x26aa78fc6e31e3b 0xdc58a4f218dc6 0x18342198b4b0cc2) (w 0x2c5627285b48cc3 0x2652791c0e715ed 0x15a46d34f258dca 0x3c9e01b850e9b4f)) (q (w 0x24dc60e8ea90b6d 0x277451087531536 0x23c40e38cc29e53 0x3ca4080812b00d2) (w 0x28843a9855b131e 0x13d44784f2b93ba 0x156c79485bd033a 0x6544ee8a210ea6))) (q (q (w 0x387e27a8e1e9e5b 0x3cbe04380ed02e5 0x3cc62c880a30321 0x81278fc5211e3d) (w 0xbe124802f0506 0x34ca1e3c255078d 0xa7c1334d338aa6 0x3cce3728a20853f)) (q (w 0xed44558be51dd9 0x1c825f2c19f0b02 0x156c0dd80ed0c22 0x184628b812a81db) (w 0x1f3a79ac51f1441 0x39521afc35f06de 0xed4776436f80da 0x3cde17c830a9cab)))) (q (q (q (w 0x10cc79cc4f508c1 0x4f40b886649e77 0xb7c16982671b4a 0xb4e0738bba82e3) (w 0x91c11282df93f6 0xd6c0ec80ed02e2 0x28bc36f830b061a 0xd244788937122e)) (q (w 0x186430a860f12da 0x39c4fd40ed8ab6 0x18563738a5682e3 0x9a41f946198dc6) (w 0x3aa2332c369060e 0x16d42308bbb885a 0x24dc47880ed09ea 0x1cb2076c6e30ab6))) (q (q (w 0x386a6d2cb9111a2 0x31740764a7194e2 0x8b40ca81af034e 0xb7a076ca2113ba) (w 0xabc48b8b170376 0x29141f8835b06d6 0xd2417b893701da 0x28842ad8d7b0642)) (q (w 0x1fb457d83af0a3e 0x27746f48a6f0ffe 0x3b678f81070a42 0x12d428e8f151cf5) (w 0x1cbc5348ced007a 0x16040bf812b07e2 0x2344076819f17ca 0x1e5c3d587710ffe))))) (q (q (q (q (w 0xebc3f98a6f1722 0x3c7c08385e31bd2 0xf629089dd1486 0x3b61d6819f1489) (w 0x1b8c290803d0c31 0x1b7c5768b0a807b 0x295c3b783c1145e 0x1d4c2ad86e71e52)) (q (w 0xf41f286e31442 0xf62908f1f0a3e 0x3c8216fc51f133d 0x32fa01ec521007a) (w 0x198451783498dbe 0x19866f486148c33 0x19843f68afb0c31 0x3cd44c782f7020e))) (q (q (w 0x148478f86e313ba 0xf045384619807a 0x295c7968f291e56 0xf942cd855b0dce) (w 0x3c7c01e85211e6a 0x3c8201ec6e30c32 0x240a01ec03d0a42 0x148451046199d0e)) (q (w 0x29c62358eae8cc3 0x245a585c9410079 0x198257bcaf70a42 0x6421146619616) (w 0x10ec21c847d002a 0x198628f86608877 0x3162585c39518f5 0xe5471b4b1781ea)))) (q (q (q (w 0x1986371866097cb 0x2bda5d8c1071761 0x2bde01e80df01ae 0x1bb428f8c651555) (w 0xf406b85e315ee 0x154c2b28e5c807b 0xefc1048b6895ef 0x33b636f8b7a997f)) (q (w 0x38de16282c911b1 0xc1a73dc09b0179 0x3492757c89f0396 0x2d0c1834d258fa2) (w 0x38740a44b438476 0x3c563208ec29c3b 0x33c618382fb19e1 0x140278fc5530a0d))) (q (q (w 0x1f0443a834901c6 0xbdc3f687f115f6 0x3c8603c824e81c7 0x103a794c16b0f21) (w 0xf8a796c2eb067e 0x240279ec25704b6 0x143279fc9b106d6 0x10ec00c800f01e6)) (q (w 0x344c1a4450d8cbe 0x30c443687c50fd2 0x1b7c2fc81e11d86 0x133232fc20f05ee) (w 0x13361c7834117da 0x156c38f840115a9 0x3b0e213889c9a27 0xc1a7a0c521131d)))))) (q (q (q (w 0x65c7954f439b82 0x1f9c08c8797126e 0xe4c1c183070552 0x37c4b683e506b6) (w 0x2f940f089170e3e 0x156c7a08521145e 0x3d062ad8db88707 0x1bc04ec09d017d)) (q (w 0x31a438f4f4585b6 0xf5e1eb8d949e8f 0x3a826cac0df1a41 0x3d2612b82eb0c5a) (w 0x37fe099812f1bfd 0xf5a7a5c4230a0d 0x35b458443d78d26 0x7042cc46938ab6))) (q (q (w 0x13742d94f4d8b66 0x3d4627485b29e9f 0x2aba5ebcbd71c35 0x138c7794f53868a) (w 0x3d5621d8ad09de7 0x3b4a7abc3c11aad 0x19046184ed390ce 0x3d6e05180329eb3)) (w 0x3b9a771c6131dc5 0x309c4a14ee7841e 0x184f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,99515802632220),(18,633893309312739995191453434013),(20,130868728892618215167950853),(21,7674638256168252850309),(23,586853704731351957705168593062),(24,127557309087877),(25,66800826099900788803485832),(26,125355601207437),(30,1139537711398051893),(35,13208337187768711176199),(53,2150079032935904588249800676261892),(74,389300641935207681905832873525591345864708),(75,14020088513050473963580),(78,62870636662084321626095751),(100,314474553079777614694311190581),(102,129660504112334830194294803),(106,99516138307731),(113,93997782959210404992327709),(118,3210026235790281318431),(132,89464532510091380156342280),(133,1396163717401862163),(138,10604437637),(139,12215107735),(140,633893309312739995191319216287),(157,52292129844540398049067155),(162,1491011),(164,11363649245956354228265),(166,2576175538829464527169595507990557),(173,11363757332347545362452),(175,419247152002633912475140212974032112369668),(176,1026920227353051177),(179,126458804101254),(180,11363865449525263376434),(181,8458398706495535807934369781587988),(182,66499000473372251483439244),(184,9150292207624044707960),(193,93091568047714663261249556),(198,67102393472023290715431047),(218,11806425167262682431505),(222,13245334237813953413158),(229,14764515349),(230,1153045214430617760),(231,2515281262251981717995589676318748),(232,1693419988130340905),(233,1044961021658767556),(235,1035923583082487942),(245,10773132750418941878276),(246,10773348923201055662084),(248,70124486732196270763475077),(255,810742502202318980),(256,1026915284316102788),(257,1026919682362613892),(258,1026919682631049348),(262,3300664114626700120080608365352217005864927236),(267,10846928735012546469894),(268,10847144917140509089798),(269,6004321182859828938078344638955526),(276,1144046262788145329),(277,1035927981531652230),(279,886398317425758372751909134373),(281,7261894951168312449307894763348000),(298,1806001728584532012),(302,311994441502579288907440308268),(304,279808000370424893023302664236),(306,108505778346419773397311553),(307,102266259734690),(311,107598678058756990325727277),(313,111225344864159680141066285),(314,130870204740245898366582796),(328,7121262956101197283358),(331,1396146124410445839),(333,128452426897000134244352014),(335,860289795288826018),(340,1085473625552068770),(346,314470018906806646047871598609),(359,277330607695589446404865884176),(361,8117414157133750182035),(367,123157382619188),(368,1085469776657326242),(371,72845455256526777146785932),(372,11400556238304780255240),(376,1441205211435089968),(377,33249260523574189116170278),(384,14646976032994075500562),(387,1387141674136010772),(391,16711139414),(402,1396149423549374502),(420,11363649242107862130708),(428,981889732597473426),(431,14905446628856040898589),(439,59848063818106017361830023),(442,11363433064927097757716),(446,262462633392378466706752110620),(448,869298643609600157),(449,2854839792378200246457136099350596772266958901),(452,9445872497402972487837),(459,1031425481885720733),(462,5152281742740121736583994464714894),(472,2150098845719631791801134055735300),(483,311992928758686608703401328670),(484,869299743725289634),(485,869299742987010207),(486,1148524020670759074),(490,13208364209916567396422),(491,9445881507353221144751),(493,860288146021327007),(496,1842008532686258180),(499,309521886228262374873621823536),(503,2576145825245948775514051426123793),(511,89767428043307229095829545),(524,111225344864159681416273961),(526,17614360255194815450199064448174727207),(527,1135039063399170237),(528,216060880781411),(529,887298196832829572),(530,896305396087570564),(533,178125984538628),(536,112713230590085),(541,125908712800453),(546,1468220762757849094),(547,1468229558850871302),(551,126457663250566),(564,15053020595190753755202),(566,923326993851793540),(568,9445746396615688069265),(569,932334193106534532),(571,10920940892388331929617),(572,986377388634980484),(573,14020097521899533074524),(574,119860593524899),(576,37783433336941040001228877),(583,126941195970631135958433804),(585,9445872508401713119441),(587,1153060606586691772),(590,38388006967746293205024816),(595,13577312602189103489072),(597,86867190407191),(603,1044961570541600902),(604,53174312725013603862994049607857086524),(614,9445872513347166314664),(618,2150190453584401461496005454520324),(621,1080983771162443888),(627,1396151622304153631),(631,9445818456959310471328),(640,7261835529744121302002566739337220),(641,1837518131762454546),(646,626469297182814283415147675804),(652,314470925933374893678213390389),(661,1801492083522560018),(662,129661795582611912733114394),(664,9445746397716005003423),(665,77078171666480788405477496),(683,1139532766213562525),(688,139103321989277),(693,1139536613564719249),(696,119688342092277903713206338),(699,1144046262788169905),(707,144295676237479092629783422816950273032236),(708,16710942806),(714,1148538865956675741),(715,1468220762757849127),(720,10551960984264655495182),(724,1139534415749677217),(732,5192910944804508034723052925460600),(736,13208413748962578186278),(739,11437445226701466550279),(744,107598678058756989990314020),(745,139104932864184),(759,132506654990502),(773,136905372475573),(776,10330604571072852557832),(778,136354945024120),(780,8301899612812734611484),(784,1139543212245196964),(793,2353026940507877404979661744947236),(796,3969690555134157295794631275832246199942234148),(798,14020097521899197530172),(799,943345372953688209717109497897),(808,13429734148748914294828),(809,2515296122367639840116399866781742),(810,13429788191944442740780),(814,9445872508950931742893),(815,3984960646211910934569),(816,139103724535895),(817,1135039063399366828),(818,96725429056282854917668884),(819,1135039063399170220),(820,1135037413527748780),(829,13503521126143398363182),(830,13503584177088541343790),(831,93091567993669817861308421),(839,9408884439712303276198),(841,140204713050337),(842,1144046262788341966),(843,9445881507354093281437),(844,1144045712428294318),(845,1144045712428351662),(858,279807395833728110513388732462),(865,1387154319325175837),(873,15643388477438490722354),(897,32039854985043497856811012),(900,14020088509751603462195),(913,132506252222621),(922,1157494381789249600),(925,2548021),(944,1751936540138848260),(945,1396185707164516383),(946,1022563257273840241868556894227),(947,1787965337157812228),(948,314474553079777614144354091056),(949,1823994134176776196),(950,3318039),(951,16980418785),(952,3514711),(953,126035128903311657187844116),(954,12655038443398636167190),(955,3514653),(956,1751958533056086060),(957,11843318661460032880688),(958,4503148070054836992469201363058833),(959,11806479210458210877493),(962,3481873),(963,3547409),(964,1769972931565568044),(965,126034501461787381667758092),(966,38385793097219529056239648),(969,3449113),(971,3514649),(972,3547417),(975,3318043),(976,36574286183420773679251526),(977,14056927951404959334448),(978,3547421),(979,3383583),(981,3514655),(982,3547423),(984,3252517),(985,107599010140683813456879657),(986,3186983),(988,3252519),(991,3449129),(992,3481897),(994,3547433),(995,14352044320389790793794),(996,14499618272979467206722),(997,1783483730447679532),(998,12876304794493026664514),(999,1819512527466643500),(1000,1842030525603495980),(1001,14942340130748496445506),(1002,129661279064764051601522700),(1003,1787978535861379090),(1006,1801489334743490578),(1008,716158662482231443),(1009,3121461),(1012,3547445),(1013,1117019159478968419),(1015,3137847),(1018,2576175538829575279709225532833823),(1019,19647332235249081641205782),(1021,421967749342159459622661963987299036446724),(1028,3547457),(1029,3219805),(1031,11363649242107861958661),(1032,3318085),(1035,3252551),(1036,3318087),(1038,124826092304153396034289690),(1039,126035128804232467466305562),(1040,14610298737421724516418),(1041,224307217989731),(1042,15385134060406556999730),(1043,15532708012996233412658),(1044,15938536382617843548210),(1045,15100780692),(1047,3318097),(1048,3285353),(1049,3318109),(1050,756685010740740136),(1051,2810177),(1053,3449175),(1054,1031433179473846441),(1055,846777897163399315),(1056,62871706577752443885592712),(1057,1026900988382969956),(1058,864771401797632064),(1059,1134987379439861884),(1061,1143994578694602878),(1062,127554355494998),(1063,1080944183911415920),(1065,1396163716931960851),(1067,80273342496854),(1068,13208337187768711651407),(1069,1044949476517675141),(1070,127557107327109),(1071,819735405523927094),(1072,1035908187637710950),(1073,1008886589873487968),(1075,3416421),(1076,3449189),(1077,3481957),(1079,37783101291044110716018729),(1081,3449191),(1082,3481959),(1087,810728206269186100),(1091,657604719426961424),(1095,123159933731020),(1096,3481969),(1097,8301904120267162320926),(1099,302092432050332777926875299860),(1100,36574286156377732552196128),(1101,26296534901074886576562205),(1102,107598382910851808959569961),(1103,126034354072493372836585513),(1104,314473344264642967556124311583),(1105,1134992872366907445),(1108,3121529),(1109,1441221704109490207),(1113,419247152002633912475140212972383449022470),(1114,127558718455944),(1116,66497856797758229383905413),(1117,132506520920200),(1122,3137905),(1123,8412544059460069523593),(1131,1117012568181407864),(1136,8560118005444689322021),(1137,4612194980714644938793),(1142,126035018222850515277332499),(1148,7121271975400382447766),(1154,127558718456006),(1155,1044962121103302792),(1161,262463237744594295481530769412),(1171,11806353092076257116189),(1177,810742502202318997),(1182,633902075796053850299794063534),(1184,16980385813),(1186,1876061),(1188,1693419988130340967),(1190,1148541615004549255),(1192,9445872508401713119436),(1193,13245334269153927553118),(1195,1391642524783001622),(1197,1013406683718885509),(1199,13208413752811003355174),(1200,8560320682280120287364),(1201,1400689311288770622),(1202,4464580473187998277652),(1203,108203546837467422882455593),(1205,13208440776058035019846),(1207,101167217836179),(1209,14020088513049668231213),(1215,1212485),(1221,59156568563266547544185103954687098884),(1229,36574286156377732686512160),(1235,11363757363134139375652),(1241,1085495068646211720),(1242,36573843258872980180303901),(1248,14093884496543895789647),(1254,314473344264642967556929617951),(1260,1459208065340842005),(1266,1085491218543353992),(1268,8855473082259450224692),(1270,1144014365272825887),(1271,15101173908),(1272,36574286196931570010931217),(1273,100615985537171),(1275,299616552193046385068060434461),(1277,1116972980930379896),(1279,828761848581095557),(1281,810733703222796349),(1286,1720444884026400827),(1294,262472306053471622684423503900),(1301,17613609726801645310645872814238875652),(1306,11806425149670295044137),(1312,14020088509751603486811),(1314,26296534932603932728795168),(1316,14020088509751603191861),(1318,77379554359468630784475295),(1325,11806208974138932199455),(1326,11806208974138932191261),(1327,76473708738601342357446709),(1328,828761848849604741),(1329,6936804533563372576901),(1330,1720444885033271358),(1331,14093884498192558907423),(1332,1720444882952806462),(1333,2353039321721917269672125079879748),(1334,3383639),(1335,3383607),(1336,139652943683742),(1337,1715907196182986784),(1338,3416445),(1339,421971238626495623837783361260723659489286),(1340,14093884496544566927422),(1341,1396183508611162134),(1342,8302039248048467902494),(1343,1396149973036736534),(1344,1153045213625295008),(1345,3383679),(1346,3137917),(1347,314474553190408551085539557407),(1348,1482885),(1349,13614260143428863828028),(1350,2535603292889062664220725840937040),(1351,11363716799950764785693),(1352,1157564209166024768),(1353,1157562001754161216),(1354,9297884160865784561694),(1355,210564597842024),(1356,140204712665245),(1357,9150310206077084893214),(1358,3121473),(1359,1153058406153568368),(1360,1153058409375342761),(1361,12950091770787864870978),(1362,1153054010859307228),(1363,1148557007965921461),(1364,77078356079878331919204533),(1365,123153356210272),(1366,111225640025578959729721392),(1367,140754199969961),(1368,9445561728134338232360),(1369,129757741613225),(1370,2629941),(1371,160950945671151468505186172948),(1372,1843405),(1373,15100977309),(1374,14093884496543291547703),(1375,140754199945385),(1376,1153060607929073872),(1377,1396146124611698710),(1378,140204712927420),(1379,9335174030108284944436),(1380,38388006967746293205008422),(1381,2629943),(1382,140754200436920),(1383,77380587377132908953485472),(1384,16980385988),(1385,1044949476047986823),(1386,1153054010859290784),(1387,11363739315200122454036),(1388,139102986403949),(1389,7748667831708851914846762539794462),(1390,11275083816),(1391,3023207),(1392,13208440776058102145091),(1393,13171484234767120597040),(1394,262470492037476332793191841836),(1395,103366442524819),(1396,896315842521899142),(1397,1153060607593291957),(1398,140754468700221),(1399,138553766912117),(1400,70125040170545079710187655),(1401,1153060608935755996),(1402,140754468380829),(1403,1139532215585505332),(1404,7121294490099581730973),(1405,3416373),(1406,120959433678995),(1407,7010591510958125162646),(1408,3137857),(1409,1724914395571945504),(1410,77078319244940828349309135),(1411,3449209),(1412,1148557009308385505),(1413,140754468479133),(1414,287228385649131817761157406740),(1415,3383655),(1416,2150158270771006118243477641109550),(1417,1720444883154198590),(1418,8302034753246746378385),(1419,828762940978290711),(1420,136905372737720),(1421,72846562326919316090921136),(1422,77380144857964063808397509),(1423,9445746390018014355616),(1424,77380144857964063808299177),(1425,314474553079777614144353992736),(1426,36572293687334791498874900),(1427,8892199939422498898056),(1428,14093884498193834369118),(1429,4612235510911798231069),(1430,38388007003782237251141692),(1431,11400650854583918886972),(1432,309521886338902304169849552916),(1433,14020097521897922011165),(1434,13758603412),(1435,77380144655275140729553056),(1436,3121463),(1437,37783433390982034291671069),(1438,9445881507353287975057),(1439,38385793119740276106379296),(1440,314474553190408538990710325280),(1441,257509664014224383754369138696),(1442,4686036011203080994878),(1443,89464348029142593159110694),(1444,76472859994753809337565343),(1445,15571132580),(1446,11474437830878757224508),(1447,13540387581146570522690),(1448,2271904730338006202848682145497134),(1449,77078356138407532808282274),(1450,10920940922624901677063),(1451,9298240004618901356740),(1452,1139514621721690274),(1453,10957874945921974403120),(1454,15385147574505182036028),(1455,76472859994754360032903313),(1456,11363716799950899028004),(1457,15385147574505182167100),(1458,63145550647122476797166260155119534116),(1459,11806488200064608370720),(1460,1396149973036736550),(1461,1035953269896061033),(1462,11437553318590417379366),(1463,14020097521899197399100),(1464,72846082535910472508784797),(1465,114362498031749),(1466,8855464076159572877366),(1467,940942028867007175288410374204),(1468,287221736446443471758726299680),(1469,287221736446443471758726266900),(1470,9445818464106941382829),(1471,633901471333153050184327495884),(1472,309521886338974364513270726688),(1473,37783433354935644281241632),(1474,262474118076930293647676858374),(1475,38388006967726499579748405),(1476,77378373727307818400473245),(1477,77378373754336014710857885),(1478,114852565098911131373248581),(1479,1441249191900200992),(1480,3547447),(1481,314470925970277392872976605222),(1482,287233222680611878381157646344),(1483,107598678099293235598630948),(1484,886458763938104537795170590758),(1485,63145550647122476797166260155119796292),(1486,869298644079460514),(1487,851279847053607069),(1488,68010121075103512023670824),(1489,101167217877140),(1490,11437445230550092947487),(1491,1720444882952634419),(1492,79170608898057),(1493,11806479192865823260701),(1494,1396151622304055327),(1495,1121498017812709430),(1496,100066162040855),(1497,14020088513050138124341),(1498,761877),(1499,127558718095493),(1500,314474552304843223513463832608),(1501,9150598493084864209016),(1502,62870636653085369849487502),(1503,14020088509750529458227),(1504,15790975927630359339028),(1505,933444573054567718107344601165),(1506,1121528813870391480),(1507,108313439436965),(1508,66499000599473590939918484),(1509,8191075032088595030158),(1510,14020088513050473963612),(1511,14020088513050473570349),(1512,11806208974137992675345),(1513,314474553079800153585719427120),(1514,314473646385435442613234032681),(1515,287228385538451353318900252692),(1516,19647332212727234408218646),(1517,127558718431396),(1518,14765162565),(1519,1144038015242321948),(1520,15369732117),(1521,1441220604597764125),(1522,1139534415548391581),(1523,7047444454062500708488),(1524,13208364209366676987945),(1525,633883637795502616463772221585),(1526,77380587629359778128920757),(1527,633902376256405123706014400657),(1528,72845455265533977341075592),(1529,14093884496544566927454),(1530,1013418780964036744),(1531,3166850113202627106908418604445470220431294481),(1532,314470926191642825358326612016),(1533,3137895),(1534,2535588436701712375976671587041316),(1535,13171538285660035973180),(1536,231455318769768),(1537,9298240004069145542852),(1538,1121523865665151160),(1539,314470321470415540720478142508),(1540,279807698323500495343442247728),(1541,279807698323500495343442067494),(1542,13208620918393929523298),(1543,38388006967746293204910118),(1544,14093884498192089145375),(1545,12617996332615759978518),(1546,21103725755664602793293956060455157782),(1547,287236245327382478658266857508),(1548,108203546882508916916019270),(1549,1153045214430601376),(1550,1153060607928934560),(1551,2535603289261842429467073706270749),(1552,14905541226988472623148),(1553,633898145016036472503902929055),(1554,9445818456959444705440),(1555,103366442377268),(1556,77378373745326614956466321),(1557,4686036011203080773682),(1558,140754468741308),(1559,139103321989308),(1560,107598678076772488547999780),(1561,1013430876330262687),(1562,846777897163235461),(1563,1153060609002873020),(1564,136905372475576),(1565,9445818464106740195504),(1566,1067447680156934276),(1567,2576175539736601708340870654853168),(1568,9445602261633180622909),(1569,77380144655275690485457056),(1570,14093884498192089202719),(1571,9372026932528314458153),(1572,103366958029716177836752903),(1573,614081130122138649675026276472),(1574,9298023808193663434908),(1575,1031425481885515909),(1576,38387453479834795660148768),(1577,13208364209916567396390),(1578,864791189852258327),(1579,1441187619047702557),(1580,828762946816958503),(1581,111225861386506744800010288),(1582,1116968032187777040),(1583,9150242661430939549736),(1584,9298239956233342033961),(1585,1085494518890414216),(1586,16980385940),(1587,1153045214429700129),(1588,1139516821281816738),(1589,1044948926359699592),(1590,1720444885033402430),(1591,1085494518889906311),(1592,14093884498192089227295),(1593,9297978754048064987190),(1594,9298194926832661831741),(1595,38388006850631808615448607),(1596,1080994217999245484),(1597,140754468438173),(1598,103366442524805),(1599,2150185509078721687470102641188901),(1600,1153061707440578720),(1601,126035128867289459990429732),(1602,77380587588826831726772405),(1603,1153045213557817503),(1604,206716307046501),(1605,869296994543485073),(1606,1787965339640979460),(1607,76471679394125893476884642),(1608,2576175539736601690325922993635408),(1609,111225344864159682825683021),(1610,13134545706772720951337),(1611,11806425149670160670752),(1612,1657386792460812336),(1613,1823994134915096582),(1614,38387674912839417496821815),(1615,1026918033095172228),(1616,1117018059497611305),(1617,828761848916754589),(1618,170428463505427),(1619,869298094457921700),(1620,1396161518378606614),(1621,10921215660898096906281),(1622,1153060609002873052),(1623,108202698242201285109932073),(1624,108202698242202934377373737),(1625,14093884489946423025695),(1626,886396201694690895436865437737),(1627,936862535100989575),(1628,14765432989),(1629,16980025501),(1630,2072781),(1631,11437553313092724973609),(1632,1076487869727113412),(1633,1153045214430232721),(1634,981897982156210240),(1635,1396183508611162150),(1636,1144034165945630846),(1637,7674638256169058181253),(1638,58337607596435821894566047),(1639,7637744768020833730696),(1640,6383334645262242160775),(1641,108203546837467972772839462),(1642,1396149973036711967),(1643,1441220604597878813),(1644,115758115495227372037423126),(1645,107599010140684363347304516),(1646,2576128490155799620174094440783916),(1647,1711506404651393084),(1648,14020097521898996146236),(1649,14020088509750529458235),(1650,14020088509750529450013),(1651,1720444885033402462),(1652,940872213290279993158461399100),(1653,1720444884831576111),(1654,250083535267882063511752540180),(1655,257522057164172478927826354196),(1656,762594036336287854582221275142),(1657,869298094457921684),(1658,108210298305266000844955695),(1659,77380144830940816776732848),(1660,13208337187768912715823),(1661,36574286174413574290292804),(1662,178126320082948),(1663,77380661380308928101482672),(1664,107598678076773038438522948),(1665,1139516820879220900),(1666,210015244607582),(1667,1720444882952659003),(1668,1026940575633997924),(1669,11806488233050628382752),(1670,13577312602188096593959),(1671,11806479192865621934111),(1672,2535581006341135292622127065735221),(1673,9445872508951267385529),(1674,126034501659974902867107860),(1675,10920940921525859852293),(1676,10367538570177045381128),(1677,107603142224867673034735684),(1678,1720444884026376251),(1679,1396146124410372127),(1680,11363739317949035880468),(1681,38385793119740276307787798),(1682,277332120402588641210264829996),(1683,119860593524822),(1684,1724914395572043808),(1685,1139511872942481555),(1686,15237582613718174720022),(1687,13245230645675735433224),(1688,11437553330685045162015),(1689,1139547059999326328),(1690,1860056473280430142),(1691,14093884491596093440062),(1692,13208332683068297371689),(1693,14094388902452215398462),(1694,1117025213370474616),(1695,314474553190408538990576066592),(1696,2941239),(1697,1616826354777866278),(1698,1860056473481756734),(1699,31133566412661804285370376),(1700,1932061833804546056),(1701,1400637077774827528),(1702,1085495066833854599),(1703,255035295425001063863829135382),(1704,8412544059460069523588),(1705,13154820243),(1706,13577600837514064396392),(1707,314470925933374879933646839830),(1708,7748766872050630666602952947974206),(1709,4868352777064012446959420474491016),(1710,140754468872397),(1711,72845455265533977341075596),(1712,123709689569415),(1713,2941249),(1714,16710811702),(1715,9187235223271327522856),(1716,14130714927699797540944),(1717,314473646385435442613838397520),(1718,1876188),(1719,13208422760010325221414),(1720,1035925232349929606),(1721,569509848836932696514374058118),(1722,9445818463007429894320),(1723,1616862093402554430),(1724,1121528813467713696),(1725,1802373),(1726,4612194980714980483113),(1727,76473745582590033768210484),(1728,9335174030110768922792),(1729,1441187618913443871),(1730,7261830578286269596025549368918022),(1731,262474421489161483201370275844),(1732,14765236357),(1733,140754199961769),(1734,1139543211977195740),(1735,1013431976714305681),(1736,1013431976714281105),(1737,15369732244),(1738,11363739317949035880477),(1739,9445881516150522241214),(1740,1396180210076278806),(1741,1143976435209003075),(1742,1876116),(1743,228706539700328),(1744,1720444884026613847),(1745,196270946680936),(1746,1400689311288639550),(1747,1153060608667033757),(1748,1396185707164639263),(1749,8302025739450421870751),(1750,991299),(1751,38387859407305049750503455),(1752,68010268423848631332905102),(1753,2576128491667288936085707345477676),(1754,129757943210148),(1755,16980385925),(1756,1139534415548391605),(1757,11806488200064943972400),(1758,15385107008019447037972),(1759,72846082535909922618753184),(1760,2924853),(1761,1121502422705283220),(1762,1396149973036736543),(1763,6789194545579406041221),(1764,945894393560867997995703713830),(1765,8560050433308336906277),(1766,19647332235249081641074710),(1767,11806208975237504303121),(1768,1153045214564450461),(1769,14093884498192558989367),(1770,62871780364728738858016904),(1771,16710942774),(1772,10957861432924002074662),(1773,11474424316780132057138),(1774,13208337187768711503919),(1775,127558718234757),(1776,101167217844357),(1777,13221265494),(1778,309521584107501446457467330589),(1779,11437553318590417354774),(1780,11437553318590417379350),(1781,11437553330685716389941),(1782,136899667083292),(1783,1026913079789002789),(1784,8892402627796626940069),(1785,38387564200851427920691238),(1786,1085495066699636872),(1787,262460819745340580137078677510),(1788,14093884489945752133694),(1789,16711139430),(1790,1008926177124515936),(1791,2150128559605231266784510059003908),(1792,13208364209916566986790),(1793,1022632168259496368033604354070),(1794,1072180899670766655730818007062),(1795,4686022490505305563183),(1796,262472305979671133941301526556),(1797,111225344864161882050388047),(1798,113945944521174806136946767),(1799,864795044384989340),(1800,520012275326686678888104799910442517905468),(1801,11474167580812160262173),(1802,19647258425752038611853334),(1803,120960239321221),(1804,8782570580117619737042018246213673),(1805,1396163717401862197),(1806,250083535267882063511752671273),(1807,1153045214430224529),(1808,38387195256937462955900969),(1809,114852565098911131977130029),(1810,1139540461318799509),(1811,11474343214599618478088),(1812,11437445230550093045801),(1813,14093884498193834369086),(1814,262460819671553603842240454660),(1815,10920940892388331913233),(1816,519972560685230346670207241320874834755615),(1817,1153058409979617464),(1818,89464347894028006462652423),(1819,756683909819277361),(1820,14020088509751603200059),(1821,309519165997544756919495245870),(1822,140754200338616),(1823,89464680084053315413131272),(1824,89464348038150891925479432),(1825,342311508388257798),(1826,93091014645392451370721300),(1827,11363649248705133256724),(1828,1085494518890414276),(1829,1139543212245655728),(1830,14020088509751603241019),(1831,4706083596713820645676997105918097),(1832,11363487112520941248532),(1833,14093884491595489198127),(1834,2576153250165031459983562205552660),(1835,1720444882952626235),(1836,71635976111166526131118240),(1837,77380144848956864553672903),(1838,981897982156111924),(1839,7010591510957521100935),(1840,111225344855152482161532969),(1841,14905446628856175190060),(1842,981897982156128310),(1843,1135026966690889852),(1844,1135030815786934396),(1845,1144038015041675390),(1846,1035947774888738918),(1847,9408708777335999340706),(1848,9445818464106471358633),(1849,981897982156013608),(1850,633883637721715633571864240285),(1851,14020088505352482988085),(1852,11363748355934951743524),(1853,62870046294216368882516103),(1854,6198808639032118452264),(1855,702640711069343772),(1856,107598678058758090038738980),(1857,9445818463006959730857),(1858,72844643581776435227148424),(1859,1013398437381013534),(1860,633898146381262180341043962025),(1861,68010268698575905854128144),(1862,860288145685758111),(1863,11363649248705133297709),(1864,11806425149670295044143),(1865,7010591510957722427527),(1866,14093884496544566591535),(1867,6789226074075533926550),(1868,103366442524829),(1869,1121502422502916148),(1870,115464222261428487545389103),(1871,111225861386506744799698991),(1872,4706083587042524787242653369860265),(1873,9150409306713055330424),(1874,9150598490336890331256),(1875,9445818456959310102673),(1876,9150598493085333971064),(1877,77380144848943670346776751),(1878,1139543212245655772),(1879,8458527442281703817503829112725540),(1880,1121528813467402409),(1881,1035937327917416615),(1882,3023169),(1883,945897415875457571913424764975),(1884,1873531533537984534),(1885,1139547611097137321),(1886,1720444884026376243),(1887,1121522216397611177),(1888,108203030288100962167349295),(1889,107601666449312979251273769),(1890,172884213794315999365151217887529065201710),(1891,14093884496541143916583),(1892,13577312604388730724400),(1893,9408956494009484279928),(1894,9187307310002356355124),(1895,21103644529454774388236772759101038598),(1896,314473646274736963223181312038),(1897,126036604642849102045700197),(1898,1035927981732978822),(1899,115457101755155197461012511),(1900,136351723798648),(1901,21103786607833687818708173732050165766),(1902,139100570427549),(1903,633901773527709959895349821600),(1904,633893310308972276956525748278),(1905,1153054011261837488),(1906,77378373754336014710988969),(1907,1022576860013929463193736241193),(1908,1071984270166843558),(1909,93393799696300595745202212),(1910,2576153250165031468994611160285204),(1911,38386863053417298511839264),(1912,15237582629113283747895),(1913,9445818456959310487711),(1914,1153045214430617759),(1915,2150098845719558045365482201071620),(1916,11474446833129337110590),(1917,314470925933343354736255344681),(1918,68009751991577410062631048),(1919,93091568025196665124528169),(1920,314471831225602389870454898708),(1921,1693422187489140777),(1922,111225861422538290866479152),(1923,89464975227449398050234376),(1924,9445872500154771832991),(1925,1144051210187161700),(1926,115457101755155196991250463),(1927,8621046651157975999391358970568708),(1928,1029997548557217048855180664870),(1929,9445872497403442348194),(1930,71632655296339765260263428),(1931,1116971880478482441),(1932,51177428023221085793878941840464576518),(1933,549917408791691628220373091261464644419604),(1934,136354944974902),(1935,16980336836),(1936,8560118009301034123409),(1937,16979828883),(1938,136901277696052),(1939,120959433744517),(1940,5699991000398908630277543606689812),(1941,46528111916170818221873907627261689876),(1942,77380144655278989490167977),(1943,8117414157133615865989),(1944,68009715161141307633746065),(1945,123157584216160),(1946,136354475212887),(1947,11363716799951167463444),(1948,1044958821762605192),(1949,1044961022732017800),(1950,1144019320927789214),(1951,7084369465202650300469),(1952,139103321989301),(1953,1607818055877165076),(1954,8892267488467496304775),(1955,9445872497404247654562),(1956,72846193216374364809060521),(1957,990880988262350980),(1958,5192925800084979504324550166323361),(1959,1153045214564942031),(1960,1153045214564942029),(1961,140754200043689),(1962,1139536614907396302),(1963,314470925933374876084416536598),(1964,107603142224867123278454820),(1965,547232369144430752099806093448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743082,get4 s2743082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15227aec1a71215 0x33c444f45498f9a 0xf5244fc1e10292 0x19ea678c66f087e) (w 0x1b2453487290532 0x29a63368da08cf7 0x3752483c4e1120d 0xc145cb4dd589c2)) (q (w 0x1b3428d85e69ebf 0x1b3615b8df68a37 0xe3c64787511e59 0x3d863138b4a9e5b) (w 0xd7a449c89312f5 0x1b3c6ee435f9936 0x118402884589ec7 0x25ac28a8d369ecb))) (q (q (w 0x3da65878a831ecf 0x3dae26f84eb001d 0x1a9a7b6cae113e9 0xb1c7174f6f857e) (w 0x307660e89509c5f 0x3dc6131825f1e25 0x3dce16687790fb1 0x3dd64c983af12f1)) (q (w 0x313a7bbc36d1701 0x22a43774f7981e2 0x26945d989d69153 0x1e862ff87a09ef7) (w 0x3dde0cf83b51eed 0x302616285fd1811 0x2eca515c2091455 0x1d545284f7d8c82)))) (q (q (q (w 0x1a845d94f7f9446 0x1fa454188c30e56 0xbdc1858f010fbe 0x16d27c0c6f90dba) (w 0x2c527c1c58d0a9a 0x7642ed4b158b22 0x28c27c2c7c1046a 0x1a9a7c3ca231176)) (q (w 0x3b427c4c6430c06 0xaa2768c3bf0426 0x310c611811906fe 0x13cc6b684928233) (w 0x153c2d982a98a9e 0x1aa675a86a88927 0x273a611c36b1399 0x296c4e44eb58a42))) (q (q (w 0x235252dc9e11276 0x237a7c5c1af033e 0x3e2e7c58925033a 0x93c12385d50409) (w 0x1a547568f488bab 0x175403880ab055a 0x31a410e8aff022a 0x1c6c1c983f5080a)) (q (w 0x11d437486eb0e3e 0x7043a9854f15d6 0xe0c4a840ab838e 0x166c29089ab1ada) (w 0x34021c1c75315d6 0x109c5038def1e86 0x37c2ff8ad11ada 0x28444c08a090db2))))) (q (q (q (q (w 0x19041c1899d1212 0x2ac38f871b06b6 0x2bac23786e50dd6 0x2552055c7530a9e) (w 0x2ac4b683838a42 0x100438f40ab8dca 0x2ae3a9854f0156 0x1d4c2a782a90b79)) (q (w 0x2ae3a98b0b0156 0xaa679285211355 0x1c6c56a83931dbd 0x17563a9855b0e3e) (w 0xe3c0fd83c90821 0x143234acd030666 0x156c585871b039a 0x1d4c05585d50d2a))) (q (q (w 0x1484372896c8a1b 0x3cb47a48f468bab 0x1d4c579855b0ea6 0x17e479446958ab6) (w 0x37c34a898f1e56 0x1d4c33082a91472 0x71448b855b0642 0x166c1f2876f145e)) (q (w 0x14842ea850d032a 0xaa62ad8db90dca 0x3d410388f91e8d 0x1e443de812b046e) (w 0x181406f81a502d6 0x1a45f28a111212 0x281c6f7855b0dca 0x1d4c4ce898111ca)))) (q (q (q (w 0x14365af8f410552 0x1a566db80f318c9 0x71424b81cd08f9 0x2b4434a855b072a) (w 0x242223ec753002e 0x367a24bc0df0ac2 0x1b7c302849702d6 0x26744c08a071422)) (q (w 0x143419d87530ab6 0x2ac1548f4108fa 0x115c28340ab8ede 0x3a8408a8205048e) (w 0x1014634821d15fe 0xce4617839307ea 0x1d4c5678b490ab6 0x1dbc15480ab12aa))) (q (q (w 0x323c7728f12848f 0x1d4c4aa8247071e 0x156c05583390552 0x91e4338d008157) (w 0x3a52154cd6f0e55 0x181450343938786 0x2ac222bc9811422 0x11f64bc89c5068a)) (q (w 0x1c4a24bc6c50e11 0x1cba286c70f0d7e 0x16522b0c5750ce6 0xde46ca45758aaa) (w 0xfb45658d988b2b 0x36ca34ac3af1682 0x1fda384c37106c2 0x326451f470f9cc6)))))) (q (q (q (q (q (w 0x1fde0e380c28e27 0x219c439822f0b99 0x19b45e988c91196 0x190c36d85bf1652) (w 0x23e61bb8efe845f 0xe820a0c1410741 0xf9a0b1c16306ae 0x30021abc3af0df2)) (q (w 0x368c5bb43e78dae 0xf9e1f388bd0dae 0x1952558c58d0925 0x324a32ac7d11106) (w 0x34d43ff488389a2 0x2bfe1f686bf159f 0x1bf637e86fb1c75 0x1da25a4c2610d49))) (q (q (w 0xe042084769858a 0x6bc5e84381838a 0x1b2c7be85e096bf 0xdb4183830b03b2) (w 0x2f4e17b8bd697a3 0x2f5e19f8b9d0631 0x25825f2c1611301 0x1cf456649618c3a)) (q (w 0x30061b683ea8e7b 0x1b5437c8a970e55 0x30be5018b6e952f 0x1612647c48d1c11) (w 0x14dc2864aa39546 0x324e21385c90a1e 0x2a8a329c2c50ca5 0x12b45724c998cee)))) (q (q (q (w 0x75430f8b4a9a07 0x306e2ac8c1a9a6b 0x36562ac875b15a9 0x2d2a6d1c3c11c55) (w 0x36e64ae8db78c46 0x309a750c5f9045d 0x2f6a76fc943071e 0x2f6e2ed866703aa)) (q (w 0x309c18d80ef0741 0x75412c8bda8743 0x309e1bc88e297b7 0x215a772c3b91a39) (w 0x3400b8eff8a3e 0x148c4fd4f298026 0x17a42cb85e69e57 0x3cb6409842a8b2f))) (q (q (w 0x36e25edc62317b5 0x7546db4db983aa 0xc0c1a08ede9b6f 0x3d063a68f529dbf) (w 0xbdc3ef8f0f0fc9 0x37c6d388fa9e1f 0x25526d3c2f7061a 0x3c3c6d34f478cc2)) (q (w 0x36e478a86df03c2 0x3d1c4308f41106a 0x5c76f874d10fe 0x24fa6d3c013001a) (w 0x17cc30186f7068a 0x36e679489590eb2 0x8da76fc7591ea5 0x1b84033897507fe))))) (q (q (q (q (w 0x21bc10789711b4e 0x217c6dc86e310c2 0xd0443f81e10676 0x3ca44ac8edf106a) (w 0x369e00b8013001a 0x197c6dcc6e510bd 0x25c43218edf106a 0x1bdc30b88610ba6)) (q (w 0x3ca44ac87591b4e 0x3c56009800d002e 0xd6c4ba820f1591 0x1b9418b86e110be) (w 0x185c4308f151286 0x369c2e986f712e2 0x3400b8edf106a 0x25643ac81d50026))) (q (q (w 0x15740794da79e52 0x5c6d388429e2b 0x369e6db8013001a 0xdcc48e81bb11f5) (w 0x6541f883f3075a 0x75412c83a091f7 0x25d20eac94304c6 0x83c60783a18dc2)) (q (w 0xcdc41a885f058a 0x1b8c43081d50686 0x3400b8da7108a 0x75618189710026) (w 0x19b437c8a8b0d4d 0x36e248ec6430bea 0x1b8c430894f0192 0x3400b8da7108a)))) (q (q (q (w 0x75443f83a10026 0x4c006801712e2 0x7545ed895c83ab 0x59460e41d58d3a) (w 0x31946168311073e 0x96434e855b1b6e 0x1d2c2e98da704c6 0x756794895903aa)) (q (w 0x16da131c35b1859 0x14844fd439f8a9a 0x5c00681d50743 0x190c1f341d58026) (w 0x75442b4845884e 0x75600680170026 0x250e16481af07e5 0x2a5a4a7c54d1ad9))) (q (q (w 0x37324aec5fb0cda 0x2d5a545c2f706da 0x205c2cb4bdb8c46 0x369e29b8506983b) (w 0x39e26dbc55d0a0d 0x1b7c5e7837703ca 0x3ca60ea8f4a9cf3 0x223a7a0c51f1bf9)) (q (w 0x75423c846d08e6 0x117403c84fa911f 0x3c5444744fb88b2 0x3ca418184230a16) (w 0x16ac283488f83aa 0x1a7455f845909f6 0x11cc31784250846 0x223c43f81d508da))))))) (q (q (q (q (q (q (w 0x11cc23c8d270742 0x349a27dc1d508da 0x11e4239846d0a42 0x1b8446b488f83aa) (w 0x11e42368473111e 0x1b8c4304f1583aa 0x2f3445b8b0f12ce 0x20d478a884b0df2)) (q (w 0x235c5ed884309f6 0x11cc23c8705111e 0x1a740ea842308da 0x11e444788d71b72) (w 0x369c0ea846d08e6 0x3d0227dc1d50846 0x108c27d884715a2 0x11b423984791a4e))) (q (q (w 0x3adc57244fb83aa 0x150429d836706f6 0x210e0d18c76906b 0x124a447c19f18ed) (w 0x74c5ab4db98e72 0x3ade3398ce683a7 0x394c3e74f15894e 0xdec3854f299842)) (q (w 0x11c27a0c7d11c76 0x1c2a238c75b09f2 0x4261bd82bb0212 0x11ec7068835012d) (w 0x229c53a86430df2 0x22b444888a51506 0x377467c83e8906b 0x2c3c45888090b7e)))) (q (q (q (w 0x37741194cf9914a 0x1cfc34b42338b7e 0x136c00784fa8d2f 0x13a46b080191e8f) (w 0x7342de858b1e93 0x39ea7a5c73f0b6e 0x185c0b34f7d80de 0x294a218c43110ba)) (q (w 0x185e3148f0b1afa 0x10cc2308cab0bc1 0x143432086431466 0x20044018a750f7e) (w 0x294c16285fd192e 0x325a42ec9930eaa 0x17e452985eb1ac6 0x36745198b7f0b7e))) (q (q (w 0x27241a3820f15d2 0x25d442e86f70dca 0x10f4382899307ca 0x200453a850c90bb) (w 0x294c64b864312eb 0x28f442e86291e16 0x69c224844b097e 0x246c7358cc906e6)) (q (w 0x14dc2ae854d0ab2 0x2a7464b485d9326 0xdcc0d38cab8a1a 0x29d45df81489ac7) (w 0x13c46644bbf95f6 0x147c5124f8d89ca 0x294c7c8ceb11f1f 0x22fc28686431f27))))) (q (q (q (q (w 0x1b6c2df85cf10d6 0x3e542fa8f929f2b 0x14dc38b842714b2 0xc64284850b06b6) (w 0x28f431786f7061e 0x3e4e51983430dc6 0x17d45298f91061d 0x2b927c8c6e3147a)) (q (w 0x3e5e29d8f958a82 0x33c42868e39057e 0x2c3c45f823307e6 0x21b4432886b1012) (w 0x190c0d383730b9a 0x1d543ac8a5313c2 0x292c36d851f144a 0x3e6618785bf1402))) (q (q (w 0x3e6452c85d31f1d 0xdec7cb4f99861e 0x7647cc4f9786ce 0x2abc7c886e3147a) (w 0x7647c980ef1236 0x26bc0fa8a330686 0x2f1c2854f9194ae 0x117a5e3c27f062a)) (q (w 0xa0c49e4f9380be 0x3c2a49ec25704ee 0x147c50a4f998b86 0x9dc7cc82009f37) (w 0xd043ac841718fa 0x5cc2eb80349f33 0x246c2ae80ef0a1e 0x6547cc89e1034e)))) (q (q (q (w 0x10ec7c68daa8baf 0x5cc0b78035027e 0x23d42ae80ef0a1e 0x67c0d7891b1276) (w 0x301201ac195034e 0x175c01a89e10682 0x16fc1638632806b 0x3c2c47a86db0c86)) (q (w 0x3e6410781c7153e 0x272452c8dfb0be6 0x1d6437285d30dee 0x175e4c981d90682) (w 0x190c319c5bf0c65 0x2a7c78582c50db6 0x1b946fd89c9041e 0x30162e98a590be6))) (q (q (w 0x325a319c20f0c65 0x246c3e08373100a 0x264c3788c049b57 0x190c31946f193c2) (w 0x31941628a590db6 0x1b8c3148a3d14a6 0xcdc18989c91e16 0x264c0ec85f30de2)) (q (w 0x3e4a319c5d713c2 0x28cc36d8b951cd6 0x2964213854d10ba 0x319428585091b3a) (w 0xc4c4e489931bf6 0x8d2378c1d9066e 0x17f407782c51b56 0xc6452989c9041e)))))) (q (q (q (q (q (w 0x2c6452c86e51bf6 0x264c0ec86f10ba6 0x18cc2eb89e1006a 0x3e445e38f9b144a) (w 0x80a01aca57135e 0x175e2878d930072 0x175c01b8d6d0405 0xc421982028baf)) (q (w 0x264c30b885d08b2 0x156c52c854d1cd6 0x321a101c3030bae 0x83c68f893b0382) (w 0x29bc4e48a3d05ee 0x1d643ef86e50dc6 0x80c1bc89e1060e 0x332448d8a5901be))) (q (q (w 0x15642a6855d0ab6 0x264c18181d90bae 0x175e2198b568407 0x289230bc51f061d) (w 0x80e10186339f36 0x1bc6083820f1585 0x3c9a101c20314ad 0x19642ec485d8072)) (q (w 0xdb45bc461d8c3a 0x27244f682f70dba 0x14242ae8f8e8cb3 0x24f42fa8a5296f3) (w 0x28cc10285bf19de 0x246c06f8d9d127b 0x142c213803916f2 0xe617b830303b2)))) (q (q (q (w 0x76421384331279 0x1554664493d8606 0x44225849101e6 0x141c25b845d08c2) (w 0xe406b8037127a 0xbdc55782430482 0x1b941878dfb1392 0x39d201cc3030dc6)) (q (w 0x18ca49ecb8915f2 0xe44f08af98eb2 0x212c073813a96f3 0x2de4101413b99a2) (w 0x35b41024b7994ae 0x23d42ae885d0276 0x69c0d78a251236 0x4ee18181950366))) (q (q (w 0x2e265128f3b0409 0x3e3442581430a69 0x31404d85ab0b4e 0x6fc5c482810176) (w 0x2bec400894311ea 0x90411e89c916c2 0xc0c0ec8243067a 0xdb436e875514a6)) (q (w 0xe4512874b14b2 0xc2436580968177 0x21b443587e9117e 0x50e36e8643172e) (w 0x81c1578f2111e9 0x200419483f31286 0x41c3ef8afb14de 0x272450a82f716c2))))) (q (q (q (q (w 0x50c51986250dca 0xdb436e86e3147a 0x190c4618e76847b 0x2d8451985370fd2) (w 0x2ec4e481f710ba 0x1b741b6823d067a 0x1d543a58a5314b2 0xe409d81d9144a)) (q (w 0xd41018b791f36 0x1d2c7c7403994ae 0x2bb452240bb861e 0x285437289c913da) (w 0x2ee2b4819f0176 0x2ec4f087351615 0x2ee49d8a570e0a 0x196209dcaf91ea5))) (q (q (w 0x278411ec19f0dca 0x76405d8a590276 0x2ee49d820314ae 0x1d2c4008d8b14b5) (w 0x8f41838a5915f6 0x289476f89e106d6 0x24ec0cb80df03b2 0xe405d891b0c2e)) (q (w 0xd652b80350406 0x33ba01cc54d0a11 0x156427740bb8b7e 0x37c1bc83068277) (w 0xdec325850c8407 0x90e2ae8d92847b 0xd601a85211429 0x13be1b981ab07e5)))) (q (q (q (w 0x2ea30bc7551c65 0x29d45e840bb83c2 0x196645888a70fd2 0x1cd619f82eb0491) (w 0x142242ec05b08bd 0x15742da49ed8aaa 0x2be6074850894b7 0x2de61358269060d)) (q (w 0xbdc0d380df16f5 0xdcc36e83af1713 0x2f1e3a18cfe972b 0x2f4623584750ad9) (w 0x2672602c6231209 0x310424e4cff8a3e 0x2a147154c41923a 0x10541ad83a30e16))) (q (q (w 0x190c62082af082e 0x34c2620c6f90db6 0x10cc5ed4dab8fde 0x2ba785cab91ceb) (w 0x35dc5f440af8556 0x3c9e0ec8c169aef 0x2d024bac97509dd 0x2a145e64f8d876a)) (q (w 0x3e327c7c6f914ce 0xb0c4214f8d86e6 0x3e46132896a9087 0x376a7c9c3af1be5) (w 0x376e17f885309fe 0x1f242b886ff17e5 0x1f2a7ccc815102e 0x331c6bb4c1d983a)))))))) (q (q (q (q (q (q (q (w 0x2fa443c8b91041e 0x3e760ee8638998f 0x3474353820b0d69 0x2c3c541889118a6) (w 0x1ffc402857d0b06 0x67c1da83f118a2 0x1b941a34f9f858a 0x26b46bf82de9f43)) (q (w 0x26a26bfcfa1133a 0x147c69b899f1a26 0x1d8c2c08b9111a2 0x26746bf89210782) (w 0x3a6c37189a3041e 0x26bc4d68fa10e9a 0x3372689c9770dc2 0x2fcc6d086bf1f3a))) (q (q (w 0xee42518883119a 0x21944458875077e 0x16fc4b38df315ee 0x15cc4d089511dce) (w 0x26a44f48cbd041e 0x26544ce85f30c46 0x1d3437286f7159a 0x1b844d789a51332)) (q (w 0x26b42e9899f12ee 0x2bde68986e31346 0x17f41d7820f1725 0x268c4bb8f251727) (w 0x15cc57b89970dc6 0x174c4cf86e1135e 0x2b3257bc9ad1a26 0x2bdc4ce4d7f8e92)))) (q (q (q (w 0x26b46898d7f1352 0x30b63a58c2c95ef 0x147c455899f06b6 0x26b457b8345132e) (w 0x344e37089af133a 0x202468985d305bd 0x19844d18d3711a2 0x1b944ca83c1135a)) (q (w 0x26bc4ce89210b02 0x34b43ff42df8dc2 0x3aec1a28d13132e 0x4342c082df1352) (w 0x265437089af1242 0x26b44ce8af70dca 0x29f4552895085bf 0x1d2c2ad8cbd1ada))) (q (q (w 0xb7e16f8175135a 0xb7c330ccff133d 0x2bde00480f285bf 0x2e62689c3af1329) (w 0x24825cccb9110e6 0x16045e685370a62 0x190c117863f0ade 0x1be43ac89a10db6)) (q (w 0x18a44d489e90be6 0x25dc16f89a3133a 0x2a82117cedf0c46 0x24ca298c22f0eb2) (w 0x19ac5a58d9d16fa 0x1d8c5c888d10e62 0x1872499c3c10b02 0x7046bc8a7d085e))))) (q (q (q (q (w 0x1be427989331242 0x3c2c3ac8f2505be 0x3c9410782df0e0a 0x26744d18977045e) (w 0xabc526461d8a62 0x303c49083a306b6 0x83c3fa8d571592 0x7046bc49338bf2)) (q (w 0x2e44698892114fa 0x2dfc3358be910f2 0x24cc4d484f31572 0x41c107861d1342) (w 0x8bc29889771e4a 0xb7c3ac8705133a 0x9a45cb422f9346 0x14c636b86471e0a))) (q (q (w 0x22da30ec5f51a01 0x28aa499c8c31c0a 0x1b844d54a4d85fa 0x2df606b812a9543) (w 0xdf223bc2c708ed 0x232a1bec3b9077e 0x2e6639588d11732 0x2a0c702cf990b2d)) (q (w 0x4fc0c74e9b961e 0x267c371822e9dcf 0x2a844d789ab19fe 0x33de2758cf6845f) (w 0x3c1616c8c69186d 0x2ba792c8a908f5 0x137472e40af898e 0x12464cf84910a9a)))) (q (q (q (w 0x1caa1bec3af06f9 0x33fc24844c7875e 0x2c3c5418d588923 0x1b545964cff8cda) (w 0x171e02385c69ab3 0x131a72ec7511e09 0x13d459e4a7b94f6 0x1cde39b8d5c9e0b)) (q (w 0x16da6aec5811f1d 0x2bf2248c5bb0922 0xf045a24afd8866 0x91e123888c9f1f) (w 0xf1256fcadf0d49 0xa6472b8ae506e2 0x1ff437c872d19ce 0x4457b47fd8fa6))) (q (q (w 0x5b62aa816c95ef 0x316669b8c591b91 0x302a31ec6d50c79 0xebc3368b990d8e) (w 0x219c53a8b769b93 0x17d412386a696ef 0x2fec4b542478cda 0x12343e94bfb9dae)) (q (w 0x1c2c386857f1842 0x230c6d08ce70e56 0x1be43ef87e91506 0xd5413c829e9b43) (w 0xd562768f7c853f 0x10aa72bc0df1211 0x3e1c5284ed7803e 0x3dc07e83b09efb)))))) (q (q (q (q (q (w 0x70c2ae8cc281ef 0x112c5748d9c81fb 0x4b406a43b1980a 0x24c04f8179108e) (w 0x10f45b984c9022e 0x1eac5f485eb0cd6 0x3fc3f887f310ea 0x24e44ef83ad175a)) (q (w 0x16940ca81bf038e 0x15642a68e670b5a 0x1b944e3820f0b7e 0x1b8c51d89910bf2) (w 0x29620bcc5af157e 0xcac0c383af0e66 0x284c33581070992 0x10f45378b0f17d2))) (q (q (w 0x72411c8d470f76 0x17e410783e50586 0x2942661c8f300d2 0x1b8461c8a591eae) (w 0x277c54a834101fe 0x271c4c881791986 0x15742cd86e5157e 0x153473385ad0b4a)) (q (w 0x16bc3718a3b0ab2 0x38c17b8d1e82f3 0x1b944c889c7041e 0x166c4ef8a951dbe) (w 0x1a41748e4481c7 0x17e416181e101be 0x2f4a174c6e31476 0x296450980df075e)))) (q (q (q (w 0x26446c589c70dc2 0x122c6ff45a586d6 0x32540ac81570042 0x1f04435877716aa) (w 0x37c72287e50fce 0xba447981bf1272 0xdac2d285f903c2 0x28ec4d686df01c6)) (q (w 0x27f452386e302f2 0x24642d78537032a 0x153473384a30aba 0x11942a340218ab2) (w 0x34d44b440e38a96 0x2edc211415783aa 0x13ec42741798bba 0x5e60bc81fd05d3))) (q (q (w 0x36c20eac1d512d1 0x284a0fec13f0b1a 0x147c4e8448b8a42 0x260471f8a0e8a8f) (w 0x2e740fd8ca68a97 0x160462841fb8792 0x39407582e88793 0x10ee21d85d881cb)) (q (w 0x142c283855515ed 0x15342ac8e728b4b 0x25a616184ee909f 0x330e21684eb08c1) (w 0x2d3a69ac4331565 0x35643858e11091a 0x1c3429386f90daa 0x29d445888090df2))))) (q (q (q (q (w 0x1bbc4528a83114e 0x2a5c5a284b30daa 0xe0e1c183cc969f 0x86619382190651) (w 0x351e532829919cd 0x36c62a6855911ad 0xf5a09ec13d031d 0x162c6dc43d78e8e)) (q (w 0x37fe0df8f309b73 0x2922708c5591ea1 0x187c67b4a498dba 0x7ee1e781fa99ef) (w 0x30da064cb870191 0x18d432a43cf8ea2 0x23e636e88f88cab 0x14025c3c6371a49))) (q (q (w 0x6dc3be450185ee 0x4663ad81188efb 0x73a05dc5f90175 0x1b6c5df41cf8906) (w 0x25d61b98974977f 0x20d2692c6dd1eed 0x6645fb48358c02 0x227e57d889e8333)) (q (w 0x2f1a3fecd050ff9 0xce41244bc789e6 0x18d47bd4bf785d6 0x2c7658e8b7e9c7f) (w 0x2d82798c4e30991 0x1b541bb863d04e2 0x229c53a88b10fd2 0x3d042a2847a9ea3)))) (q (q (q (w 0x11a437c86d51c76 0x313223dc7c71092 0x2c0445547c784ae 0x3a9a626cc711093) (w 0x1b944dd4ea78eaa 0x17327abc1071e83 0x11542de4f7784d2 0x7142ae8db708ab)) (q (w 0x11542834f7b8eb2 0x3e1e37c8bcc88ab 0x2a3e36e8379151d 0xd461a8834f064d) (w 0xd527ccc3af1aad 0x157434b43558116 0x7c00e8cee8d2f 0xffc5b082371e1e))) (q (q (w 0x7842df82f7041e 0xebc69484c6803b 0x39c2844cef834e 0x6ae0d58dce9e1f) (w 0xd041c687590821 0x26c47c889ba8823 0x339a6e7c9c71392 0xf22257c4ad095e)) (q (w 0x153473343c9876a 0xe7e2c6839e9ccf 0x185c51d8b9314a1 0x37ac5094b938dc6) (w 0x2be403884fa9f3b 0x18bc2d385a308be 0x378428e843d155e 0x284c08383270da2))))))) (q (q (q (q (q (q (w 0x2e4441d8f9d05be 0x28ec69b88d11196 0xebc75886e314a2 0x1b8c51d4fa18ade) (w 0x2e444688d371f47 0x95c34d4fa58ade 0x2dfc74184c30cd2 0x1b8c4f28c05048a)) (q (w 0x3e9e3158ab909e6 0x22ec3648d3b1639 0x59c028851d1366 0x1c942798fa7087a) (w 0x23443f987710ade 0x3ea631586e31722 0x3e847d28a511efe 0x3e86083859b075e))) (q (q (w 0x83451d8bc514a1 0xd7406d80e1196a 0x28c474781490692 0x3e844c883471726) (w 0x27f4523852114aa 0xbdc2b7832107ca 0x21d43e087ed15f6 0x8364d68f9d0fe2)) (q (w 0x2aba523cd490fcd 0x2e4e2cd85f51efe 0x41c5e2c6e5138d 0x233453d4cb59426) (w 0xebc43c88751722 0x764157824894f7 0x352635a86390d4e 0x7647cec0e90635)))) (q (q (q (w 0x109c03885cf09f6 0x1494734845908be 0x2e446cc8c9d1a92 0x10f4289820711a2) (w 0x33c47608f671bc2 0x2194445896b0bd2 0x2e4c7b48a7b05be 0x28c41d785190b7e)) (q (w 0x18bc3728f0b138e 0x1b8452c866d13fa 0x3ac452886e31476 0x32d42cd8a931322) (w 0x27f64c88aaf1426 0x2d9a5c9c2f716f5 0x364265ac1af0592 0x37344518e698aba))) (q (q (w 0x26b417b834513be 0x271c50981070686 0x228e4c889fd067a 0x654758c55d1b1d) (w 0x23cc45181a71232 0x37ac53787ff196a 0x284c1a1820d135a 0x277c19e89c7075e)) (q (w 0x228e4c889fd068a 0x228c7b3c6e114b1 0x3df41208f609147 0x35e455280211462) (w 0x277c3708a59041a 0x271c5098343068a 0x166c7bf89fd067a 0x864c888a314a2))))) (q (q (q (q (w 0xb146e486411f09 0x188c106c5fd041e 0x3e641958a310fe2 0x41c3718a3b041e) (w 0x228e50983af0042 0x19b46638f0b1461 0x2c643718a511476 0x1b8452c83af0042)) (q (w 0x228e4518f6693fb 0x170c5f4866b16fd 0xec47338d6c9b93 0x1fc443a8dc91462) (w 0xebc1078ab90656 0x18a42798a591476 0x29447bf86e10dc6 0x166c4b881071146))) (q (q (w 0xc841f289fd068e 0xec65098021045a 0x63a451c66d198d 0x19b45cc40d381a6) (w 0x384280418f841e 0x1f043f68afb0692 0xca4280c7f110ea 0x1a4697896693fb)) (q (w 0x29446308a310be6 0x46471e86f711e6 0xbdc16f834117d6 0xca41d18939152a) (w 0x277c4b8832b1a62 0x83c2cd83b11526 0x1b8452c8a130042 0x29444b38a3091e7)))) (q (q (q (w 0x2a4c0108b191c7a 0x1b8452c859b0762 0x2a5647987f110ea 0x1404518869d1e15) (w 0xd044d688f305ee 0x841d889df152a 0x10cc016896098c3 0x29445188f7d1b3a)) (q (w 0x26b417b850118c2 0x166c4798a950682 0xec44ef8021045a 0x840838a128043) (w 0x2c7c4d940219f46 0x23ce39f8f048763 0x36224d6c5fd18b5 0x845e24a518aba))) (q (q (w 0x27fe19a89fe8043 0x32c65283531049 0x1ebc3bc876105fa 0x340401182711316) (w 0x8e43385bf1d02 0x32e09f85510a69 0x9420f8c07703e1 0xaac05f435383ee)) (q (w 0x14d6225845e8557 0x33ea2a8c2270559 0x1d8636b85f70b7e 0x2ff24c5c3c119a9) (w 0xc6418d835b03b2 0x127c3344a958c86 0x9bc31e449f850e 0x2f1653a88670c9e)))))) (q (q (q (q (q (w 0x13ba5fec7431549 0x38ec5c044ef8592 0x19cc29d86c505fa 0x33bc34a8dcd0cea) (w 0xdcc37c83af020e 0x2f2c0794c5b834e 0x2b4e2268ad298c3 0x32963e7881119f9)) (q (w 0x19c6338820b0bd1 0x2e6267dc6e1135d 0x268c4f485fd041e 0x267c7668b190dc6) (w 0x265437c83af0a3e 0x8bc1168347132e 0x268e67d82df0dda 0x27a61b082fd1b99))) (q (q (w 0x268267dc55d1e95 0x2e0432086431a6a 0x8bc4cb8dcd0d8a 0x268616f86f90dda) (w 0xcac74a8e2b1709 0x33f637c8a6f1506 0x3cec22f805b1c9d 0x32d415788db09ea)) (q (w 0xdc467e87ff07e2 0xba401d80711342 0x23fc2ae8f0f1b12 0x18bc37089af18b6) (w 0x1a744cc89a513d2 0x41c376822f132e 0xb7c4d18977132a 0x16d24bbc51f133e)))) (q (q (q (w 0x157427a835514fa 0x10c443f49219242 0x3c3c7588a7d1242 0x69c46d88ff0aba) (w 0x25dc0ca81af033e 0x8bc4cb851f133e 0x26ba218c6e50dda 0x265c37286e11a26)) (q (w 0x10c621886ed045e 0x1dd421e8c13064d 0x1d542b78fa71f52 0x1574501869490ff) (w 0x124455281950a6e 0xd1c08383af10fe 0x1b9476689af132a 0x265c16f87051542))) (q (q (w 0x1d542cd86ed045e 0x2832117c4311352 0x190454186b30cd6 0x1be41f68b810ffe) (w 0x2dfa16fc3a906c2 0x8bc4ce4431897e 0x124603b8460845f 0x1dc42d4437886e)) (q (w 0x8be117866090b7 0xdc415c8a731c45 0xebc49346618db6 0x1d6c0e08ad490ff) (w 0xb9e04482e691b7 0x30ba47fc1bf0185 0x248652d85b50a6e 0x8bc4d585211339))))) (q (q (q (q (w 0xd4e03b8352845f 0x296a143c2871879 0x25de2c989278376 0x26565f182af0055) (w 0x2f9c06184950121 0x392a16bc25705ae 0x1a1c69344959cba 0x1ccc14f86b8932f)) (q (w 0x349c2c7868709c6 0x195c61b854f0abe 0x24a214fc9551d5a 0xf661d183d9174a) (w 0xabc1778ba91e0d 0x157e5ce822e8a9f 0x17dc35d86831411 0x12b42f349998be6))) (q (q (w 0x267e3008a06933b 0x3844399854d132d 0x13cc744499797fa 0xaec040878a9343) (w 0x219c327826f03ba 0xaee1c7822e84df 0x349a1c7c4871719 0x349a3c5c58b0b1e)) (q (w 0x16dc2dd854d09c6 0x78c04a49a38276 0x16342c88d08934b 0x285c28f8a069353) (w 0x285a4d4c9a91357 0x26a4503851f1d62 0x2f224d4c08b036e 0xf2c09e49af8aaa)))) (q (q (q (w 0x2fca09ecc8b05c6 0xbfc5264a739832 0x293628f8a0e85ff 0x17c69881971a95) (w 0x12f4643845b126a 0x35c6b084db0b76 0x245417485050a9a 0x2a2460d84551aa2)) (q (w 0x1bdc083820f1ef6 0x38f4507898d12de 0x293450f8edf0eb2 0x1b8c3708a3714a6) (w 0xd04372860b1386 0x1dbc0104455845e 0x140457d8a2d151e 0xbdc10783290fda))) (q (q (w 0x1b8c51b476f820e 0x270a3b7c9150ede 0x11543b78a7d8dca 0x28b2550cedf131a) (w 0x136c194894f0a02 0x16f40e6820f09d2 0x41c371855d146e 0x2a8437289c305ee)) (q (w 0x3b7c4c6875908aa 0x1a41674aa1941e 0x2e365268a1e859f 0x1d5c7a94aa19542) (w 0x27f610789fc9793 0x2d2c19485011465 0xd417b8107041e 0x272450a8a3d1326))))))))) (q (q (q (q (q (q (q (q (w 0x2d2c01b896097cf 0x258631484331b3a 0x9b465f8325059d 0x140400e82370c6a) (w 0x17e432f8e2107fe 0xb3e10782f703c2 0xc9617b85011c51 0xb3a1ffcc8d0ae1)) (q (w 0xb3c7cd45718dbe 0x16241f286df0dc2 0x281a32fc51f1302 0x197c5d74c1392c2) (w 0x147c5e48c391826 0x2a8422a830307ca 0x59c02889b29827 0x2f9a58fc4f3163e))) (q (q (w 0x18a45e486e30dc2 0x306622a8aa10642 0x2b34370833b1391 0x30665508c190eae) (w 0x12f42ad8c0516fd 0x14bc5408e650986 0x26e42798d790b7a 0x304c37286290eae)) (q (w 0xb3c7364a819542 0x2c742618e731a12 0x8422c8c050dba 0x18a4371855b163e) (w 0x35e427985bd0a5e 0x15645e4875707ca 0x2c7e3ab84f30b7a 0x285a0cec19d0255)))) (q (q (q (w 0x83c194850112c2 0x41c4c182f70606 0x30bc3718a18985f 0x2a0458f8c2f940a) (w 0x11545508c131792 0x197c61744559832 0x26e428f8bae8cbf 0x26ac37283e50cbe)) (q (w 0x1c7c2ad8757159a 0x36043ab8acd0802 0xf045e9465f8606 0x258618189609357) (w 0x24043208eeb0405 0x2a060f081c51aea 0x243a550cc2f1371 0x243a58fc92f0372))) (q (q (w 0x243447e8901059e 0x281c16785889793 0x2a8428f89b71302 0x1b741bc8bc9038a) (w 0x1b8c3708be707ca 0x18a43ab8acd0676 0x28ec2b889c69827 0x2a822b8c9911462)) (q (w 0x2c7c4978b330382 0x1fa453788c31b52 0xf9416781490fbe 0x2a3a0a4c2f70dba) (w 0x7143f6890d15f6 0x147c1078aa10652 0x5245038f57144e 0x1b8c3708be705ee))))) (q (q (q (q (w 0x18a43ab8acd0676 0x147c55041499826 0x26f45d78a81138f 0x10241f281491376) (w 0x1d5c566833b0dc6 0x2a820a4c6dd0c52 0xf945e4851f038a 0x1b7437186e117ce)) (q (w 0xcec0a486291302 0x271a540c757159a 0x37c5e983c11126 0x5244bc89811502) (w 0x2f9c2b886dd1826 0x2b3437186e10676 0x11541f2865f12c2 0x1d5c7a986290eae))) (q (q (w 0x524305822e8293 0x15c676f8b8c8293 0x2a243cb8b7d1aa1 0xf040348ba50fe6) (w 0x2a7c49a88ef146e 0x7040e38e3d0dc6 0x26345268a1f0eb2 0x11540ca81070ae2)) (q (w 0x52450783410292 0x287a305c14914fa 0x7143b7465f8a3e 0x270c32f8571131a) (w 0x1154305822f0dca 0xbdc4fe44558292 0x52422a8a0e8ae3 0x10cc55c8b5688ab)))) (q (q (q (w 0x197e2908a0e8c17 0xa6a065c58d0195 0xa5c33c821319ea 0x197c5274297877e) (w 0x7146e8429b88aa 0x36a43f78a668cbf 0x1c1c761850e8edf 0x148452748938a6e)) (q (w 0x271e5c88ca892c3 0x8ba4fec44b08b1 0xbec4764a4d8666 0x16c027845a91db) (w 0x216c0f8866894cf 0xbac3168d7506a6 0x13cc3ad80ab0672 0xd4e454863c83e3))) (q (q (w 0xd4a42dc49b0cd1 0x113a454c6d906f2 0x236c70b85990dce 0x11ac2378e110ab2) (w 0x2a0600484f30eb6 0x113c01686131365 0x3c2a68e170a1e 0x2a7e21a800909e6)) (q (w 0x35ca550c4491c91 0x285258fc3fd0812 0x2bbc2908a131e4a 0x1ae461d85f30c82) (w 0x14dc08a8b1f0d76 0x12fc2dd8aa50382 0x24279875b02ce 0x2a840f880ab0dd2)))))) (q (q (q (q (q (w 0x30d208ac435153e 0xd6c1bc822f0666 0x284c4848a15165a 0x14dc0558aef0a42) (w 0x385c22d85f30c3e 0x294421a81150062 0x16f208ac6e909e6 0x4520f8c5bb0a5e)) (q (w 0x8ba08ac29b1502 0x134198452f966e 0x1a0c5b54a81809e 0x24162f9890516fe) (w 0xa0c34d822317ed 0x39c4741866904ae 0x1d6c05582eb0c5a 0x120404187d4953f))) (q (q (w 0x301c2a0838f0c9a 0x2dfc3098a090b7e 0x2a0c0848ce70cd6 0x229445787c514ea) (w 0x1bbc1dd88b1114e 0x260422b8069168a 0x1be42b7892911ca 0x236c2388a07153e)) (q (w 0x15344a78a15154a 0x1d6c23a85250dd2 0x1c8c48489e309e6 0x4260558a130daa) (w 0x34042a0853b18fd 0x11d636a8f251862 0x1ae41d1866b152d 0x8ec02682af0662)))) (q (q (q (w 0x112c533806908b6 0x25bc0e3885711ca 0x80c11783331b7e 0x13cc3ad84270b92) (w 0x24244aa80ab1426 0x172632089810e46 0x101434580a70aa1 0xc5c42b83f5173a)) (q (w 0x7641998dbf12de 0x255464a8e81045e 0x2c8448240a79302 0x22f458386ef0be6) (w 0x12f411783790e1a 0x268c59b85370986 0x2554279875b15aa 0x1be436a87231212))) (q (q (w 0xcce0558a13142a 0x3b8c4cc8de31981 0x13cc3ad82eb1ce2 0x17fc2248a0887eb) (w 0x1d6c1fa8981120a 0x22ec5bf43f589e6 0x13cc22584bf00f6 0x17bc0538a088aa3)) (q (w 0x10cc03d804f140e 0x154422c845f084e 0x1546279875b0156 0x190455285371e49) (w 0xbac7388e830986 0x1bbc45388670aa2 0x284c36a875b07ea 0xccc0e38a150156))))) (q (q (q (q (w 0x29c2e484748667 0x229c3e287e910ce 0x26045038a091162 0x18b430f86130dde) (w 0x282c50a83330be6 0x1b54391890913c6 0x29e25180ab1426 0x349c05383d31b2d)) (q (w 0x1d6c22a85210212 0x1fda053c1150536 0x2ae4053410985de 0x4565248ae4814f) (w 0x18f4177c271060d 0xf0c572433386ee 0x148450243f58776 0x15462918a0488eb))) (q (q (w 0x390a2e4c5211411 0x148450345ef8912 0x1e243fc83c48c7b 0x1aa635483f28d17) (w 0x2e0c40086cb1b79 0x22be3658bb28fab 0x2402482c0211445 0xc2c54780d71056)) (q (w 0xb1c5ad8e2e92df 0x345406b88929333 0x224e0f088671906 0x13ea4d1cbd515c9) (w 0x3e2254fcd891e1e 0x13c42de4aef911a 0x22be457830a960f 0x2c7e0f08afb1d5d)))) (q (q (q (w 0x2c7e58f8537177d 0x8ba590c51f1425 0xf4472f416182c2 0x219c53a8b64965b) (w 0xec2599c6430db6 0xdb462643b189e6 0x14dc32084b8966f 0x20044618b6f1766)) (q (w 0x1be42798afb0fd2 0x67c72a44b986da 0x2d961628f8896b7 0x212a142c2850cd1) (w 0x2e6a5b5c07500de 0x190c36d886714ea 0x2e761b6815a9737 0x4525dfc3a513d1))) (q (q (w 0xeb46e64115979e 0x2f9e1d78f809793 0x51419382ff0655 0xbdc70c4bf78642) (w 0xac470e86509827 0x1f4c5a8888104a6 0x1cac293848d0966 0x2dbc66f8bb31ba6)) (q (w 0x1be460988c311a2 0xdb417b8321028a 0x39bc5f542538dba 0x324c599465197de) (w 0x220653a864316ee 0x8ba129c3af04a5 0x1c141294b5181aa 0x2fbe2b4890884a7))))))) (q (q (q (q (q (q (w 0x306627484dd1989 0x33ba255c1070955 0x2c844824c2f86e6 0x30d673e89909643) (w 0x1be44848c2f139d 0x30ee1628be2985f 0x1b6c32181a71701 0x26147ba898d11fa)) (q (w 0x30d44bd4c3d92f6 0x273c1b98908986b 0x30f661a8c3c98b7 0x30c05e827b0121) (w 0x31fe00a8f4684f7 0x31fa5f2cbe51409 0x70c5834c7f8032 0x322e37f8aa2960f))) (q (q (w 0xc9c649c7ef098d 0x32a61d786d10d92 0x2b9266fc5411b65 0x3e5c7c34cf58a76) (w 0x8ba67ec6f9012e 0xebc59d4d0981de 0x24244e786f90db6 0x38ea689ca071426)) (q (w 0xdac5c44d2f8ce6 0x154c2b28c7e9a63 0x23445c88da89a6b 0x2a3c3f1850c9a97) (w 0x281c4848a030c86 0xc0c5098a0f139e 0x1be46498de89aa3 0x35ce53a8ce09927)))) (q (q (q (w 0x2f9a674c53d19d1 0x1f8c0ad4be786da 0x2d326c0c6dd0e16 0x348c6f58c930d42) (w 0x1be436e810706da 0x324e1bc8d80969b 0x16dc0e6858b18fd 0x37c6494b07960e)) (q (w 0x104e0dc84129927 0x1c32691c343045d 0x2fcc4648a75128a 0x3cfc4e486dd0df2) (w 0x1b9411789bd1386 0x36f676f86e31d7e 0x26c44dd837319c1 0x1b944e44dbf8dca))) (q (q (w 0x23d26dfcdbf1b93 0x109c23080791286 0x1b6c32185a70c3a 0x27845198d8b06e6) (w 0x18bc3718a3d1392 0x2ca46eb4d8b9dbe 0x202454188691b16 0x36fc46188b7117a)) (q (w 0x15bc0108dbd1dbe 0x33826c5ca7d0dc2 0x36fe5948dbd950a 0x243a6c5cd8b1bd9) (w 0x3241d78a031712 0x374611786dd0dc6 0x29d46708f0b13a5 0x240c59483791192))))) (q (q (q (q (w 0x1b8c1178dd113aa 0x33f26e8c0211dbe 0x35ac53a887310b2 0x190c46488cb1da2) (w 0x19b459485f50b7e 0x27544eb890313a6 0x37b637c8321028a 0x1e40388af9110d)) (q (w 0x147421e845f0062 0x32d461781071952 0x20ec46888090cda 0x20ee37c8abd1196) (w 0x20ec63a8ce1144d 0x37b455e88c914ea 0x2afc75f85a70b46 0x15bc37186f91ba2))) (q (q (w 0x362c0108edf0c5e 0x1c4578845e9077 0xd46f08af909f6 0xd0c55f85a70b46) (w 0x2ad44a148878c5e 0xdcc03c88f5151e 0x163452e893a956b 0x12f45bb8c7f1002)) (q (w 0x118422f8427085a 0x226c49d4abd86e6 0x23d42c682c9061e 0x2ad455e84f51cd6) (w 0x190c443822f05ee 0x1b8c51e862f0bea 0x39aa443cedf13c2 0xbdc55a88b5129e)))) (q (q (q (w 0x221c5198ebf045e 0x1b8441d89e11236 0x362c0108edf0c5e 0x221e4048c569077) (w 0xebc6e9837311a2 0x20ec4ed8a53122a 0x15bc3708edf1b16 0x1e4420483b8042)) (q (w 0x163447784db09ea 0xabc0ca81af0b22 0x360c1f583ed126a 0x8bc1a18e9889b7) (w 0x202426d835b06da 0x15bc1d78dd311a2 0x11544ed8a5314fa 0x136e41d80210dc2))) (q (q (w 0x33843728f0b1375 0x8426d88c914ea 0x2fcc37289bc9083 0x136c2b786e31082) (w 0x1b846e480210df2 0x117c21e8dce9083 0x1c43728dd70b4e 0x1b843178abf1d7e)) (q (w 0x298c41f84fb07ca 0x8bc1a1883b06b6 0x136c010884106da 0x3b7c37289b08b4f) (w 0x7a465245a78b4e 0x3b446b5861d1492 0x219c3368643172e 0x29d437c8bcf0dba)))))) (q (q (q (q (q (w 0x113a420cb291192 0x10bc22c846100e2 0x16442c68c1918fe 0x169c4e98da9124a) (w 0x2ca44688b910c5e 0x1b8c4ea86e113c2 0x136c2b780211dbe 0x226e2fa8840885f)) (q (w 0x136c010856f085e 0x275c37189d50b4e 0x10be3708edf13c2 0x2e5c1ad81d9062d) (w 0x274c36d86431b7e 0x10bc11783431d7e 0x278459488c910ce 0x15bc37086e313aa))) (q (q (w 0x10be76f84db0042 0x3e4c5cb88e10939 0x219c1d786db0c86 0x32e245acb291192) (w 0x23861178abf0b46 0x1872477cdbd1ba5 0x1fa4434830b0396 0x3bf20e5c8c3117a)) (q (w 0x92c47a805509ea 0x298e03882af0592 0x1a9c356848304c1 0x1fa40b48880956b) (w 0x298c55a8895111a 0x2ecc2868e4d0df6 0x7942ae8a9f0396 0x28f42fa814303b2)))) (q (q (q (w 0x514371864311de 0xbdc36e862f0642 0x3c2c519416986da 0x169c21788e102d2) (w 0x1b842b7802109b6 0x35c12141cb9076 0x3241d78f81144e 0x23841b681690396)) (q (w 0x15bc37086e3085e 0x169c26d883b0042 0x156c6b68af282d3 0xebc77c8dea8397) (w 0x72e3a581ca8487 0x164434d416982d2 0x1e412281c91ce2 0x2bdc707816713ca))) (q (q (w 0x142438f8ad502ca 0x2afc58c86e30ab6 0x1be45c141658eaa 0x95c3348d74885f) (w 0x9144d942a18542 0x91627986bb163a 0x22ec12282a10d35 0x59c25e8ab900e2)) (q (w 0x1b8c58c81651f4e 0x11543aa862b0dc2 0x29aa0b2c1690d3a 0x32746a44169884e) (w 0x16fc45a851b0af2 0x3b4462982070db6 0x219c13285f519e2 0x131c46688911192))))) (q (q (q (q (w 0x9161a186f90cda 0xa862df85f51a21 0x39ac26dc54d0a0d 0x169e370862f08c2) (w 0x15342ad84311991 0x1d5427989e5154a 0x1bec70444318c5e 0x1ab46888bb30906)) (q (w 0xd0c157822f17c6 0x33c4103824d0496 0x2c3c44688bf0bd6 0x2194433886b1012) (w 0x1b6c321861d10da 0x2b0234dc5f50b7e 0x10f434d89050e96 0x28f4317859b08be))) (q (q (w 0x3b7c4f08a010dc6 0x1a6e52980351496 0x1872249c74b0925 0x8436d864315c6) (w 0x39ac47a82c90926 0x294c2fa84cb09ea 0x285241dc6e3147a 0x28cc218883b0d36)) (q (w 0x169c213842d0866 0x1b8476f89e102ca 0x169e1a18f9c8863 0x285234dc55d1e1d) (w 0x35b4519483b820e 0x241436f855b116b 0x1e4457d815b0616 0xdac06f883b0256)))) (q (q (q (w 0x8bc17b869b1236 0x212c0d780350b4e 0x1dc03c807111ea 0x27842cd843100be) (w 0x1b846e486e11dbe 0x22ac5808e2a8863 0x3244dd483b876a 0x274a470ca27145a)) (q (w 0x38aa477cc930c86 0x36a41e08b9111a2 0x2a2e1d78a8a94c7 0x248c6ce843718c1) (w 0x1b8c4e189bd1b9e 0x242221bc6e50c5e 0x10dc1d78deb1a62 0x230c4048b911156))) (q (q (w 0x3b7c382836d1242 0x130421e84dd0aba 0x1b742ac854d18fe 0x192466e4437845e) (w 0x324c2bc8bd30c96 0x240c6e8837901be 0x275c4e789b113b6 0x1b8411786dd086e)) (q (w 0x1c140b286e5028a 0x157476f84310df2 0x15642a68c7f0946 0x8ac17a824e886f) (w 0x11443e3827f04f6 0x11cc28583190b4e 0x10dc1a18de115d2 0x1b9476f862f0dc6)))))))) (q (q (q (q (q (q (w 0x13742ae81d50e0a 0x153463f84c10896 0x23bc481422b8ab2 0x270a13fc9b113b6) (w 0xdb469f8dd71b9e 0x8bc78586dd04fe 0x8ac0ca85af157e 0x1c1437286e1087a)) (q (w 0x14dc76f84310df2 0x250c46e422b8aba 0x37ac6a842f59386 0x20245c882f505ee) (w 0x9fc1b68b6f1186 0x10de37c87050dba 0x2a52228c1a71cfd 0x26f44dd85af8db6))) (q (q (w 0x114434a48ef9386 0x276c2d789d29243 0x3d4477892113aa 0x2e8c1ad816301aa) (w 0x10dc117834315ce 0x1e4038850508e6 0x117c22c8c050062 0x1c14372862f0dc6)) (q (w 0x1374115853703aa 0x15742ac854d18fe 0x2dea018c4311dbe 0x3b6a06ac2f7075e) (w 0x24745c0822b8886 0x2dd46e786db1592 0x270c37c87051376 0x240463981a7137e)))) (q (q (q (w 0x10de38289bd136e 0x388c4f48cdf0d29 0x245451681070db6 0x29d453c8679141e) (w 0x131c31b8a651002 0xebc1f687ff1506 0x25c51345af8df2 0x200453a85af146e)) (q (w 0x16be1d786f907da 0x23be0ca8d8f08a1 0x316c48a82451219 0x16bc63a83731406) (w 0x8b4371843711de 0x3b7c38281450c5e 0x81c7728d48848b 0x24cc54188691122))) (q (q (w 0x33f445b88bd117e 0x15e41178ed10686 0x1b6c2df85f50afe 0x37b413f81070cda) (w 0x26c44ed890313a6 0x9144ea89d7139e 0x1b940a286e31ada 0x91676f86f90c5e)) (q (w 0x3064535842709b5 0x298c30c8a5b0996 0x1b6c32185bf0bea 0x26c44ed89d30cda) (w 0x52e0a586e313aa 0x291413fc12717a5 0xebc1b686dd141e 0x3245a68a088687))))) (q (q (q (q (w 0x372c0a143438686 0x270c4de8ac9123a 0x52c1b688e10686 0x1c46b68cb9045e) (w 0x9145288f0f05d2 0x3b7c37086e30062 0x59431786e50862 0x36cc3358ada8063)) (q (w 0x1e240418e710ff2 0x9a40ac88dd055e 0x80c06f81bf17c6 0x248c40487a51506) (w 0x22dc4df89b71202 0xecc1da896f1186 0xb7c25c870d1a7e 0x1be40a28a031682))) (q (q (w 0x8bc36e819509e6 0x190472d89e48297 0x230c095871100be 0x2a3c3f387e90f2e) (w 0x331417b837901be 0x273c4d8890318aa 0x153411786dd0296 0x38440ca85370aba)) (q (w 0x35e42798aa5157e 0x3b7c37c80310eaa 0x59431786e50862 0x3d3c5528c7e8063) (w 0x1d2c2ad84931c22 0x5942cd8031120a 0x31fc6b085348063 0x22dc2688e9a8297)))) (q (q (q (w 0x190c2fa8bcd151a 0x59637c85bf0cda 0x14f42cf8adf1c09 0x16fc59489c102ca) (w 0x19b432186f90bea 0x916213861c82cb 0xafc32381e5182d 0x15844418e0485bf)) (q (w 0xd0e5878a831122 0x213a218c6e11325 0x10de39f8f4b1902 0x3622268c1c31d4d) (w 0x298c11745af8ad2 0xd0422a847d130e 0xcee37686e30676 0x8ba23ec69d0291))) (q (q (w 0xd04117438d871a 0xe7c60d8e728683 0x191e3ac81c1190e 0x34da388cab91ce5) (w 0x2644266822f1a96 0x30141e08985029a 0x15bc2c784bd1326 0x11f44c686e3130e)) (q (w 0x25e4323891f0eb2 0x23f40ca84dd0dca 0x38f44c248e1838a 0x11f44c68d5d0676) (w 0x25e4323891f0eb2 0x2644218833b8dca 0x23842d985370ab6 0x2642470c4dd0eb2)))))) (q (q (q (q (q (w 0x264c29b855b0676 0x260447084370b7a 0xcee3ac847d09ba 0x264a21bc46f12a1) (w 0x219454186e11b46 0x264432186db0c3a 0x253c2138985086e 0xcec427871109b6)) (q (w 0x11f44c686e3130e 0x25e4323891f0eb2 0x271c28e433b8dca 0x11f6715877511a2) (w 0x84c7608d411a3d 0x191e2fa8cda89b7 0xcec388cadd1305 0x5945428f868677))) (q (q (w 0x154c21b41658db6 0x23866a58cb28aa7 0x2602477cc7d045d 0x25be4c789338a42) (w 0x1ff65328cdd0ff9 0x26bc0b68391011d 0x1652047c46f0372 0x25ba0b6cdc50e76)) (q (w 0x27b45d043918676 0x27063098bc6935f 0x3bc61a8c4d1301 0x1c1407f8a8b045e) (w 0x8ba077c19f07ca 0xe444bd49c79576 0x3be4b7843101de 0x1c1461a836d1a11)))) (q (q (q (w 0x359c3ae439192f6 0x34ea4b7c993131a 0x27963c786b91506 0x25e23b9c6dd0ee5) (w 0x1ffa4f4c1070dca 0x39345724a039a8a 0xfcc11988bf057e 0x3404400887110d6)) (q (w 0x1b6c2fa86431102 0x69c06f8664948b 0x92c189824e8ccb 0x7e60fc822e951b) (w 0x8ba0f7c1ef045d 0xc6c1174317862e 0x2986530822e8637 0x8ba18cc319045d))) (q (q (w 0xdfc1174337866e 0xe2e1c5822e86ff 0x8ba18ec31d045d 0xc0c079431f863e) (w 0x3ae075822e81e7 0x8ba074c0e9045d 0x3c411743118622 0xc4e189822e81e3)) (q (w 0x8ba19fc33f045d 0xcd411741f383e6 0xe161c2822e866b 0x8ba1c3c387045d) (w 0xc0c1a641f583ea 0xd1e1818346869b 0x8120ffc30303fd 0xc5411742058606))))) (q (q (q (q (w 0xe6e1cd822e862b 0x8ba1ccc399045d 0x2fb41174a95973e 0x2af6621822e9577) (w 0x8ba560cba3045d 0x313c1174adb96b2 0x2b8e5f5822e95bf 0x8ba574ccbb045d)) (q (w 0x231c1174af1990a 0x2bce653822e918f 0x8ba5a6ccf3045d 0x33341174a899512) (w 0x2a9e553822e96b3 0x8ba5bacca3045d 0x2d4c117401b8036 0x2e7e65c822e96a7))) (q (q (w 0x8ba1cbc397045d 0x2afc1174ba19b86 0x2bae575822e957f 0x8ba5d1cde1045d) (w 0x2bd4117465d8cba 0x2aa6554822e95eb 0x8ba41fc83f045d 0x34ac1174bc79dba)) (q (w 0x2fb66ef822e97d7 0xf2266c4cd045d 0x3c4c117403d8606 0xbe181802e9833) (w 0x8ba617cf71045d 0x2f5c11741198232 0x2be657c822e97af 0x8ba39ac735045d)))) (q (q (q (w 0x2b9c1174c439aa6 0x7ee0fd822e95cf 0x8ba627c3031c7d 0xc0c2d2417982f2) (w 0x396072822e8b4b 0x8ba181c30315ed 0x10441174af79ef2 0x27fe4ff822e8823)) (q (w 0x8ba328c651045d 0x169c1174be597ca 0x8be546822e8b4f 0xfd2546c6e71411) (w 0x2a8a1fac5830afa 0x1be43958a650966 0x22945418f1498c3 0xc1a63ec8ad1122))) (q (q (w 0x44442b4c8183b6 0x2a3c48441118226 0x15542b38c7e990b 0x159c6428a129947) (w 0x188c2f045658aca 0x1c6417b8349140e 0x10cc1ad830703b2 0xbdc72b8349140e)) (w 0x26041a083e5175e 0x5e1868a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,81922609283100),(14,2576153253188748146221171624812585),(16,138555177050236),(17,2556434542301248728372048908394462233072836346617652224006),(18,633893309312739995191453434013),(20,130868728892618215167950853),(21,7674638256168252850309),(23,586853704731351955505675550773),(24,16711950505),(25,66800826099900788803485832),(26,17047003262),(28,15101288596),(30,139103723774005),(35,13208337187768711176199),(53,2150079032935904588249800676261892),(71,66195809783272061550067844),(74,389300641935207681905832873525591345864708),(75,14020088513050473963580),(78,62870636662084321626095751),(83,1013416031312355440),(85,139103321989303),(87,131402243891334),(93,31133566403653505653219348),(100,38388006967746290789048373),(101,123709756268701),(102,129660504112334830194294803),(105,67102393472023290514137230),(106,314471831225602389870454767636),(113,1567320846489067548),(114,1080950232232017972),(116,10000425012),(117,86321663090740),(118,3210026235790281318431),(119,6198777113834055598111),(120,10000310324),(121,702643465285042229),(123,262463238002884740210099412996),(126,140752589136017),(132,72846082603469412171366536),(133,1396163717401862163),(136,824246153117728854),(138,4237311749177297981555786200275051154778791982),(139,12215107735),(140,596755108134178579246958764084),(157,1153054010859167904),(158,4503172830366779974592985813885070),(160,623979815212817127169307402387),(161,37783101291044111051563044),(162,1491011),(164,136905372475504),(165,72544109479557728331432071),(166,2576175538829464527169595507990557),(171,1876131),(173,11363757332347545362452),(175,419247152002633912475140212974032112369668),(176,1026874047126208553),(177,9298154414233064145051),(178,21104030014092485154350856367713730626),(179,126458804101254),(180,3995921928164706455996816526426192),(181,8458398706495535807934369781587988),(182,37783396254276416444817437),(184,9150292207624044707960),(188,72544109497541336623005748),(193,93091568047714663261249556),(198,67102393472023290715431047),(199,314473646385417427662821318697),(204,386578382959305066761281567924922548912145),(206,10330316304961767612424),(213,11806208975237504278545),(218,11806425167262682431505),(222,13245334237813953413158),(229,139104932987105),(230,1153045214430617760),(231,307041169708493862060008423452),(232,1693419988130340905),(233,9298240004618901397700),(234,1966243),(235,1035923583082487942),(245,10773132750418941878276),(246,10773348923201055662084),(247,95119098552372),(248,1153045214363517088),(249,92919806599220),(250,125905424130100),(252,95118829854772),(253,8449478085502699847732),(254,68010157743385838343037070),(255,774711505958502453),(256,1026915284316102788),(257,1387177408263913501),(258,1026915284114505781),(262,8620598554945877501520764572459049),(267,10846928735012546469894),(268,767611684168060962188527058950),(269,6004321182859828938078344638955526),(276,1144046262788145329),(277,1416251145350903081435342660979653779625672743),(279,70124191552762044386181172),(281,886461786031288140784654999584),(286,14020088508101261893661),(289,314470925933343368480821796917),(290,107601666485346724542734437),(291,314471832996706020120186093616),(297,314474553042879622396837797929),(298,1806001728584532012),(302,311994441502579288907440308268),(304,279808000370424893023302664236),(305,140754468741181),(306,108505778346419773397311553),(307,102266259734690),(311,69288544868722721246115820953237954577),(313,111225344864159680141066285),(314,130870204740245898366582796),(317,515044717463179285298995593348),(319,35062058781549237465686049),(322,1135037413527748797),(323,130302598029444),(328,7121262956101197283358),(331,8620910540316525224013882622099503),(333,16107708528),(335,77380661434357071298175062),(336,309519165776233375327597371445),(340,945894393560854487196821340198),(341,72240992360238507778736264),(346,314470018906806646047871598609),(349,139101174472756),(359,2576153255606599785452628997480489),(361,8117414157133750182035),(363,3914977999496187675971710406951044),(367,287236245327359959558202499117),(368,1085469776657326242),(371,72845455256526777952116878),(372,131951194325124),(375,11363685274753373151252),(376,1441205211435089968),(377,33249260523574189116170278),(378,96722920826060015942467638),(383,262463237633895815541051154436),(384,14646976032994075500562),(385,85771907293237),(387,1387141674136010772),(391,16711139414),(392,103916265185332),(393,101715899752500),(394,103914923008052),(395,103366442385460),(396,103366442254388),(397,101166076821556),(398,103365100077108),(399,846777896022474804),(402,3800484176835083935785),(409,940927521831035346569444827156),(410,101717107875892),(411,136901614297140),(413,136902151045160),(415,106115288604724),(416,136902151184436),(417,318060482710469224948275920870053297158474257626841150),(419,864792845495894069),(420,11363649242107862130708),(422,1116998273120665653),(424,1396149423549374486),(425,38388007003782237519675452),(426,7563885733583007129735),(427,314474553079768606944965091376),(428,981889732597473426),(431,262463238002875734110222065670),(439,59848063818106017361830023),(442,11363433064927097757716),(446,314468808837270880602240155676),(447,106115557187636),(448,633893309312767021187264168093),(449,1148524020670759033),(450,103916399468596),(451,139100906020916),(452,9445872497402972487837),(453,106115557072948),(454,106115556941876),(455,14020088513050675093573),(456,7084306410963871440936),(457,14093884496544566468639),(459,1031425481348718644),(460,139100905906228),(461,139100905775156),(462,5152281742740121736583994464714894),(463,1153045214363123871),(464,1116972980930379863),(472,77380144830938617149128840),(483,311992928758686608703401328670),(484,38387453448309597328900127),(485,869299742987010207),(486,1148524020670759074),(487,1139543212245393596),(490,13208364209916567396422),(491,1148541613930717359),(492,767599900499239659658679869481),(493,860288146021327007),(496,1842008532686258180),(499,37783396461468940560269372),(503,2576145825245948775514051426123793),(506,314468810017930061362114166815),(511,2576128492272046993798201084141572),(520,75263934175143027849535540),(521,77378373754336014173986973),(524,111225344864159681416273961),(526,17614360255194815450199064448174727207),(527,1135039063399170237),(528,216060880781411),(529,887298196832829572),(530,896305396087570564),(533,178125984538628),(535,38388006945207401125904416),(536,136900472979496),(539,9445872508401713119451),(541,1062977070777974990),(546,1468220762757849094),(547,1468229558850871302),(551,126457663250566),(552,85771571175457),(554,16711688304),(555,1117018063188598870),(564,15053020595190753755202),(566,923326993851793540),(568,1085491220019945617),(569,932334193106534532),(570,15033376864),(571,10920981455571303841809),(572,986377388634980484),(573,34712080154090341327987238397894703216697601900590),(574,21104030014091578127881686828857090070),(576,37783433336941040001228877),(581,16912449657),(583,126941195970631135958433804),(584,1044949475913965701),(585,1139547610023706843),(586,9335137994716411863202),(587,1711436585126035507),(590,38388006967746293205024816),(591,138554371768461),(595,13577312602189103489072),(597,10603651095),(599,1720444885033148487),(603,1044961570541600902),(604,51346624230808135353235878242404540469),(611,14093884496544365289527),(614,9445872513347166208052),(616,9187564039927376355473),(618,2150190453584401461496005454520324),(621,279805884750276584673319968799),(627,1396151622304153631),(631,11806479219254303629329),(637,80273342496881),(640,93997782959210404992401449),(641,1837518131762454546),(646,1711436585126035516),(652,314470925933374893678213390389),(653,108202919607636519708975187),(661,1801492083522560018),(662,129661795582611912733114394),(663,77380144655275139454468148),(664,911231467998003576728762228781),(665,77078171666480788405477496),(666,1044949476651892871),(675,123158187925568),(676,307041169708493860410606764060),(677,732933045004696430901782167560),(679,6004189988117031487581024151855145),(680,15033376854),(681,1153060608935755995),(683,1139532766213562525),(687,869298643609600052),(688,14093884491595690663998),(690,11364189757628446318642),(693,1139536613564719249),(696,3800484172986658922518),(698,140202430685341),(699,1144046262788169905),(707,144295676237479092629783422816950273032236),(708,16710942806),(714,11363757365882650009629),(715,886463599641382996314285588558),(720,10551960984264655495182),(722,120409677684789),(723,1121489226954858548),(724,1139534415749677217),(727,16979828869),(732,5192910944804508034723052925460600),(736,13208413748962578186278),(739,886458763716739102561779728391),(740,15436030054),(744,107598678058756989990314020),(745,139104932864184),(746,12282257495),(747,1135039063063830732),(752,6247608630848379494184742447972438),(759,490930296091484166),(773,1135039063063830753),(776,10330604571072852557832),(778,136354945024120),(779,1121528813736173752),(780,8301899612812734611484),(782,107598678099293235598630980),(784,1139543212245196964),(793,17047486590),(796,3969690555134157295794631275832246199942234148),(798,15301812324),(799,943345372953688209717109497897),(803,13134644792563942072388),(808,633902376256387097212742672436),(809,2515288684753360269625641346121769),(810,37480722248663321169739820),(812,7647042893973143025903810782863380),(814,9445872508950931677236),(815,1153045214564720797),(816,37783433323410446352719904),(817,1135039063399366828),(818,11807303351597028188189),(819,1135039063399170220),(820,1135037413527748780),(824,108203030288100962167283753),(829,945896811412502722554310058062),(830,13503584177088541343790),(831,93091567993669817861308421),(837,262462633466165444101101944862),(839,9408884439712303276198),(841,140204713050337),(842,314474552304843223513463783446),(843,1148554809277931677),(844,1144045712428294318),(845,15100780691),(852,279807698323392388059114111008),(858,279807395833728110513388732462),(865,1387154319325175837),(870,18777495536829660305784121529328787462),(873,15643388477438490722354),(888,11437445244293988393001),(894,37783470270965980770877486),(897,32039854985043497856811012),(900,21104029996757999467943174895263260718),(903,8194355942810861777645007886712854),(904,15033761832),(905,1657456611449176112),(913,132506252222621),(922,72846340790319256964464692),(923,140204713058509),(925,2548021),(926,140204444623032),(944,544994935452770372),(945,1396185707164516383),(946,1022563257273840241868556894227),(947,1787965337157812228),(948,314474553079777614144354091049),(949,1823994134176776196),(950,3318039),(951,4686035996356385349663),(952,3514711),(953,15385147558008749203476),(954,12655038443398636167190),(955,3514653),(956,1751958533056086060),(957,11843318661460032880688),(958,549700692145365843257385468049),(959,11806479210458210877493),(962,3481873),(963,3547409),(964,1769972931565568044),(965,1148541615004549206),(966,38385793097219529056239648),(969,3449113),(971,3514649),(972,3547417),(975,3318043),(976,36574286183420223587663913),(977,14056927951404959334448),(978,3547421),(979,3383583),(981,3514655),(982,3547423),(984,3252517),(985,107599010140683813456879657),(986,3186983),(988,3252519),(991,3449129),(992,3481897),(994,3547433),(995,1135012671898640540),(996,14499618272979467206722),(997,1783483730447679532),(998,12876304794493026664514),(999,1819512527466643500),(1000,1842030525603495980),(1001,14942340130748496445506),(1002,53337808919304938368753045164637028372),(1003,1787978535861379090),(1006,1801489334743490578),(1008,716158662482231443),(1009,3121461),(1012,3547445),(1013,1117019159478968419),(1015,3137847),(1018,2576175538829575279709225532833823),(1019,68009752068149049088393352),(1021,421967749342159459622661963987299036446724),(1022,4259615217133082459089990270190542307224551454),(1028,3547457),(1029,3219805),(1031,11363649242107861958661),(1032,3318085),(1035,3252551),(1036,3318087),(1038,124826092304153396034289690),(1039,126035128804232467466305562),(1040,14610298737421724516418),(1041,224307217989731),(1042,15385134060406556999730),(1043,15532708012996233412658),(1044,15938536382617843548210),(1045,15100780692),(1047,3318097),(1048,3285353),(1049,3318109),(1050,7646782895130054720405976321114141),(1051,2810177),(1053,38388006967746290789089311),(1054,1031433179473846441),(1055,846777895552704564),(1056,21104030014092485191253353913544794165),(1057,38388006850631808145678353),(1058,59544208847036598541131836),(1059,1134987379439861884),(1060,1724948480633831455),(1061,1143994578694602878),(1062,127554355494998),(1063,1013431426019033128),(1065,1396163716931960851),(1067,80273342496854),(1068,13208337187768711651407),(1069,1135037413527888044),(1070,1044949473967538311),(1071,819735405523927094),(1072,1035908187637710950),(1073,1008886589873487968),(1075,3416421),(1076,3449189),(1077,3481957),(1079,37783101291044110716018729),(1081,3449191),(1082,3481959),(1087,96718751479049958212427805),(1088,126035977494082992298827836),(1089,111225344864159682825822285),(1091,1950094376940568605),(1095,4686035992508765700127),(1096,3481969),(1097,1032479775680835256239520129065),(1099,302092432050332777926875299860),(1100,36574286156377732552196128),(1101,2576175538829649066693219569819701),(1102,107598382910851808959569961),(1103,1032473428561901739074327486470),(1104,314473344264642967556124311583),(1105,38387564200851425773150249),(1108,38388007003777839204311069),(1109,1441221704109490207),(1111,7708078258235046549356053585633300),(1113,419247152002633912475140212972383449022470),(1114,139652741709924),(1116,66497856797758229383905413),(1117,132506520920200),(1122,3137905),(1123,8412544052311901675572),(1131,1117012568181407864),(1133,1085491220019945631),(1136,4685968444011242233887),(1137,4612194980714644938793),(1142,126035018222850515277357075),(1143,103366442131508),(1145,1148554809277931665),(1148,11363757328498919055401),(1149,792349633234360415119676465200),(1151,68009751991578509574258824),(1154,138555176222816),(1155,1044962121035686024),(1161,262463237744594295481530769412),(1166,38388006967746293205008432),(1168,3164412463288981648804749706190870),(1171,1013431975908991133),(1177,11275280424),(1182,77378373727303970109776029),(1184,16980385813),(1185,1441214007528095761),(1186,1876061),(1188,1693419988130340967),(1190,1148541615004549255),(1191,15369773275),(1192,9445872508401713119436),(1193,13245334269153927553118),(1195,1391642524783001622),(1197,1013406683718885509),(1198,4686036011203685048382),(1199,13208413752811003355174),(1200,136355548889175),(1201,1400689311288770622),(1202,4464580473187998277652),(1203,108203546837467422882455593),(1204,11806479192864413949969),(1205,13208440776058035019846),(1207,636377956280470972875318091816),(1209,14020088513049668231213),(1210,37782916774043986040168465),(1211,1148541613997547677),(1215,1212485),(1221,1396185707164614687),(1226,6490886104587260233808294204416029),(1227,77380661380305079206658134),(1228,34156139369251539911999505),(1229,36574286156377732686512160),(1230,108202919607636519910367311),(1231,1026887243078115414),(1232,77380144821931417693331625),(1233,95043827675928402801898306081223493289915441576509481),(1234,26125523844275107789719531484160421034704033202193),(1235,11363757363134139375652),(1236,8412431456273702166628),(1237,314471832037259129113675030548),(1238,111225861386506744732450857),(1239,557136191579524261211475681320),(1241,1085495068646211720),(1242,36573843258872980180303901),(1248,1148550411634614448),(1251,15100780596),(1254,314473344264642967556929617951),(1260,1459208065340842005),(1266,46694326245562138096923547136128958526),(1268,1121488672030785559),(1270,14698127508),(1271,15101173908),(1272,36574286196931570010931217),(1273,100615985537171),(1275,299616552193046385068060434461),(1277,1116972980930379896),(1278,1044949476652384391),(1279,824251650474549300),(1281,1445725307763671102),(1286,1720444884026400827),(1294,262472306053471622684423503900),(1301,2150098843603716459575852614696964),(1306,11806425149670295044137),(1312,14020088509751603486811),(1314,110758167312064547765264765530485822708372092156870688),(1315,1391629878520086536),(1316,1711436585125765173),(1318,106115288719412),(1320,15100780677),(1325,1013431975908999325),(1326,11806208974138932191261),(1327,76473708738601342357446709),(1328,828757449729155124),(1329,38388006967746290117943327),(1330,1720444885033271358),(1331,114362363994247),(1332,14093884491596093415511),(1333,2353039321721917269672125079879748),(1334,3383639),(1335,3383607),(1336,139652943683742),(1337,945894393560867997995703713862),(1338,3416445),(1339,421971238626495623837783361260723659489286),(1340,14093884496544566927422),(1341,13245334262553636167702),(1342,136905304703030),(1343,1396149973036736534),(1344,855785096552194183),(1345,3383679),(1346,3137917),(1347,314474553190408551085539557407),(1348,1089588),(1349,38388006751547119590703126),(1350,17113595990),(1351,1387177408264028189),(1352,1157564209166024768),(1353,1157562001754161216),(1354,851275997957562420),(1355,4686036011203483729982),(1356,140204712665245),(1357,9150310206077084893214),(1358,3121473),(1359,120956816244849),(1360,1085494518890488004),(1361,2150173131189928875084353894891550),(1362,1153054010859307228),(1363,1148557007965921332),(1364,77078356079878331919204404),(1365,123153356210272),(1366,111225640025578959729721392),(1367,140754199969961),(1368,1153060607929049247),(1369,129757741613225),(1370,500914421643819640010615308132436888911916),(1371,160950945671151468505186172948),(1372,1843405),(1373,77380587629359778128920628),(1374,77380144655275689948479540),(1375,140754199846964),(1376,101166680801332),(1377,1396146124611698710),(1378,140204712927420),(1379,9335174030108284944436),(1380,38388006967746293205008422),(1381,2629943),(1382,140754200436920),(1383,1445725307562344510),(1384,16980385988),(1385,1044962121102794887),(1386,1153054010859290784),(1387,11363739315200122454036),(1388,139102986403949),(1389,1139514621251829812),(1390,11275083816),(1391,1031425479670800436),(1392,13208440776058102145091),(1393,633883637795502606018277417012),(1394,262470492037476332793191841836),(1395,103366442246196),(1396,16979828788),(1397,1153060607593291828),(1398,140754468700221),(1399,125732897434907099368128553),(1400,77380587588826831726772276),(1401,869298094457782324),(1402,140754468184116),(1403,125906430500916),(1404,14765154356),(1405,3416373),(1406,125908846616723),(1407,38387711734251827593969696),(1408,3137857),(1409,1724914395571945504),(1410,77078319244940828349309135),(1411,633902377990565719612000018577),(1412,1148557009308385505),(1413,140754468479133),(1414,287228385649131817761157406740),(1415,3383655),(1416,2150158270771006118243477641109550),(1417,1720444883154198590),(1418,8302025738897511932049),(1419,828762940978290711),(1420,136905372737720),(1421,72846562326919316090921136),(1422,633901471333153050184327495877),(1423,126035128849273409461723177),(1424,16913473660),(1425,314474553079777614144353992736),(1426,36572293687334791498874900),(1427,8892199939422498898056),(1428,14093884498193834369118),(1429,4612235510911798231069),(1430,7121271975399778410631),(1431,11400650854583918886972),(1432,309521886338902304169849552916),(1433,126035128889807458127020068),(1434,13758603412),(1435,4686035992508765741087),(1436,3121463),(1437,37783433390982034291671069),(1438,9445881507353287975057),(1439,38385793119740276106379296),(1440,314474553190408538990710325280),(1441,257509664014224383754369138696),(1442,4686036011203080994878),(1443,89464348029142593159110694),(1444,500914421643819640010504582637496452988972),(1445,15571132580),(1446,869298094457651252),(1447,172884214037719771400932070998304895778876),(1448,84672462872628),(1449,77078356138407532808126516),(1450,10920940922624901677063),(1451,9298240004618901356740),(1452,58337607596433072041746484),(1453,314471832295536066892524675092),(1454,15385147574505182036028),(1455,1441187618913329169),(1456,11363716799950899028004),(1457,15385147574505182167100),(1458,111225787599531549271793705),(1459,11806488200064608370720),(1460,1396149973036736550),(1461,1143994579432841342),(1462,11437553318590417379366),(1463,14020097521899197399100),(1464,72846082535910472508784797),(1465,114362498031749),(1466,828757999820709940),(1467,126035128867289459990233148),(1468,1387137825576951828),(1469,287221736446443471758726266900),(1470,1261089811427672072),(1471,633901471333153050184327495884),(1472,309521886338974364513270726688),(1473,37783433354935644281241632),(1474,262474118076930293647676858374),(1475,33854018585804027250196524),(1476,35061247124809994245414941),(1477,77378373754336014710857885),(1478,16107962480),(1479,1441249191900200992),(1480,3547447),(1481,287221736446443472858439221268),(1482,4686035980413466746909),(1483,107598678099293235598630948),(1484,314473646274736963220564008998),(1485,126035128889807458127282244),(1486,11363757335096324431892),(1487,14765236276),(1488,1121502422705012788),(1489,101166412242996),(1490,11437445230550092947487),(1491,1720444882952634419),(1492,79170608898057),(1493,11806479192865823260701),(1494,1396151622304055327),(1495,1121498017812709430),(1496,100066162040855),(1497,14020088513050138124341),(1498,761877),(1499,127558718095493),(1500,314474552304843223513463832608),(1501,9150598493084864209016),(1502,62870636653085369849487502),(1503,4611978784842451255318),(1504,15790975927630359339028),(1505,933444573054567718107344601165),(1506,8458079279276121550873565743300653),(1507,139100570230836),(1508,19647258425752038678978582),(1509,8191075032088595030158),(1510,14020088513050473963612),(1511,14020088513050473570349),(1512,1135030266232430748),(1513,35062058781549237465686036),(1514,314473646385435442613234032681),(1515,7121226931706654785588),(1516,19647332212727234408218646),(1517,9298280541413594202308),(1518,14765162565),(1519,1144038015242321948),(1520,15369732117),(1521,1441220604597764125),(1522,1026943871617777716),(1523,38388006967725399397015572),(1524,13208364209366676987945),(1525,1139511871331786804),(1526,127558717841460),(1527,139103052677148),(1528,72845455265533977341075592),(1529,14093884496544566927454),(1530,1013418780964036744),(1531,767554863178799545422083964932),(1532,314470926191642825358326612016),(1533,314470925933374897526839713823),(1534,1148550411231936732),(1535,13171538285660035973180),(1536,11806479192865823432752),(1537,9298240004069145542852),(1538,136904567292102),(1539,314470321470415540720478142508),(1540,279807698323495988993156718633),(1541,279807698323500495343442067494),(1542,13208620918393929523298),(1543,38388006967746293204910118),(1544,14093884498192089145375),(1545,1072091135268264128056886992937),(1546,21103725755664602793293956060455157782),(1547,287236245327382478658266857508),(1548,9445872497402972487732),(1549,140752589529248),(1550,487302628465918862921509093492559708536876),(1551,2535603289261842429467073706270749),(1552,14905541226988472623148),(1553,2576165636215955190222519139557405),(1554,9445818456959444705440),(1555,4612194980714175078429),(1556,77378373745326614956466321),(1557,4686036011203080773682),(1558,139104932864188),(1559,1153060607593242676),(1560,107598678076772488547999780),(1561,1013430876330262687),(1562,9298023796647515365416),(1563,1153060609002873020),(1564,136905372475576),(1565,11806479219254303727645),(1566,345768760341883567298254819261308000485416),(1567,2576175539736601708340870654853168),(1568,5192774759006483017719016221106277),(1569,13154541620),(1570,14093884498192089202719),(1571,9372026932528314458153),(1572,103366958029716177836752903),(1573,614081130122138649675026276472),(1574,4686035992508765798431),(1575,14020390255875379257397),(1576,38387453479834795660148768),(1577,13208364209916567396390),(1578,864791189852258327),(1579,1441187619047702557),(1580,63477898356985088577031112086896042078),(1581,864776898751414333),(1582,1116968032187777040),(1583,9150242661430939549736),(1584,519972560685190730473846523740230540312606),(1585,1085494518890414216),(1586,16980385940),(1587,1153045214429700129),(1588,1139516821281816738),(1589,1044948926359699592),(1590,1720444885033402430),(1591,1085494518889906311),(1592,14093884498192089227295),(1593,9297978754048064987190),(1594,9298194926832661831741),(1595,38388006850631808615448607),(1596,1080994217999245484),(1597,140754468438173),(1598,113945944534685604750417968),(1599,131956026753228),(1600,11363464594522804396052),(1601,126035128867289459990429732),(1603,1153045213557817503),(1604,206716307046501),(1605,21103989431939094691250178431488901150),(1606,1787965339640979460),(1607,269902968640626434001976442908),(1608,2576175539736601690325922993635408),(1609,4612235516959246426141),(1610,13134545706772720951337),(1611,11806425149670160670752),(1612,172881887584468717800025651669693069017118),(1613,1823994134915096582),(1614,38387674912839417496821815),(1615,1026918033095172228),(1616,1117018059497611305),(1617,131956228079773),(1621,309519165960660268824102510624),(1622,1153060609002873052),(1623,108202698242201285109932073),(1624,108202698242202934377373737),(1626,11806488226453558583313),(1627,936862535100989575),(1630,2072781),(1631,11437553313092724973609),(1632,1076487869727113412),(1633,132506722082952),(1635,38387453520386983515840553),(1637,7674638256169058181253),(1639,7637744768020833730696),(1640,6383334645262242160775),(1641,108203546837467972772839462),(1642,1396149973036711967),(1643,1441220604597878813),(1644,115758115495227372037423126),(1646,2576128490155799620174094440783916),(1648,14020097521898996146236),(1649,14020088509750529458235),(1650,14020088509750529450013),(1651,1720444885033402462),(1652,940872213290279993158796943420),(1653,1720444884831576111),(1654,250083535267882063511752540180),(1655,38387896273750158593155101),(1656,108203030288100962368938063),(1658,20771337599837721755952508793843449885),(1659,1153054011127603376),(1660,933438225492970886117168898080),(1661,9408961005855582716061),(1662,63140905975322333611988508737368604701),(1663,124826276857169123924820030),(1664,107598678076773038438522948),(1665,2150170653798176453410861072367660),(1666,210015244607582),(1667,1720444882952659003),(1668,10537312308),(1669,11806488233050628382752),(1670,13577312602188096593959),(1671,11806479192865621934111),(1673,623990695655802048083953106999),(1674,126034501659974902867107860),(1675,10920940921525859852293),(1676,10367538570177045381128),(1677,107603142224867673034735684),(1678,1720444884026376251),(1680,11363739317949035880468),(1681,136901614182452),(1682,38388007008281436214435871),(1683,119860593524822),(1684,1724914395572043808),(1686,15237582613718174720022),(1687,2576175538829833561149505236582446),(1688,4279937393164946939933),(1689,1139547059999326328),(1690,139104328851662),(1691,14093884491596093440062),(1692,13208332683068297371689),(1694,1117025213370474616),(1695,314474553190408538990576066592),(1697,1616826354777866278),(1699,1720444885033271343),(1702,1085495066833854599),(1703,255035295425001063863829135382),(1706,13577600837514064396392),(1707,314470925933374879933646839830),(1708,4686036011203080978492),(1709,4868352777064012446959420474491016),(1710,314474553079768621790184005663),(1711,72845455265533977341075596),(1712,123709689569415),(1713,37783101313557161721536541),(1714,16710811702),(1716,14130714927699797540944),(1718,1876188),(1719,13208422760010325221414),(1720,1035925232349929606),(1721,15385156583353502965820),(1722,9445818463007429894320),(1723,314473646274732458521425010729),(1724,1121528813467713696),(1725,1802373),(1726,4612194980714980483113),(1727,139104932995256),(1728,37783433354932895636430868),(1729,1441187618913443871),(1730,7261830578286269596025549368918022),(1731,262474421489161483201370275844),(1732,14765236357),(1734,1139543211977195740),(1736,1013431976714281105),(1737,15369732244),(1738,1085491219013312672),(1739,9445881516150522241214),(1740,1396180210076278806),(1741,1143976435209003075),(1742,1876116),(1743,228706539700328),(1744,420610109544301462175157514935315024281644),(1746,1400689311288639550),(1747,1605725),(1748,1396185707164639263),(1749,14130777965446639697951),(1750,991299),(1751,38387859407305049750503455),(1752,1117016417478754424),(1753,2576128491667288936085707345477676),(1754,129757943210148),(1755,15101100189),(1756,140204712927451),(1757,11806488200064943972400),(1758,14130777986341253455932),(1759,38388006967746293205286972),(1760,2924853),(1763,6789194545579406041221),(1766,19647332235249081641074710),(1767,5152356030023180206816579912515638),(1769,14093884498192558989367),(1770,7637744768021773295752),(1771,16710942774),(1772,10957861432924002074662),(1773,36876517584271886373928979),(1774,13208337187768711503919),(1777,13221265494),(1778,309521584107501446457467330589),(1779,11437553318590417354774),(1780,11437553318590417379350),(1781,11437553330685716389941),(1783,1026913079789002789),(1784,8892402627796626940069),(1785,38387564200851427920691238),(1786,1085495066699636872),(1787,262460819745340580137078677510),(1788,14093884489945752133694),(1789,16711139430),(1790,1008926177124515936),(1791,8301967182756440096913),(1792,13208364209916566986790),(1793,1022632168259496368033604354070),(1795,4686022490505305563183),(1796,262472305979671133941301526556),(1797,111225344864161882050388047),(1798,113945944521174806136946767),(1801,11474167580812160262173),(1802,19647258425752038611853334),(1803,120960239321221),(1805,1396163717401862197),(1807,1153045214430224529),(1809,114852565098911131977130029),(1810,1139540461318799509),(1811,11474343214599618478088),(1812,11437445230550093045801),(1813,14093884498193834369086),(1814,262460819671553603842240454660),(1815,10920981455571303825425),(1816,519972560685230346670207241320874834755615),(1817,1153058409979617464),(1818,89464347894028006462652423),(1819,756683909819277361),(1820,14020088509751603200059),(1821,309519165997544756919495245870),(1822,140754200338616),(1824,89464348038150891925479432),(1826,93091014645392451370721300),(1827,11363649248705133256724),(1832,11363487112520941248532),(1833,14093884491595489198127),(1835,85767678763029),(1836,71635976111166526131118240),(1839,7010591510957521100935),(1840,111225344855152482161532969),(1841,14905446628856175190060),(1844,123709957578897),(1848,9445818464106471358633),(1849,981897982156013608),(1850,1135044011403026636),(1851,14020088505352482988085),(1852,114859316620751259287593005),(1853,62870046294216368882516103),(1856,107598678058758090038738980),(1857,9445818463006959730857),(1858,72844643581776435227148424),(1859,1013398437381013534),(1861,68010268698575905854128144),(1862,860288145685758111),(1863,11363649248705133297709),(1864,11806425149670295044143),(1865,7010591510957722427527),(1866,14093884496544566591535),(1867,6789226074075533926550),(1870,115464222261428487545389103),(1871,111225861386506744799698991),(1872,38388006967746293205286953),(1873,9150409306713055330424),(1874,9150598490336890331256),(1876,9150598493085333971064),(1877,77380144848943670346776751),(1881,1035937327917416615),(1882,12885893184),(1883,14093884498193834295375),(1884,1873531533537984534),(1885,1139547611097137321),(1886,1720444884026376243),(1888,108203030288100962167349295),(1890,172884213794315999365151217887529065201710),(1891,14093884496541143916583),(1892,13577312604388730724400),(1893,9408956494009484279928),(1895,21103644529454774388236772759101038598),(1896,314473646274736963223181254703),(1897,126036604642849102045700197),(1898,1035927981732978822),(1899,178125984538633),(1900,136351723798648),(1904,633893310308972276956525748278),(1905,1153054011261837488),(1906,1720444884026351671),(1907,67103463518288104782012558),(1908,1071984270166843558),(1910,2576153250165031468994611160285204),(1911,38386863053417298511839264),(1912,15237582629113283747895),(1913,9445818456959310487711),(1914,1153045214430617759),(1915,2150098845719558045365482201071620),(1917,314470925933343354736255344681),(1919,80273342496865),(1920,314471831225602389870454898708),(1921,1693422187489140777),(1924,9445872500154771832991),(1925,1135044011403026657),(1926,115457101755155196991250463),(1927,14765236371),(1928,1029997548557217048855180664870),(1931,1116971880478482441),(1932,51177428023221085793878941840464576518),(1933,549917408791691628220373091261464644419604),(1934,136354944974902),(1935,16980336836),(1936,8560118009301034123409),(1937,16979828883),(1938,38388007003782237519675484),(1939,408555275982403930960687833136),(1940,8195039304452853096163089016373292),(1941,1116972980930379873),(1942,224305472905220),(1943,8117414157133615865989),(1944,72846562295392469364818062),(1945,123157584216160),(1946,136354475212887),(1947,11363716799951167463444),(1948,1044958821762605192),(1950,1144019320927789214),(1952,136904499298358),(1953,1607818055877165076),(1954,8892267488467496304775),(1956,1080987620258488526),(1958,5192925800084979504324550166323361),(1959,1153045214564942031),(1960,113945944534689999508381741),(1962,1139536614907396302),(1964,107603142224867123278454820),(1965,547232369144430752099806093448),(1966,1008892084880941089),(1967,7220825055145248243908484553678899),(1968,15369314468),(1969,13208337187766362595375),(1970,127557309071495),(1972,124826276857168574034927678),(1973,132505782591621),(1974,13208949690512576405571),(1975,111225344864161882050142253),(1977,277330607474187983474303238160),(1978,9371765736939972976680),(1979,881448370804924729788666880045),(1985,1013430326641557663),(1987,14020097521898996146268),(1988,111225787599531549271654441),(1989,105563720646689),(1990,314474553190408538988696821789),(1991,38388007003775639509983263),(1992,38388006967746293205090369),(1994,20771337599841348607198328976205774877),(1997,17046683745),(1999,21103786617748996635683662992473661471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbdc1948cbf1225 0x395c1a48de28e33 0xd041f28baf05ee 0x1772489c3451302) (w 0x334a642c1d90c46 0xc3422a86c10bfa 0x1b8c504820f190a 0x2ebc17b8349140e)) (q (w 0xd144c0834107ca 0x8da642c7f110ea 0x32962fe866d1bb2 0x1b0465283cf141d) (w 0x83c0ef8067061a 0x281c18786e31412 0xf945d782f70692 0xf3e1a289810682))) (q (q (w 0x282c1b18c850e31 0x1b8c504820f13c6 0xf945d7830f06ea 0xf3c1a289810682) (w 0x23347728718990b 0x17a443c88751722 0x19b4642830b0d82 0xf3c61b8a0f0bfa)) (q (w 0x281c2f08913061e 0x242472b83750692 0xd0417b89e31416 0x26041f28baf041e) (w 0x1d343718a09068a 0xe543a68c7a86eb 0xd045858e56879f 0x19c38c45e18e9a)))) (q (q (q (w 0x244e11a8237057a 0x109c2f080bb1bc5 0xf945d7834105ee 0x1b8c50483451302) (w 0x17861dc8a768177 0xc2c61bc35b1909 0x17f433685e90d82 0x395c1ba8cad141e)) (q (w 0x21d450383cf1212 0x1fb43f8850115f6 0x2ebc107834105ee 0x28241a2898107ca) (w 0xc3c05d874d0dc6 0x395c61b830686eb 0x29dc05d83cf1212 0x3e41878b690772))) (q (q (w 0xca408189e31416 0x83c1a082f706ea 0x1b8c50483451302 0x244a05dc3e5175e) (w 0x1f943e084550bfa 0x3e40818a770176 0xdd45b483290772 0xbdc4f18a0b061e)) (q (w 0xf945d7820f0682 0x1b8c50483451302 0x1fec1dc830e8177 0x8dc15e82b300ce) (w 0x282c22a85fd046a 0x2da43f287c113c6 0x1f7c537832901f2 0x2604107834105ee))))) (q (q (q (q (w 0x2ebc3718a09068a 0x1784187437587ca 0xdd450589e316d2 0x29bc19480f90206) (w 0x260410782f70fbe 0x2ebc3718a09068a 0x1fea1bac34107ca 0x17841dc830d01c2)) (q (w 0x83c17b8b69197e 0x2f6a1e7c10301f2 0xbdc21985070aca 0x2ec1f28baf0682) (w 0x140622a869d06ea 0xc3a2b2c0e10cfd 0x8dc3dd8a6f079e 0x83c4f18a0b023a))) (q (q (w 0x282422a85fd11f2 0xc341a289810dc6 0xdd405d8a130dba 0xf945d7834105ee) (w 0x15c42808a06823b 0xd043718a09023a 0xd144c083e5175e 0x9f41d18412823b)) (q (w 0x107c3338b991252 0x1be4531866d0932 0x1bd418785dd0bb6 0x4740ec8def0de6) (w 0x242422a869d0bfa 0x2ec5098375151e 0x2ebc17b8981041e 0x28241f28341068a)))) (q (q (q (w 0x396433340bb8dc6 0x17742ed8499083e 0x24a41d181b90c46 0x1be453189091732) (w 0xbdc05d8705151e 0x8b46f781d9041e 0xc3c33685fd0d3a 0x1c6208ec6e31412)) (q (w 0x77c0ed8b690772 0xe5472b830a8373 0xe8c5cc41db86b6 0x282433685fd041e) (w 0x3554207427d8dc6 0x76c38e864104fa 0x22442f486c10d8e 0x1d340dc87f110ea))) (q (q (w 0xc3c336811d1426 0xbdc05d89e31416 0x1b8c50485fd041e 0x283c3ab8e32823b) (w 0x8b405d8def023a 0x30a45d48ca4823b 0xc34494835b0d82 0x19b472b88e1060e)) (q (w 0xbdc4aa830f1616 0x11543718a09041e 0x2ec2e98a050e9a 0x2d543b341db823a) (w 0x381c3f887cb0f82 0x1d0450a86f90e32 0x282410789e31416 0xe8c5c5427d8dc6)))))) (q (q (q (q (q (w 0x1be45318b991252 0x36c13e830f0cda 0xc24186890906b6 0x2a3c47c89a70aca) (w 0x17f40ed8a130dba 0x2824107811d08aa 0x47617b80bb0dc6 0x159c0b28e75140d)) (q (w 0x28244f18a0b0a6e 0x1c1434e830f0dc6 0x29ac2cf884083b7 0x190c2fa85bf02ca) (w 0x141c2138433140e 0x19b44f18a0b03b6 0xc3c36e86e31412 0x9f671e8a0683b7))) (q (q (w 0x1d6450981db1409 0x2ec4aa893d0e9a 0x1be4595437588aa 0x1d645098a05072b) (w 0x310413e43cf8e9a 0x282453189290382 0x115418780bb0dc6 0x104c2e98a128827)) (q (w 0x19c3fd44138176 0x8d411b80f9057a 0xa5c0dc83291dca 0x29bc5878a830f82) (w 0x4742fe87df0fca 0xbdc4f18a0b041e 0x1b8c50484550cda 0x2ec557411d861e)))) (q (q (q (w 0xbdc1ba8909079e 0x2384494811d1302 0x11543718a090cda 0x1d64209411d861e) (w 0x254208ec11d140a 0x34c44848cbd0ad2 0xebc34e85c30dbe 0x9046358d348373)) (q (w 0x10cc7b08507107a 0xadc3c642358c46 0x8d437b42978426 0x284c50386230d3a) (w 0x1fc471442358192 0x188c11a8981041a 0x284c0dc83af140e 0x3b943fd41b98192))) (q (q (w 0x71460d878a841b 0x281a11ac7470cbe 0x1a742f986010bae 0xd3c6758b1086eb) (w 0xd4c70686a71482 0x22b444888a714ea 0x22945418ce7152e 0x1be436a86ef1786)) (q (w 0xeec1e1847a869f 0xf0e2be85831546 0x241a1e7c6d91845 0x32aa209c0790c36) (w 0x3194010441f86e6 0x11ec6328a5488f7 0x1bc5b989fa88f7 0x56406f8a888933))))) (q (q (q (q (w 0x1f605e827b00fa 0x116a280cc97131d 0x104c2608a39048a 0x245c5178a4f00fa) (w 0x1f427788f080fb 0x20243d288690a02 0x36c428688c3117a 0x1b6c4f785b50a6e)) (q (w 0xdcc5278a2f0c86 0x1f64ee8917034e 0xdcc440880109dd 0x235a122c9dd122e) (w 0x117c51c84490072 0x23c412285f30bea 0x36c4284403993de 0x170e2f989070827))) (q (q (w 0x360c2ebc6e91389 0x28bc2e188811002 0x29122e1c9dd06e6 0x22fc28685410a76) (w 0x190c36d861d10d6 0x128c4bf81a706e6 0x24dc2e18a390826 0x290c03e8039037e)) (q (w 0x27bc7658a4f13f2 0x277448b8d9d145e 0x2204400403988f6 0x1e462e85011942) (w 0x2be203eca2f0162 0x1c2c29b86cb151e 0x200457d8a750a1a 0x1dc03889fb09de)))) (q (q (q (w 0x23c41228ca1131e 0x28bc32186db00fa 0x277448b81a706e6 0xe426e841280fb) (w 0x11ec5278d9d00fa 0x1ddc0cc40399056 0x2f4c0ad83bd0fce 0x390203ec37901be)) (q (w 0x1f144c782c700d2 0x187403e886d17ae 0x271450884270bea 0x1b9c374850b1472) (w 0x16ec29b81c711e2 0x128c26e8f4f07ae 0x14cc48b89370826 0x190c01c87470cbe))) (q (q (w 0x293c7658a2f0db6 0x11ec0ea8a4313f2 0x200201ccd9d13de 0x80a03ecc970ee6) (w 0x1b8401c41999b82 0x91626e8f488073 0x250a209c3ad07e1 0xdb40d782c90faa)) (q (w 0x13be5658bac88f7 0x70c14e82a30185 0x11340bc429d952a 0xa8e621860d08b2) (w 0x1164230805102f1 0x19046b140519886 0xc4c29b89170bbe 0x142c6b689dd1a12))))))) (q (q (q (q (q (q (w 0x189c4c78331149a 0x1a744a7824500a2 0x5e64b686dd0866 0x41c1078e270651) (w 0x40409545018d8a 0xf7c3c980d7126e 0xfc452b88030072 0x7ec4ee81af1646)) (q (w 0x14044e281790746 0x17cc1518a391422 0x144313898f058e 0x10cc34e894f048a) (w 0x142a0bcc96d0dba 0xf7e62189fb01e2 0x14061bb81e50285 0x3272299c51f1421))) (q (q (w 0x11a43fd85030cee 0x1c34674864f0a72 0x140e2df86f90e16 0x2ee20b8cd8902e1) (w 0xeb469845c3841e 0x2bec53a88ae8bbf 0x177c2eb45e18dba 0x177e37c8a570dba)) (q (w 0x109c527861d145d 0x28e42838bfd1ada 0x177c49b85930dce 0x1be436e8a571442) (w 0x14fc29b87e510d6 0x2a3c3f488c30a1a 0x283a2efc36b0d96 0x17dc3008a091382)))) (q (q (q (w 0x28542908d6d140e 0x177c3778521140a 0x2f8c15788a70dba 0x1be406f85e11002) (w 0x230c286853f0a6e 0xdac3658a8f0fd2 0x124621a84908a1b 0x177e52b8b5b126d)) (q (w 0x18763778773114d 0x2a3a333c0df06f2 0x19fe17b8da90e76 0x1b0617e86f91c61) (w 0x1bd63ad82eb1d05 0x2cf214dc29b13b5 0x14ec64c47198e86 0x9b61368f768e3b))) (q (q (w 0x2e6c67280271c59 0x1cee3218a751906 0xd6c3a0c5371a7d 0x38e0a780e28f1b) (w 0x28144db80ab1d69 0xecc1df85211426 0x20ae07c82188fab 0x20f617b836b1b99)) (q (w 0xebc6e686cb19dd 0x2604317822e9083 0x148c02f82311422 0xcac09582af040e) (w 0x20245c8879905e2 0x3892117c1b301ae 0x344c22e8ebb18f2 0x7d40f7831500b6))))) (q (q (q (q (w 0x18bc0388251049e 0x3c407488571a46 0x283c0378df48463 0xb14311843311ca) (w 0x8c44c08be50586 0x284407480f110ae 0xabc2cd83e50a46 0xebc48481b3107a)) (q (w 0xc563a48abe8463 0x284c1078a0f1302 0x1b2c59d8a0914f2 0x28441938d990dc6) (w 0x2f643ff852314de 0x8bc468823107e2 0x6cc1d78909107a 0x76c3a68a12845f))) (q (q (w 0x28141a28455155e 0x76e37289b70062 0x1fec6ce8e8f140d 0x1afc06a80d701c2) (w 0x282c3368a79141a 0x3e459f821313c6 0x1b8c50482f71b9a 0x2bec3ff8a8314de)) (q (w 0x8c61d783ed1002 0x97c65682051d09 0x283c3a4838904ae 0x6cc59f82070462) (w 0x16bc42b8a1500e2 0x255479186e10ad2 0x273c17b8031140a 0x76e37289b703b6)))) (q (q (q (w 0x29d41f085031425 0x3e407081db14de 0x1ffc40082150426 0x37345bd89091302) (w 0x2e2419283ed167e 0x28244f18a0b0366 0x1b7c1d782f70dc6 0x76e3708a15140e)) (q (w 0x142c01b828303fd 0x284a12fc5dd0bb2 0xe261b6836b17de 0x1182281c3af1145) (w 0x283a2d7c61f1ed6 0x36f471548818cda 0x1b2c0de8d6e9147 0x35ba0dec3af1732))) (q (q (w 0x19b43f88b9910ea 0x2e62457c3af16da 0x2842470c20f075e 0x52450748f98dc2) (w 0x17fc5464907939e 0x7bc1c149139302 0xcfc2af8735081e 0x3a021c1c2eb0e8a)) (q (w 0x1b5c2e68ad70bde 0x2122f7c5bf0bee 0x12c405a80b3034a 0xb2c2cb846310b2) (w 0xf843ed87811036 0x215c063876b0ece 0x1dc03c807111ca 0x7940f4824b00be)))))) (q (q (q (q (q (w 0x18b41c185ef03b2 0xf541038213042a 0x1e1c4338b0f12be 0x22c445388a50fd2) (w 0x1b5c2fb85bf0dde 0x8b44db89e312aa 0x1a2433589cf05d6 0x21650786811412)) (q (w 0x148c21989a11409 0x1d143408085140e 0x2812042ca0f139e 0xbac04285231ce2) (w 0x21650789cf0e8a 0x27bc02f819716f9 0x1e2c22d89290956 0x1704399843d0b26))) (q (q (w 0x2e443cc8b0f07b2 0x242445888a5084e 0x8d4644820f0ec2 0x184c5028a071412) (w 0x17cc32085230c3e 0x26dc3a286bb0d72 0x13cc50240b39302 0xa7c50242358a46)) (q (w 0x1b542918a071426 0x1f0445686ef1912 0x1b9c4898a090a9e 0xb2e4c089b70e8a) (w 0x1b54503829f1425 0x1e2a14fc6ef1912 0x2fa44cb8a0719ee 0x22945c88b0f07b2)))) (q (q (q (w 0x2824489829f1162 0x281405986e70cd6 0x26dc3a28523046a 0x273c04282cb1302) (w 0x29c2a84085941e 0x21647c8085139e 0xe7c643813b1a4d 0x125450940b38382)) (q (w 0xf04592816d1bde 0x395c05989290956 0x148c50287231212 0x283c4aa84551422) (w 0x70408c40b3936e 0xa7e1c489ce8233 0x2f62165c6cb0e15 0x10ea086c20f021a))) (q (q (w 0x11d21c1c56d0cae 0x14cc51043d98a46 0x2abc24ac3d90877 0x2acc5a586af0482) (w 0x1ec21984f30c3e 0x116427b8d9d005a 0x12c630f843308ba 0x24a22a7c55b08e9)) (q (w 0xfb41d180f70326 0x268207bc9e31416 0x3dc4e781938eb6 0x4ac0ac808100fe) (w 0x367406880cf034a 0x124403c842511ca 0x229c37785ff1302 0x28243cb87771002))))) (q (q (q (q (w 0x12f42608bc10ee6 0x284c69383791542 0x10cc0ab8e571212 0x253c27986d90c3e) (w 0x1ea067c8bb00be 0x16ec0e38d9d005a 0x13cc21981670326 0x1aea068c75b1176)) (q (w 0x33a05cc5bb0172 0x148c2a785370a42 0x33e25883d90ab2 0x7fa07bc02d1b39) (w 0x190473b4193847e 0x8fc3f486b71186 0x37c44ee81ff0406 0x3dc5e884bf01a2))) (q (q (w 0x10cc25b844f08a6 0x245c25885370c3e 0x3460678a5503b2 0x3442248db11e69) (w 0x3460678a110962 0x12dc6f881930d6d 0xf469e8037097e 0x3c7c6ce86571a66)) (q (w 0x12c430f843301a2 0x10cc2ee80cf1422 0xc412f40cf8c3e 0x1aca068c61f0866) (w 0x3445e886570e92 0x12dc2278453097e 0x10cc25880cf0dc6 0xc0c6ce40cf8c3e)))) (q (q (q (w 0x33e2198507019e 0x34600a84df13f9 0x1ec1208acd1e55 0x2d2c2ec84f70d5e) (w 0x1094431845d08b2 0x15740ab8d9d01ce 0x35b42b3855501a2 0x64e219861f019e)) (q (w 0x15540c980f70b5d 0x33e21980cf1ada 0x3de0678d091b39 0x116428384f30705) (w 0x55c212846d08e6 0x10cc0678c430c3e 0x13ac7b240f781ee 0x10cc07b80d181a2))) (q (q (w 0x3de30f80cf17da 0x26da0c9c5210469 0x10ea11acbb10956 0xc4c3578acd0326) (w 0x36747b28b4b0bb2 0x2fb407b894f08f2 0x10cc0ab80cf1886 0x15ac3ae40cf8c3e)) (q (w 0x3f458a897718fe 0x24dc4a7855d048a 0x67c510891711e2 0x27740d981a7035e) (w 0x36da07bc195019e 0x8fe51081938866 0x65403a80331b39 0x28c067894f048a)))))))) (q (q (q (q (q (q (q (w 0x23c45108d6d1b62 0x245c0cb8937034a 0x2f2c6ce4033847e 0xcc13d806f05d2) (w 0x15646d88ea90146 0x69449b88f11ada 0x91411f8917032e 0x6540678a21129e)) (q (w 0x8fe0738d9c8067 0x4f425e849908b5 0x4f627080a31896 0x8fc09e8ca30a0d) (w 0x654067843302ae 0x24dc0d888f101ee 0xcc0d489170342 0x35b42ae843a8067))) (q (q (w 0x4f61b6807c81ef 0x41c1078d190255 0x145c5948ed88343 0x1f0c54187970256) (w 0x293419841a98f76 0x1bf45ae41b183f6 0x25a41b9841f1002 0x5e40d482390416)) (q (w 0x156c6d88a550946 0x3dc48b89f90a6e 0x6844e281b113ba 0x1442f98a4f058e) (w 0x91421982a31472 0x55c019805f129e 0x14cc5108a11019e 0x13402788f11ada)))) (q (q (q (w 0x3cc62f82e900de 0x33c07b80d7005a 0x145c594402d9b3a 0x1dcc3cb88c90256) (w 0x189c5ab41799782 0x2c06780b100f6 0xb45688ab90022 0x2e2998a210866)) (q (w 0x2c676587470b75 0x71c058817914ad 0x23c462e807d13ba 0x17c0198a4f0016) (w 0x2844067894f048a 0x141c29b80df1572 0x245c5688a5506f2 0x10cc0168c4301ee))) (q (q (w 0x28e2005c5331442 0x2ae4568800b1806 0x33c21985331442 0x36c422583de8017) (w 0x33c4a7824508b6 0x28846b6800b0866 0x82c459402d8a66 0x230c2f687e90422)) (q (w 0x1be43b9870d10e2 0x2c61bc86dd0cda 0xe8c1e98bd31389 0x2c452b87470e66) (w 0x1b741bc807d13ba 0x295425e84bf01be 0x15742ad8db1122e 0x28e44c78d6d0a6e))))) (q (q (q (q (w 0x17cc3068627087a 0x914230845b1422 0x293c2198a21129e 0xcc52189f9019e) (w 0x2e299802d0016 0x365a019c1bf0b69 0x1b640c140b18e86 0x36844618bce81ef)) (q (w 0x5e636e86f90fd2 0x33bc06489c711f9 0xcec4bd86e512f2 0x1b8c4c3866d0df2) (w 0x263a0c1c933131e 0x2a920d4c9330dca 0x24cc4c781fb8eaa 0x1b9449089788483))) (q (q (w 0x138c2dd81bf13d2 0x90429b884f0aba 0x25ec0c1898d0eaa 0x24cc4c789810676) (w 0x30d41b689c68307 0x263c19d897b0306 0x263c21887051266 0x9142d941839266)) (q (w 0x156c249824104bf 0x263c0c180210e96 0x124c12f41839266 0x906499898f0e96) (w 0x16cc41d873f1325 0x261c6c884f5186a 0x264419d897b0dc6 0x38dc63b843084bf)))) (q (q (q (w 0x2634120899104be 0x263c4c0833b12f6 0x6540c1891f1266 0x7ee499898f03f6) (w 0xe4461a84f1135d 0xed41e483ed1c6e 0x260463888d11012 0x263c19d897b1322)) (q (w 0x68c74542419266 0x25bc4c9898d0482 0x16dc3a5873f0eaa 0xcec4bd81fb0b6a) (w 0x60c48f8933131e 0x31c41da8d288347 0x23f461a819b0862 0x68c2ad855d1322))) (q (q (w 0xcec4bd8183123e 0x1c444c08933131e 0x260c12280508307 0x6a44bc851f0486) (w 0x10cc3708f1f1326 0x1b8c4c3893f0c46 0x15bc4c0833b12f6 0x24cc4c7869d0306)) (q (w 0xd1c18885a88347 0x31942a982450b7a 0xcec2e9874b0ab6 0x24cc4c7869d0306) (w 0x263c37287110346 0xc4463241a39266 0x156c1a381a98e3e 0xcec56e89830ba6)))))) (q (q (q (q (q (w 0x263c0d1898d0e92 0x24cc4c786e51266 0x7ee13f8a8a8347 0xdb437089931eea) (w 0x68c4c8833b12f6 0x25e40838933131e 0x3f471b42419302 0x261c4c68c3d093a)) (q (w 0x261456e89830dc6 0x26444c986f91eea 0x263c19d897b0346 0x65456a425f9266) (w 0x8c261812b109e 0x117c2138b1d00be 0x97c31484f308b2 0x1b4428e843d0bca))) (q (q (w 0xcac19382150426 0x2344464878f1722 0x3dd45328d2d0eea 0x25ec4be89891326) (w 0x15bc37189870676 0x263c56e89830306 0x26044bc81071266 0x26444c286db0482)) (q (w 0x3bc4f740238346 0x163c2c5891f1ce6 0x60c4bc80230b26 0x68c56e89831322) (w 0x8e499898f0dca 0x13d460240ef819e 0x32d423e88d9087a 0x25ec4bc8f75020e)))) (q (q (q (w 0x2b744c189810676 0x264c59488d11012 0x24cc4c786e3130e 0x68c4c881830ade) (w 0x263c077898d0dca 0x263c37080231266 0x168c6b640239266 0x60c56e89830046)) (q (w 0x191c1c88bdc81df 0x219c4c685a31b7e 0xcec4b78ce71192 0x8c39f89930eaa) (w 0x60c2b78add1306 0x1b8c4c381a31322 0x2612011c933131e 0x1a9a011c02301de))) (q (q (w 0xda415f830904e2 0x1260248df681df 0x32b20c1c35d1e6d 0xecc72941a38e92) (w 0x97e1348b608483 0x1e2436388150b2d 0x35ba134cd1d0e56 0x29fa138cceb0516)) (q (w 0x1c8213fcb69008a 0x22d2151c6c71a36 0xcec2668a3d0ae2 0x148452b86e30062) (w 0x1d4c50a81070ab6 0xf5c55c88d68613 0x25b45628c691b72 0x17ec4b2433b8dc2))))) (q (q (q (q (w 0x1b9c1ad8e570b92 0x156c5628a99154e 0xcec29083e5010a 0x1d4c57543098612) (w 0xbac738433b8ab6 0xe0c23589508707 0x1d4c2ad8f4f0986 0x3d521c8c55b1ada)) (q (w 0x3d342de43d3929e 0x156c3a98553048a 0x31a4152802e87af 0x3cc38f80170802) (w 0xbac1c184910a12 0x1c8c56a862d0dea 0xe441e983d709e6 0x156c18487250ea6))) (q (q (w 0x15c451c402f8676 0x8d4290803d145e 0x1a7446d84550166 0x156c18487530642) (w 0x2ce01780230676 0x1ef46d48e2f11a9 0x5ae0f0816b0fda 0xf41e08efb144d)) (q (w 0x17cc0b58a07125a 0x385c181807b08be 0x15bc25e81c5038e 0x13740e68ef501ae) (w 0xa6c1eb8c651e9e 0x1c943a983e50166 0x8c19d855b0612 0xbe2ad8d6d005e)))) (q (q (q (w 0x145c3ff86bf1de1 0xebc6e683ed01aa 0xf8479640b385ee 0x173400f864502d7) (w 0x254c4b5401f8b9e 0x2a0c7638b68839b 0x27ea152c3bf14de 0x3a5c54a883f11de)) (q (w 0xc2619a8e9312da 0xc2475180eb13fd 0x33845428c708613 0x2a0c6b78a788677) (w 0x37921c1c66d161e 0x21442a243918daa 0x2ed438643d38fa2 0xbdc06f80f687af))) (q (q (w 0x10061c187ba87bf 0x29ea054c0a90991 0x35bc5b3854b0242 0xe0c47087ff0f76) (w 0x283c2fe82c50cda 0x8b41d786e31412 0x156c188871e8243 0x281c1928b1918ca)) (q (w 0xe0e3a486e31412 0xebc1c1855b0345 0x68e187802f139e 0x35940d180310045) (w 0x1bdc37283468347 0x8b41f287490707 0x33c0b0441f8c52 0x107e20f81a3140a))))))) (q (q (q (q (q (q (w 0xc5620f83150045 0x1d241ad829f0e3d 0x2812212c31507ca 0x1b944db81a303b6) (w 0x1d246568315084a 0x1b8443f8a148863 0x24241838afb1002 0x109421885691cae)) (q (w 0x68c50281d9062a 0x33b2183c6e5136e 0xebc17b83891cae 0x1b8475d8a151a46) (w 0x26dc0d18a050366 0x188450385690dca 0xc5620f8023060e 0x2e8c124821f10ad))) (q (q (w 0x169c6178c1905c2 0x18ac3a489551a46 0x32b41ad81da8713 0x68c50287490e3e) (w 0xc541c486e5136e 0x68e20f8023060e 0x273a0edcd09045d 0x52634e81a30292)) (q (w 0x26da0d1c11d1ac9 0x1332117c02f0156 0x4766b2874d023a 0x26dc1078121061d) (w 0x8c08e89cf0dca 0x4760a486e31412 0x35a43954121957e 0xc561d78d64860f)))) (q (q (q (w 0x285469181db0631 0x1b843a58a051aca 0x4843a689cf023a 0x22344418ae483b7) (w 0x18e460b8867057e 0x34742b086bf0d6a 0x16fc336872b1626 0x2b9c17443898bea)) (q (w 0x81c21e8dc706de 0x314c4b582af11ca 0x20244398b67196a 0x6cc33688d11196) (w 0xc5a1b7ca0f0bea 0xc5a20fcd2303ea 0x1b2c14b838903b2 0x278c505836f0e56))) (q (q (w 0xc540d98d230cda 0xc6450786e31412 0x3d411a841f140e 0x5246b2832103b6) (w 0x47469186e1142a 0x1d2c502874d139e 0x2c041c440f58242 0x281c6b283af18ae)) (q (w 0x278c50581d903ea 0x273c50a86e31412 0x2424144835b140a 0xa2631285da83b7) (w 0x315c3ff83431009 0x17d42df866d075e 0xc541448a06862b 0x1b8c50489e31416))))) (q (q (q (q (w 0x2b6c1cd890903b6 0x3d41ad871512aa 0x1d344e7874b140a 0x4743708a150242) (w 0x3d66b28149141e 0x6e46b241a38346 0x23920dcc6e31412 0x2d9c0da82af1e42)) (q (w 0x9a20dac3af0366 0x1afc587889501de 0x2a0c57d84c70ac2 0x6d43ff88011012) (w 0x19b450588af040e 0x6cc17b8297075e 0x10cc14f850681df 0x17d450381b30462))) (q (q (w 0x18bc0188a0501de 0x285407a81a3139e 0x1b8c504811d0dc2 0x6e43798149141e) (w 0x285407a81a3139e 0x35940a48a0f0dc2 0x3d666c872c81df 0x1cdc08ec78b17f9)) (q (w 0x3a3c1c341498ab6 0xa547388b8505c2 0x2e9c39780450cd6 0x2a0c6968afb1a0e) (w 0x200430285f708ae 0xfb44cd8eef0ffe 0x1bb44aa8a0b06b6 0x8bc4e783af0e9e)))) (q (q (q (w 0x15bc38f8a070dae 0x156c56a8aa5032a 0x26dc0a48a150e9e 0x9440114045819e) (w 0x68e1c6831e8293 0x105a0dac1f50045 0x2f620dcc75b05b2 0x1b2c5b141db8412)) (q (w 0xfb46e688010d8a 0x17f410787f483eb 0x9460058a2e8463 0x2bec53a83d702b5) (w 0x93401142898dba 0xa7e5938022849b 0x1fb216cc6fb0fa5 0x33c50b42e18512))) (q (q (w 0xd0e2598b86862b 0xdbe3658ba7098e 0x322a1c3c7d51d29 0x369453f4389890a) (w 0x6cc0cf892a8737 0x107e0d98f5c87af 0x39ea212c5211211 0x62400a815d09e2)) (q (w 0x32c197804f1bfe 0x6cc473415d8136 0x271c0d984748863 0x10ec0d98f328877) (w 0x28427a802a88a7 0x21c46380bc8057 0x3a9418480eb15be 0x28437280cb1d46)))))) (q (q (q (q (q (w 0x2c644b640a187ba 0x2860508b7503aa 0x1b9405ec19f126d 0x10ec0ca84530142) (w 0x6bc37288f08143 0x28621d80a103ab 0x39ea0eac43b03a9 0x1df45408ea90116)) (q (w 0x25b404d82e71d1a 0x22c46b445789f2 0xc240eb80cb1abe 0x13e437583311bfe) (w 0x20fc4fd446b88ae 0xf747468a9514c2 0x25b422b846b08db 0x11ae4b6846c88af))) (q (q (w 0x35c43f0802b13f5 0x1bac198830903ae 0xae22b80e508d6 0x2a040ae829d0631) (w 0x327c18b40e58662 0x2a541cb8cd1177a 0x3a9407283dd1d1a 0xac004809b03fa)) (q (w 0x67c372893712da 0x10ec22980a103aa 0x69c48b402b832a 0x2840d384248143) (w 0xae01580e58dca 0x28ba072c9c701c9 0x293c52a8a391d42 0x11d4510415d94ae)))) (q (q (q (w 0x394015833703ab 0x147c495402b8366 0x148449b83370ba6 0x26da072c9391252) (w 0x148442b41d78a42 0x1aec15788fa83fb 0x1cac2b7866b1af2 0x2e443ff88d11ba6)) (q (w 0x1be41d7832b14de 0x252c10786e11096 0x1d5422a862910c2 0x13cc0fe896d0dc6) (w 0x13ec1748857020e 0x217a14ec4230046 0x108a184c0ab005e 0xa7442f415782ae))) (q (q (w 0x1bd422a89fb014e 0xc2442381570cd2 0x108c12c84fb05d2 0x17544a34157885a) (w 0x9662118857053a 0x215c12c80310741 0xc41c181a884b3 0x156c4b68b190c52)) (q (w 0x9644b8874f0a42 0x108c0ab885705d2 0xc477f88628063 0x55e28f88628063) (w 0x9120d4c62d0045 0x6bc218424589e6 0xa762fa8cf084b3 0x1042184c63b189d))))) (q (q (q (q (w 0x6dc1aa4383838a 0x42627c8108836f 0x3c2a1aac1bf1629 0x1b6c7114397819e) (w 0x10462fe86708743 0x104a12ec63704b9 0x19e47684413833e 0x10c636b8bc48847)) (q (w 0xb5a20dc41b0e05 0x70c58342a7854e 0xb7e36f82de85af 0x9c20cdc19b079d) (w 0x19d46974271851e 0xf3e1b685e0851f 0x7221dc6f91a49 0x1be474e401d8bf2))) (q (q (w 0x9be36d826e88a7 0xe205cc4f90171 0x1afc15144578dda 0x11ae36e86588547) (w 0x3e7a236c2f70e1d 0x224c58f44738cda 0x11f6315802288f3 0x8a16ec2dd0045)) (q (w 0xb4401141ef83de 0xbae175802285a3 0x8a248c62f0045 0x189c01144938c1e) (w 0x12ae30d80228933 0x8a19ec33d0045 0xce40114345868a 0xcfe19f80228673)))) (q (q (q (w 0x8a176c2ed0045 0x1e401142d585aa 0x1ce039802280f3 0x8a036c06d0045) (w 0x7cc011407180e2 0xcd619a802283e7 0x8a10ec21d0045 0x894011421f843e)) (q (w 0x88e1118022844b 0x8a0fbc1f70045 0x884011407780ee 0x12c669180228443) (w 0x8a124c2490045 0x92c011424f849e 0x80611682008047 0xd2a0ffc22d03fd))) (q (q (w 0x8b4318424b845a 0x1ee116807a8697 0xd1a1a6c22d0699 0x1b7425c422d845a) (w 0x12e668287fc868f 0x7fa25ec6db0e75 0x7fe2ec85dd0506 0x142a25fc2eb049d)) (q (w 0xc46db803101e6 0xcce199868a81e7 0x3ce42b80f302ad 0x116403d81670171) (w 0x13cc25884611982 0x3cc01886291632 0x218c17487550dc6 0xc642b89fb0a3e))))))))) (q (q (q (q (q (q (q (q (w 0xdba03dcceb1ee5 0xc9c19582fd052a 0x3ce0fe80308173 0xebc26383a10171) (w 0xce425f40b98df2 0x290c22a89d682af 0xdbe19f840e83fb 0x12fe467887714e5)) (q (w 0x177a260c0470255 0x141a266ca5506da 0x30221cc5590872 0x68a060c0c50096) (w 0x190c23c41a39a12 0x2f0c50583c288f3 0x29d4336895d1652 0x1bbc4528a83114e))) (q (q (w 0xebc19243c38df2 0x345c0b542cf859e 0xbec186416b8c0a 0x27b46fe44dd81b6) (w 0x367a271cd09166a 0x181436b836d163e 0x11e44538f0289d7 0xeb45c944fb8c0a)) (q (w 0x151603182388a17 0x11d42a5c6e11441 0x155637289b88aa3 0x17c22b0c6d90c39) (w 0x2eda2b5c44d044a 0x15c20fbc49303ee 0x77455a4493820e 0x2ccc6b18e390df6)))) (q (q (q (w 0x17f436d8643012e 0x22444008a75058a 0xdcc0d38c97100a 0x305c1598cfc812f) (w 0x34240ec857f1216 0xd6c5d08317140a 0x279c750863f19c2 0x1b1433683411436)) (q (w 0x2c3c606456d8c86 0x2e5c1578865049e 0xc40ec8071182e 0x1b3c3628ae7062e) (w 0xc8c45145a78bea 0x2a242d3835b1592 0x1bb424886e51372 0x190c2a88a250cda))) (q (q (w 0xd042a88a250ada 0x188c0e980508adb 0x15b450b85a78866 0x15b6382869d12b2) (w 0x73446485131049 0x16fc36d86f91652 0x1b4c43a896a8a27 0x144c2d4c5110a2a)) (q (w 0x285c36d85bf140a 0x169c2a88a250df2 0x1a744ac87050ada 0xaec55d8af08a27) (w 0x1a742898a231526 0x274422a89d10682 0x2a0c75e8cd48a27 0xf0445888a51722))))) (q (q (q (q (w 0x1afc4b18d988adb 0xf0407f856d0dde 0x144e28981d48adb 0x144c50c86e303a9) (w 0x1be42d4889a8a27 0x12441a286f71526 0x115436f85bf0ae2 0x1bda2b8c10705ee)) (q (w 0x7fc5ab83451522 0x141c2ec80370936 0x10cc3118d9d0bba 0x1b944dc8571142e) (w 0x144c2a88a251436 0x115434e86e31432 0x274450285211442 0x29d454180b8806f))) (q (q (w 0x22c445388a51722 0x81c157824e8173 0xfc47b487fe8937 0x15c61628d4e8a27) (w 0x17d4289849b18a5 0xd6c18b81b5142e 0x1d7c5e3890b1082 0x15c425884910dee)) (q (w 0x19b453d83af07ca 0x28943718a19143e 0x26e408380370aa2 0x1d7c37b449b8dca) (w 0x15c62588491178e 0x17f41078d6f11c1 0x29ec24d841f0ae2 0x15445128a1f0cda)))) (q (q (q (w 0xdc3718a1907ca 0x126e37289b9020e 0x30c18e820105d9 0x28c21a8a9505ce) (w 0x138c684846117e2 0xf5c12c841f09ee 0x18a401b8959032a 0x242a173c49b019e)) (q (w 0x13dc27188e70356 0x32bc21e845f09be 0x1fc453788750ffe 0xebc10785f90656) (w 0x41c01b8551144a 0x16fc31486e51372 0x281424d80cf142e 0x301a0d5c6e31432))) (q (q (w 0xf5e2a0853b0c9e 0xdcc6778b411702 0x137e36d86f9075e 0xc6429b835b0d29) (w 0x137c4858d09173e 0x2b343a48a23177e 0x285c17381ab0962 0x2814083849b019e)) (q (w 0x28943718a1913ce 0xdc37289b90aa2 0x18a46ab8a1e8357 0xb9e3718a190922) (w 0x1caa0d5c1ab03a9 0x148479941d59606 0x13b46fe449b940a 0x169465a844b11ce)))))) (q (q (q (q (q (w 0x287c25b845d08c2 0x1b8c06786230866 0x29bc3ff85211442 0x289424d89b91bd6) (w 0x6ac50280370aa2 0x2fc140820489c7 0xbb402b805b0046 0x15e00484f71a9a)) (q (w 0x20f41ad8c7b1215 0x2a2c511874907da 0x29bc3ff8107075e 0x285c28c8a1f1bd6) (w 0xdc24d89b909c6 0x1b8c50c8551144a 0x6ac50285211442 0x332c7918862840b))) (q (q (w 0x13dc17680571446 0x49c12c841f173a 0xb9c50f8205032a 0x138c50b8519064a) (w 0x37ac08387ed15f6 0x286424d89b9075e 0x28142908a210dc6 0xdc0d58551144a)) (q (w 0x35408f8dcc80af 0x8e20d5c2f7075e 0x81616285fd0802 0x81450b80cf143d) (w 0x26e41d7820f064a 0x17c2a88a250936 0x1b8c50c803700ae 0xb9e50285211442)))) (q (q (q (w 0x315c095844306bd 0x242c20f8caf0cf2 0x2bd42df85f9198e 0x1ffc0678749142e) (w 0x29bc50f88750f2e 0xcac10287f10fe6 0x26e41d78107041e 0x279c51182e70dca)) (q (w 0x17c2a88a251436 0x1b8c50c803700ae 0xb9e50285211442 0x14542df85f90bd5) (w 0x23440678dd3142e 0x1fc45c88a1f10ea 0x41c107832b040a 0x289402b805f075e))) (q (q (w 0x1b8c50c80370aa2 0xb9c50285211442 0x28142908a210aaa 0x81403c8056840b) (w 0xc643c68f0e85cf 0x12c4485801b10c6 0x2a2c26f807100ee 0x14840838bbf1442)) (q (w 0x281402b89e704b2 0x154451282e7040a 0x2aaa00dc6db006e 0x6e502801b0a42) (w 0x288454580cf0b4d 0x256412c8521020e 0x15445128a05006e 0x6c50b870505ce))))) (q (q (q (q (w 0x2be438b86f68037 0x242c41e84b115ce 0x1dc24888631e46 0x288412c810700e2) (w 0xebc00d8a230a42 0x28945028057006e 0x6e17382050aa2 0x6e00d849b1371)) (q (w 0x15e0a48ed50499 0x2d1a0bcc66d02f1 0x8161598f89052a 0x2d0a12cc3651e6d) (w 0x340a0efc06703be 0x1cac1ea8ce71bba 0xb9e37c85bf180e 0x1b7432781e50b99))) (q (q (w 0xddc3278bff064b 0x8840ab435f8dba 0x5220abc0710352 0x87c027826703de) (w 0x23604684a0809f 0x922133c1c70ca1 0x3c079404f809e 0x4ec007c019002a)) (q (w 0xe7c2c8800e802b 0x10060ee8bf68033 0x16ec2db854d0489 0x163c2c5800e883f) (w 0x2e9224dcc1b083e 0x2ae400744a19722 0x137e05887330b16 0x2dfc00c84c30b31)))) (q (q (q (w 0x130e6ca85bb03e2 0xcd41cc81ef062d 0x22c04f8c7e83df 0x31fa04fc0c10186) (w 0x27e04f84f109ca 0x14e429e87071691 0xc2c7b183c68183 0x16c02b439984b2)) (q (w 0xb441c0405b849a 0x1fea168c1c5082a 0x267c5074325864a 0xf1e11280228703) (w 0xc7220acec909b1 0x1f2a075c0eb1172 0x138e5fb83b7077a 0x338a272c2c50825))) (q (q (w 0x1cc17444ed86ca 0x4c079406d80da 0x2b0a006c017001a 0x7b426e4013991a) (w 0x304c13f8ef6802f 0x2e4465f86d9075e 0x11e023810e80e7 0xdac17b80ff1c29)) (q (w 0x28e42fa8250821f 0xba607f8bc883db 0xffa278ca030efd 0x35454584f101c2) (w 0x6cc36e836d075e 0x13c617b82e887ff 0x13de0f08f431929 0x2fca2a8c20f16d9))))))) (q (q (q (q (q (q (w 0xfb22aac9ad118a 0x4e40aa4571959e 0x27c04380308273 0xc603681c3199e) (w 0xc4062808b001d 0xc603681c31d4a 0x1b652a86dd0999 0x21e1da8aff16b5)) (q (w 0x11f4045c3450ded 0x19b4183409f8eae 0xc1e1bb8c80818b 0x13365878a8305cd) (w 0x192c5e78b790f45 0xbc05589c48b17 0x16962c18ae48b23 0x30722d4c4cb1331))) (q (q (w 0x2cbc0ad45af9d82 0xddc3e545bb8dba 0x1b7469f45c186ca 0x291c0ad45cf86da) (w 0xf322eac37901be 0x341e543cd801a 0x157e006855e8797 0x2b6a297c00d0a5d)) (q (w 0x3457145d9801a 0x17760068b748bb7 0x922efc00d16a5 0x347464025801a) (w 0x17960068b708bc3 0x4622f7c00d1831 0x340284119801a 0x6c600681b080a3)))) (q (q (q (w 0x169a168c00d05a1 0x3402745a7801a 0x360068266809f 0x17520cec0690339) (w 0x109c150426781fe 0xa2408d8eb88543 0x1be42e783af0b76 0x3a08dc36d05ee)) (q (w 0x17d464845f18ab2 0x186e03c8f388c1f 0x40c222461d884e 0x26f41298a3a8207) (w 0x2a3c3f18ce084a7 0x14f44d1462186f2 0x14e637c85730a72 0x73c246848714d5))) (q (q (w 0x164479a41cf8a92 0x15264ee8a1114aa 0x1fa412c858b15c9 0x162e36e81151186) (w 0x162c564828b1239 0x1be470480df06f2 0xa2e2fa86430cda 0x120e243848314d5)) (q (w 0x120c52189f90515 0x19b432185f50b7e 0x732145c6dd14ae 0x162e37c843f0afe) (w 0x23244338f5f1049 0x15e42948a691b7e 0x190c2df858b0516 0x1b74508800b145e))))) (q (q (q (q (w 0x3c72145ca570df2 0x28bc32186f91926 0x24dc06582448c4b 0x295c2b7858114b6) (w 0x6340b84627838a 0x39a4047813f1dce 0xe8c6198ea911ae 0x41c3b7839b126e)) (q (w 0x29440e286f91422 0x11fc3138f1d011f 0x284452189f91c12 0x245c5108a570a6e) (w 0x386c3f78c6c827f 0x29d473c83d2831b 0x23241df83b90fd2 0x15fc673839b11a2))) (q (q (w 0x41c09f84630ce6 0x28bc31286eb138a 0x1be45088a430016 0x14cc1458a3914ae) (w 0x4fe527854913ba 0x10b44f78f6502e1 0x245c37589c5011e 0x149429d8579048a)) (q (w 0xa2c51c84ab027e 0x14dc50885331442 0x293c52b854913ba 0x305c1598114827f) (w 0x784293863f0906 0x57432185bf0b16 0x17f4336800b145e 0x284452189f91472)))) (q (q (q (w 0x1be452786dd0e0a 0x18c71a411594ae 0x10c0bd415d888e 0x4a4093876b046e) (w 0x147436883490aca 0x1fa408084dd026e 0x1744047886d078a 0x290c4fc87d308fe)) (q (w 0x277429b8a1114ae 0x10e48b81e10dba 0x49408381050435 0x57402185290a3a) (w 0x20543ce856f14ca 0x1f3c73487b70ff2 0x814478878904aa 0x20e444688c91c5e))) (q (q (w 0x78423c87a90f7a 0x14e45108c27122e 0x190c471836506ee 0x27e45218a1114ae) (w 0x34544ec889c8087 0x1de4464880d10ce 0x19cc2bf8bd519ce 0xd941bb804308c6)) (q (w 0x28bc650864311c6 0x4fc08a85e30016 0x293c52185490df2 0x150a021ca1114ae) (w 0x123424141158f9a 0x149c2b98114824b 0xdac06f8f1a8253 0x73c3e98115035a)))))) (q (q (q (q (q (w 0x20b208ac6df024a 0x6bc26c80e31016 0x8cc68682f107d6 0x314c6fb83b3056e) (w 0x2094439889105f2 0x232c46684431012 0x29a40e688d11192 0x90c08a86ff0a52)) (q (w 0x16fc09282df0252 0x150a071c66d0dbe 0x2334794851f1066 0x15fc0e688750e02) (w 0x4de233843f053a 0x219c476801f0475 0x234446482110f8a 0x78437f8a6905e6))) (q (q (w 0x4a40718115058a 0x16fc16f8125026e 0x19b40058a2f0dbe 0x295401e8a3903da) (w 0x295c5088a4313f2 0x147c70f8a20803f 0x230c404894311e2 0x14dc0058a2f19c2)) (q (w 0x295c1b68c4d126e 0xf94382875d1422 0x7e5278043003e 0x24dc2ad84f50065) (w 0x15bc2b985811442 0x296c2ab82448087 0x160451089370376 0x1aa2071c56f0ae6)))) (q (q (q (w 0x4560d782c909a6 0x3b3a019cea90065 0x305c6058c5103c2 0x16fc36f81af0592) (w 0x37ca094c66d05be 0xed423983c90d9a 0x13d40198937017a 0x144a09bc12911e2)) (q (w 0x23c40508c210592 0x15fc02180e30fa6 0x2c5178a4313f2 0x2c3c14e8ae48087) (w 0xfbc3ff83b30752 0x25aa09fc1af1286 0xadc43982170886 0x37cc5fc88cb058a))) (q (q (w 0x20b461084d91a6e 0x20843e487d30f72 0x47c185415d8cda 0x1b2c36487e90a3a) (w 0x12fc0e688790ee2 0x4fc0ae843f053a 0x7b452189f90086 0x147c33682df0dbe)) (q (w 0x2c5178a570a32 0x10e508803d1472 0xcc49b88491e19 0x191408a88f109ea) (w 0x28e4336804308fe 0x2c5178a57007a 0x284428f801b0ab6 0x4a43208a5e8087))))) (q (q (q (q (w 0xd740058a2f1486 0x295c1b5891701c6 0x6dc01941159422 0x13d421f8bfb126e) (w 0x27e408a88f102ba 0x2c51782df1486 0x245c071855b0cda 0xec5088a5706d6)) (q (w 0x11fc3228136822b 0x38c54f803b022a 0x10c1ae836b122e 0x147c28c801b0ab6) (w 0x27e40058a2f05be 0x28e433681ed1486 0x293c5088a55007a 0x3a42021c54914ae))) (q (q (w 0x38e44f8df70766 0x245c5cb856915b1 0x38c1ad836b060a 0x314c412844305f2) (w 0x1b7c2df82df039a 0x219c439800b145e 0x234446488cb1012 0x15e427e8a690486)) (q (w 0x152402184650dfe 0xf451c81ed0cda 0x295c5278a4314aa 0x19d40c640439422) (w 0xd942bf8db319ba 0x36cc04740e386ee 0xee40f289ef0aba 0x386c5b080d71442)))) (q (q (q (w 0x27e42dd82a50a3e 0x1be436e8a111486 0x245c78e800b145e 0x1fa45c888b70c4a) (w 0x2c5178bcd1186 0x12e208aca570df2 0xddc6d480e31d6e 0x2e4454181151e3a)) (q (w 0x28bc5e688c3116e 0x284452189f90016 0x293c00f8a570df2 0x23a071ca390086) (w 0x147c510855d0c4e 0x189448b86eb138a 0x2c5278a571422 0x38c51c847f0086))) (q (q (w 0x4544ee408f93ba 0x3ec09a40e388ca 0xec223851d0202 0x5bc40b879f02e2) (w 0x7142ae85c10f9e 0x147c01b8d47025a 0x22dc5368a83103a 0x290c0058a2f179a)) (q (w 0x15e423389dd0df2 0xd941ad8a1109fa 0x38c1bc891706ee 0x10c00f8a39011e) (w 0x106a01bca4f14ae 0x2e5c240808f804e 0x190c2df860f0c8e 0x290c00581ed145e)))))))) (q (q (q (q (q (w 0x2ca42bf85e30df2 0x22dc45e8a8310d2 0x942071c6dd1422 0xdc07180fb9f0e) (w 0x293c52b801f0086 0x232453a80fa81c7 0x284401b80e314d2 0x293c52b8043003e)) (q (w 0x306c754841e806f 0x284428f8a21037e 0x24dc404894311e2 0x2dbc3ae8a871186) (w 0x1b7401b83e506da 0x295c00f80430e0a 0x1b9c00fca4f1422 0x1b9c51c40379472))) (q (q (w 0x21ac06683248087 0x1f943f383b714de 0x2a3c5e980650fbe 0x245c47883790baa) (w 0x7140e380d709b6 0x126c01c81951536 0x16fc28f8a210e8e 0x27e400581ed145e)) (q (w 0x178c4ee8a4f1486 0x152436e810705ee 0x175c00f8a11006e 0x9144bb4037803e) (w 0x23c47348916819b 0x190c6c0847b0a1a 0x2c01c8a2f01ae 0xdb407689370b26)))) (q (q (q (w 0x27143498a550dba 0xdc00f8a4f1422 0x7c37485331442 0xb2401888f08017) (w 0x36c200fca4f055e 0xc60df85b51eb6 0xc201bc77b07e5 0x126c26140318b26)) (q (w 0x38e3ad84f3019e 0x1d6c46d8c871b61 0x5d42998a211536 0x117a07dc9dd0016) (w 0x99c02f80231d66 0x92208ac197138a 0x45419c840f065e 0x19a414282570506))) (q (q (w 0x3ec49b8cc1085a 0x245c067859114aa 0xbac35d8d750e46 0x14cc510875b09e6) (w 0x45600581a913ba 0x271419c82230491 0x11bc33482831356 0x295c6d88aa50b32)) (q (w 0x35d408a86e71dc6 0x3ec49b81a905d6 0x37c06786dd0eb6 0x2c391891706f2) (w 0x28842c88a551422 0x36c208ac9dd0a66 0x71c238841f098a 0x67402f88f10212))))) (q (q (q (w 0x80c3f387970256 0x37c0cb811503c2 0x33c3918a2f122e 0x28842c8875b14aa) (w 0x3ec49b81010a66 0x3ee0058a1113ba 0x2dbc22986651f29 0x29d41b685790afe)) (q (w 0x1e5c403878f1506 0x2bec36e80df04b2 0x1ddc0ac41098f22 0x15fc41085411782) (w 0x1c2a08ac36d0af2 0x47e37c8b6f191e 0x452094c55b1b19 0x4563b384690106))) (q (q (w 0xcc13d80a31b61 0x45209ac8f1037e 0x4562bf857907c2 0x27ec44b8c6f0fd5) (w 0xdac00580c705f6 0x452063c0df01f6 0x424308806100ca 0x31c09a811581be)) (q (w 0x10cc2168435145e 0x160449b85111366 0x17c37c86dd09e6 0x4a452a81090c22) (w 0x2c2b785731442 0x245c06f89f91486 0x31e50880fb0142 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1769950938648330244),(5,136355548954677),(6,77380661308229890432180276),(7,14631420108),(9,119997324875345461044887556),(10,9445818456959176261792),(11,6247705149970195509010254652399620),(12,9445746398264686805151),(13,1835104),(14,314471832627739589806016340009),(15,41210936204776178389445117869082157096),(16,138555177050236),(17,8560081975006121230376),(18,77379554359465331444269213),(20,130868728892618215167950853),(21,100609676443681),(22,136354810757172),(23,139103321989175),(24,5172628535200413421734717394321528),(25,614086269680406192556596142200),(26,17047003262),(27,279807093712908628154850344992),(28,1148549861475516536),(30,139103723774005),(33,140204376522854),(34,9335137992514502336598),(35,59488591578767462103986574867522838546),(36,262464748901864310168371920935),(39,574460400068223070638363279400),(40,8855482116402176360500),(43,574473698252265853157117050920),(45,574473698805677192465142054952),(53,2150079032935904588249800676261892),(54,5152356036066554647059088728825876),(56,9195020328),(57,589390163455932529537902138022883452141572),(59,9195003944),(60,9731907624),(61,63473212966840620112853604467378290704),(62,2535581002713029497046704324870164),(66,140195249438784),(67,314465182133594508309072961556),(69,1153058409375342632),(70,4787193422950786455203540353810564),(71,3911115110478942609445),(74,389300641935207681905832873525591345864708),(75,309519165776233361033744687133),(78,62870636662084321626095751),(79,136905372475432),(80,1116978477548445729),(83,1013416031312355440),(84,71939277558301698171461791),(85,139103321989303),(87,131402243891334),(88,1148550411231813822),(89,314463066513410183808938147860),(92,7646782895129722629470302453030934),(93,136902151184470),(94,1116979577060073505),(96,4103507276490550193379988303330092996650025004),(98,314473646385435442613838282814),(99,74961960807988578975735861),(100,38388006967746290789048373),(101,123709756268701),(102,1148541614668636317),(103,1974501),(104,1085495068176449671),(105,67102393472023290514137230),(106,314471831225602389870454767636),(113,9298244508218260201632),(114,824245601549320222),(116,10000425012),(117,8117414157133615767604),(118,3210026235790281318431),(119,16980582486),(120,10000310324),(121,9798992004),(122,314473645684251962642765398038),(123,93091752515155400356765716),(125,136347495432245),(126,140752589136017),(129,12027664488512300179479),(132,46691709527481883658728144151813464093),(133,1396163717401862163),(134,2089303610390289922561633939619871),(135,292764215905869853),(136,824246153117728854),(138,1416267478904353027203248532277852547777183761),(139,12215107735),(140,8892344059559383654452),(141,4686035995257544826933),(142,9408924968811891359830),(143,517250301749847984589461162467229849583644),(144,1153060609538572340),(146,287236245327364463160044789837),(148,139104395993310),(156,386607625934602947442883108186377607593996),(157,1153054010859167904),(158,309519165370242854677112946708),(160,623979815212817127169307402387),(161,37783101291044111051563044),(162,1491011),(164,8560118009300698333224),(165,72544109479557728331432071),(166,2576175538829464527169595507990557),(171,1085473625350397992),(173,11363757332347545362452),(175,419247152002633912475140212974032112369668),(176,1026874047126208553),(177,9298154414233064145051),(178,21104030014092485154350856367713730626),(179,126458804101254),(180,3995921928164706455996816526426192),(181,49183890265690789221729598470076121094),(182,37783396254276416444817437),(184,9150575938799622209656),(188,420610109544294033325885302574594197520437),(193,11363716802699946532884),(199,314473646385417427662821318697),(201,15369773213),(204,1607853790005067805),(205,38387859353240412939870237),(206,10330361345905977884689),(208,2109625640724032447088760203673608),(209,869295894159401012),(212,16175145000),(213,38387674710156541732233248),(216,8449478081103512387636),(218,125905154768936),(219,923325345322639495),(220,72846082535912671599255712),(222,38387453524891682856165414),(229,139104932987105),(232,1693419988130340905),(233,9298240004618901397700),(234,38387896273750158727315488),(235,12214804534),(237,160950945486661509220533534742),(239,31434285157986374969884677),(245,10773132750418941878276),(246,1117019159479066729),(247,1139511322648936488),(248,1153045214363517088),(249,90718635196456),(250,309517653216830649460676886550),(251,127008962027560),(252,95118829854772),(253,21104030021514381590291758197686837270),(254,65978214735936),(255,8560320682276898119721),(256,1026915284114505769),(262,34896808379662800849669149034555489482536300724228),(268,767611684168060962188527058950),(270,100617059360808),(271,96218475716648),(272,100616522227752),(274,127004801294376),(276,1144046262788145329),(277,1416251145350903081435342660979653779625672743),(278,864792845494951977),(279,139103321989206),(280,314474553079777626238512078879),(281,886461786031288140784654999584),(282,12215107607),(286,14020088508101261893661),(287,15369216147),(288,14093884491595489222703),(290,15101280465),(291,314471832996706020120186093616),(293,1116998273120780329),(294,8560118003803140194344),(295,8560118009300832550952),(297,5111736727549102991680748317483049),(298,1806001728584532012),(300,11363757363134139375636),(302,38085258954455229361668140),(303,93091568025197764837515309),(304,279808000370424893023302664236),(305,140754468741181),(306,108505778346419773397311553),(308,4259929638372505564529667108835480893705797676),(310,107598678058756990325628973),(311,8458074321168365905515481684746257),(312,115465624213968196416708655),(313,111225344864159680141066285),(314,130870204740245898366582796),(318,1153058406153355350),(319,1396149973036736519),(322,1135037413527748797),(323,130302598029444),(324,15385147574501423636533),(327,314474553079813667132507963450),(328,7121262956101197283358),(331,314470925933212746498435309600),(333,16107044928),(334,13208377720165559361615),(335,8892199939422297325608),(336,487786158579730872423454089269),(337,881489780646695517812570234948),(338,15237582629110666403887),(339,477902587829124472164515381380),(340,945894393560854487196821340198),(341,72240992360238507778736264),(346,314470018906806646047871598609),(349,139101174472756),(357,14020088509751603200051),(359,314471832959790012872031379497),(360,77379554359468630515884072),(361,8117414157133750182035),(362,132503030849576),(363,77380661375801479444799633),(364,122408351476000664844861506),(366,106114751766568),(368,11474437830874998693941),(371,34897343597550057887119129673395410492580658888748),(372,2398346975799809409055),(373,132504104607784),(374,132503030603816),(375,11363685274753373151252),(378,96722920826060015942467638),(383,262463237633895815541051154436),(384,14646976032994075500562),(385,85771907293237),(387,11363757328498583478292),(388,1711473419906539573),(391,16711139414),(392,103916265185332),(393,101715899752500),(394,132506184351840),(395,103366442385460),(396,103366442254388),(397,101166076821556),(398,103365100077108),(399,846777896022474804),(409,284377893881886573043762910845767015357435314295783444),(410,101717106917416),(411,136901614297140),(412,106115288719400),(413,314474553079768619039928582175),(414,136901614297128),(415,106115287646248),(416,136902151184436),(417,33854018585813373099032620),(418,136902151184424),(419,6267898465674821210111801542844469),(421,9150666052579048063017),(422,1116998273119723561),(423,2576175541247758991868556340953154),(424,1396149423549374486),(425,38388007003782237519675452),(426,1013430876330254481),(427,314474553079768606944965091376),(428,981889732597473426),(431,37783433336941040000999469),(439,77378373754336014173110312),(442,9298077814001635237974),(446,314468808837270880602240155676),(447,106115557187636),(448,1080989263015518294),(449,9187491964739139117108),(450,103916399468596),(451,945824577984145330461773398063),(452,172883881487317051625025712916627483803678),(453,106115557072948),(454,106115556941876),(455,14020088513050675093573),(456,37783396443433098956496925),(457,14093884496544566468639),(458,4686035998005518549021),(459,138555177083105),(460,2194764098992872727700143267848217470925688549096863023124),(462,5152281742740121736583994464714894),(463,1153045214363123871),(464,14020088513049668362285),(472,77380144830938617149128840),(481,172884214037729677036866542886198855614495),(483,70126220726134249444401192),(485,106115691282591),(486,140200686117036),(487,15385147566805177770004),(490,13208364209916567396422),(491,21104030009141631691574044039229947933),(492,1835129),(493,860288146021327007),(495,11363739320697814949917),(496,1842008532686258180),(499,37783396461468940560269372),(506,314468810017930061362114166815),(511,2576175536713696719357858403508277),(512,6287809450948010921296975135686660),(520,13208377720165357707305),(521,1441187618577842207),(522,61151302975540050827818265595382988816),(524,111225344864159681416273961),(525,3911115110478942609412),(526,17614360255194815450199064448174727207),(527,140752589668512),(528,216060880781411),(529,38387896246749454301323311),(530,10469974044),(533,178125984538628),(535,38388006945207401125904416),(536,1032480380771010924905849700397),(539,9445872508401713119451),(540,15369773261),(541,4686036004053637832735),(546,1468220762757849094),(551,126457663250566),(552,85771571175457),(554,16711688304),(555,1148554810285105300),(564,15053020595190753755202),(565,933476915768205935775851126804),(566,8194355942810861777646657154154518),(569,2576145825548512433942821435940895),(570,15033376864),(571,10920981455571303841809),(572,126035128889807458126962729),(573,309520072839564478126647050257),(574,136905372803112),(576,37783433336941040001228877),(581,16912449657),(583,126941195970631135958433804),(584,16712015912),(585,3800484190578979282985),(586,2031840),(587,1711436585126035507),(588,15638241320),(589,140754602959008),(590,38388006967746293205024816),(591,138554371768461),(592,15975344272682642645023),(595,13577312602189103489072),(597,15638257704),(599,1720444885033148487),(600,136901613223976),(603,1044961570541600902),(606,4649875533854591027643909671721600993779318813),(608,7261795915965169605356959190548487),(611,14093884496544365289527),(614,4605276767710307142546524546651228236683886636),(616,9187564039927376355473),(618,2150190453584401461496005454520324),(622,1387172460461588499),(623,9445881516151394803902),(625,8032601757908981983470255819898884),(626,11806425149669825126431),(627,1396151622304153631),(629,4612231009511999447081),(630,14020088509750529450037),(631,1445691218205130783),(632,2398346975800010735647),(635,31133566403657354145243156),(637,4612231016111485132841),(640,4612194981816908029997),(641,38387564200851425974476841),(645,287221736372633977464543240212),(653,108202919607636519708975187),(661,1801492083522560018),(662,129661795582611912733114394),(663,9445818439364641030196),(664,911231467998003576728762228781),(665,16643981409),(666,1044949476651892871),(674,10920940892388331929607),(675,123158187925568),(677,140202765910112),(679,139103052963936),(680,93696436957034982704324649),(681,1153060608935755995),(682,314473646385435442063478226985),(687,106115557081140),(688,37783396443447942229434388),(690,11363716796102272688133),(693,1071984270166253608),(694,4686017990757257240607),(696,38387896201692564689485856),(698,140202430685341),(699,1144046262788169905),(707,144295676237479092629783422816950273032236),(708,16710942806),(709,38388006967746293205229647),(712,1139547060267655288),(714,11363757365882650009629),(715,886463599641382996314285588558),(720,10551960984264655495182),(722,21103644603739337658778825546034151455),(723,1135044011403026484),(724,63170543525470969849479185),(727,3991987216445864941503620972782266136431878188),(732,5192910944804508034723052925460600),(733,37783433282875301598502932),(737,2576175535806817837663254319800352),(739,886458763716739102561779728391),(740,15436030054),(743,38388006873149807222235168),(745,139104932864184),(746,37780961243513644143263752),(747,140204376522806),(748,139100905914420),(749,77378373754333814076874804),(750,101166747983924),(751,9408979020801700782132),(752,105015642783903),(754,8892344059559383851165),(759,1153060607593136180),(760,123709890969806),(773,1135039063063830753),(776,10330604571072852557832),(778,136354945024120),(779,1121528813736173752),(780,8301899612812734611484),(781,1044958821762605096),(782,1044958818339430440),(784,38388006967745190472073245),(793,17047486590),(796,3969690555134157295794631275832246199942234148),(798,15301812324),(799,943345372953688209717109497897),(803,13134644792563942072388),(809,2515288684753360269625641346121769),(810,37480722248663321169739820),(814,9445872508950931677236),(815,1153045214564720797),(816,37783433323410446352719904),(817,1135039063399366828),(818,11807303351597028188189),(819,37783396497497736975130653),(820,1135037413527748780),(829,945896811412502722554310058062),(830,13503584177088541343790),(831,4686035974915774210077),(837,262462633466165444101101944862),(839,9408884439712303276198),(841,140204713050337),(842,314474552304843223513463783446),(843,1148554809277931677),(844,1144045712428294318),(845,15100780691),(858,279807395833728110513388732462),(864,519972560685183296788096161571960277794847),(865,1387154319325175837),(888,11437445244293988393001),(900,21104029996757999467943174895263260718),(905,1657456611449176112),(908,9408924968811085684881),(910,11602063193991935350354824634216382410221104119837),(913,132506252222621),(926,140204444623032),(928,547207885371119317704027594784),(944,544994935452770372),(945,1396185707164516383),(946,1022563257273840241868556894227),(947,1787965337157812228),(948,314474553079777614144354091049),(949,1823994134176776196),(950,3318039),(951,4686035996356385349663),(952,3514711),(953,15385147558008749203476),(955,3514653),(956,1751958533056086060),(962,3481873),(963,3547409),(964,1769972931565568044),(965,1148541615004549206),(966,547226623795150881185602134048),(969,3449113),(971,3514649),(972,3547417),(976,36574286183420223587663913),(978,3547421),(979,3383583),(981,3514655),(982,3547423),(984,3252517),(985,107599010140683813456879657),(986,3186983),(988,3252519),(991,3449129),(992,3481897),(994,3547433),(995,1135012671898640540),(996,14499618272979467206722),(997,1783483730447679532),(999,1819512527466643500),(1000,1842030525603495980),(1002,4686031507602916499503),(1003,1787978535861379090),(1006,1801489334743490578),(1012,3547445),(1015,3137847),(1019,68009752068149049088393352),(1021,421967749342159459622661963987299036446724),(1028,3547457),(1031,11363649242107861958661),(1032,3318085),(1035,3252551),(1036,3318087),(1039,126035128804232467466305562),(1041,224307217989731),(1042,15385134060406556999730),(1043,15532708012996233412658),(1044,15938536382617843548210),(1045,767611684168060962188527034374),(1047,3318097),(1048,3285353),(1050,7646782895130054720405976321114141),(1051,2810177),(1053,38388006967746290789089311),(1057,38388006850631808145678353),(1058,59544208847036598541131836),(1062,127554355494998),(1065,1396163716931960851),(1068,13208337187768711651407),(1069,1135037413527888044),(1070,1044949473967538311),(1075,3416421),(1076,3449189),(1077,3481957),(1079,37783101291044110716018729),(1082,3481959),(1087,96718751479049958212427805),(1088,1080933737007210582),(1091,1950094376940568605),(1095,4686035992508765700127),(1096,3481969),(1099,302092432050332777926875299860),(1100,36574286156377732552196128),(1101,2576175538829649066693219569819701),(1103,1032473428561901739074327486470),(1104,314473344264642967556124311583),(1105,38388006967746293205024828),(1108,38388007003777839204311069),(1109,1441221704109490207),(1113,419247152002633912475140212972383449022470),(1137,4612194980714644938793),(1143,103366442131508),(1145,1148554809277931665),(1151,68009751991578509574258824),(1154,138555176222816),(1155,136896714555456),(1166,38388006967746293205008432),(1171,1013431975908991133),(1184,16980385813),(1185,1441214007528095761),(1186,1876061),(1188,1693419988130340967),(1190,1148541615004549255),(1191,15369773275),(1195,1391642524783001622),(1197,1013406683718885509),(1198,4686036011203685048382),(1200,136355548889175),(1202,4464580473187998277652),(1203,108203546837467422882455593),(1204,11806479192864413949969),(1209,14020088513049668231213),(1210,37782916774043986040168465),(1211,1148541613997547677),(1221,1396185707164614687),(1226,6490886104587260233808294204416029),(1229,36574286156377732686512160),(1230,108202919607636519910367311),(1234,26125523844275107789719531484160421034704033202193),(1236,8412431456273702166628),(1237,314471832037259129113675030548),(1238,111225861386506744732450857),(1241,1085495068646211720),(1242,36573843258872980180303901),(1248,1148550411634614448),(1251,15100780596),(1254,314473344264642967556929617951),(1266,46694326245562138096923547136128958526),(1270,14698127508),(1271,15101173908),(1272,36574286196931570010931217),(1273,100615985537171),(1275,299616552193046385068060434461),(1277,1116972980930379896),(1286,1720444884026400827),(1294,262472306053471622684423503900),(1301,2150098843603716459575852614696964),(1306,11806425149670295044137),(1312,14020088509751603486811),(1316,1711436585125765173),(1318,106115288719412),(1320,15100780677),(1325,1013431975908999325),(1326,11806208974138932191261),(1329,38388006967746290117943327),(1331,114362363994247),(1332,14093884491596093415511),(1333,2353039321721917269672125079879748),(1334,3383639),(1335,3383607),(1336,139652943683742),(1337,945894393560867997995703713862),(1338,3416445),(1340,14093884496544566927422),(1341,13245334262553636167702),(1342,136905304703030),(1344,855785096552194183),(1345,3383679),(1348,1089588),(1350,17113595990),(1351,1387177408264028189),(1355,4686036011203483729982),(1357,9150310206077084893214),(1358,3121473),(1359,120956816244849),(1361,2150173131189928875084353894891550),(1362,1153054010859307228),(1364,77078356079878331919204404),(1366,111225640025578959729721392),(1368,1153060607929049247),(1371,160950945671151468505186172948),(1372,1843405),(1374,77380144655275689948479540),(1376,101166680801332),(1377,1396146124611698710),(1378,140204712927420),(1379,9335174030108284944436),(1380,38388006967746293205008422),(1381,2629943),(1385,1044962121102794887),(1386,1153054010859290784),(1387,11363739315200122454036),(1392,13208440776058102145091),(1394,262470492037476332793191841836),(1395,103366442246196),(1396,16979828788),(1398,140754468700221),(1399,125732897434907099368128553),(1401,869298094457782324),(1402,140754468184116),(1403,125906430500916),(1404,14765154356),(1405,3416373),(1406,125908846616723),(1410,77078319244940828349309135),(1412,1148557009308385505),(1414,287228385649131817761157406740),(1415,3383655),(1419,828762940978290711),(1420,136905372737720),(1421,72846562326919316090921136),(1422,633901471333153050184327495877),(1423,126035128849273409461723177),(1424,16913473660),(1428,14093884498193834369118),(1430,7121271975399778410631),(1432,309521886338902304169849552916),(1433,126035128889807458127020068),(1435,4686035992508765741087),(1436,3121463),(1440,314474553190408538990710325280),(1442,4686036011203080994878),(1445,15571132580),(1446,869298094457651252),(1447,172884214037719771400932070998304895778876),(1448,84672462872628),(1450,10920940922624901677063),(1451,9298240004618901356740),(1452,58337607596433072041746484),(1453,314471832295536066892524675092),(1455,1441187618913329169),(1458,111225787599531549271793705),(1459,11806488200064608370720),(1461,1143994579432841342),(1462,11437553318590417379366),(1463,14020097521899197399100),(1467,126035128867289459990233148),(1471,633901471333153050184327495884),(1472,309521886338974364513270726688),(1473,37783433354935644281241632),(1474,262474118076930293647676858374),(1475,33854018585804027250196524),(1478,16107962480),(1479,1441249191900200992),(1480,3547447),(1482,4686035980413466746909),(1483,107598678099293235598630948),(1484,314473646274736963220564008998),(1485,126035128889807458127282244),(1486,11363757335096324431892),(1487,14765236276),(1490,11437445230550092947487),(1493,11806479192865823260701),(1494,1396151622304055327),(1497,14020088513050138124341),(1501,9150598493084864209016),(1503,4611978784842451255318),(1504,15790975927630359339028),(1505,933444573054567718107344601165),(1507,139100570230836),(1510,14020088513050473963612),(1511,14020088513050473570349),(1513,35062058781549237465686036),(1516,19647332212727234408218646),(1519,1144038015242321948),(1520,15369732117),(1521,1441220604597764125),(1523,38388006967725399397015572),(1524,13208364209366676987945),(1525,1139511871331786804),(1529,14093884496544566927454),(1530,1013418780964036744),(1533,314470925933374897526839713823),(1534,1148550411231936732),(1536,11806479192865823432752),(1539,314470321470415540720478142508),(1540,279807698323495988993156718633),(1543,38388006967746293204910118),(1544,14093884498192089145375),(1546,21103725755664602793293956060455157782),(1547,287236245327382478658266857508),(1549,140752589529248),(1551,2535603289261842429467073706270749),(1552,14905541226988472623148),(1554,9445818456959444705440),(1555,4612194980714175078429),(1557,4686036011203080773682),(1558,139104932864188),(1560,107598678076772488547999780),(1561,1013430876330262687),(1564,136905372475576),(1565,11806479219254303727645),(1567,2576175539736601708340870654853168),(1568,5192774759006483017719016221106277),(1569,13154541620),(1570,14093884498192089202719),(1571,9372026932528314458153),(1572,103366958029716177836752903),(1574,4686035992508765798431),(1576,38387453479834795660148768),(1578,864791189852258327),(1579,1441187619047702557),(1580,63477898356985088577031112086896042078),(1581,864776898751414333),(1584,519972560685190730473846523740230540312606),(1585,1085494518890414216),(1586,16980385940),(1587,1153045214429700129),(1590,1720444885033402430),(1591,1085494518889906311),(1593,9297978754048064987190),(1594,9298194926832661831741),(1598,113945944534685604750417968),(1599,131956026753228),(1604,206716307046501),(1606,1787965339640979460),(1607,269902968640626434001976442908),(1609,4612235516959246426141),(1610,13134545706772720951337),(1611,11806425149670160670752),(1613,1823994134915096582),(1616,1117018059497611305),(1617,131956228079773),(1622,1153060609002873052),(1624,108202698242202934377373737),(1626,11806488226453558583313),(1627,936862535100989575),(1630,2072781),(1632,1076487869727113412),(1633,132506722082952),(1643,1441220604597878813),(1648,14020097521898996146236),(1650,14020088509750529450013),(1651,1720444885033402462),(1653,1720444884831576111),(1655,38387896273750158593155101),(1658,20771337599837721755952508793843449885),(1660,933438225492970886117168898080),(1661,9408961005855582716061),(1663,124826276857169123924820030),(1664,107598678076773038438522948),(1668,10537312308),(1669,11806488233050628382752),(1671,11806479192865621934111),(1675,10920940921525859852293),(1680,11363739317949035880468),(1686,15237582613718174720022),(1691,14093884491596093440062),(1692,13208332683068297371689),(1695,314474553190408538990576066592),(1697,1616826354777866278),(1703,255035295425001063863829135382),(1708,4686036011203080978492),(1709,4868352777064012446959420474491016),(1710,314474553079768621790184005663),(1712,123709689569415),(1713,37783101313557161721536541),(1714,16710811702),(1718,1876188),(1719,13208422760010325221414),(1721,15385156583353502965820),(1722,9445818463007429894320),(1723,314473646274732458521425010729),(1725,1802373),(1726,4612194980714980483113),(1727,139104932995256),(1729,1441187618913443871),(1730,7261830578286269596025549368918022),(1731,262474421489161483201370275844),(1732,14765236357),(1737,15369732244),(1740,1396180210076278806),(1741,1143976435209003075),(1744,420610109544301462175157514935315024281644),(1747,1605725),(1748,1396185707164639263),(1749,14130777965446639697951),(1750,991299),(1751,38387859407305049750503455),(1752,1117016417478754424),(1753,2576128491667288936085707345477676),(1754,129757943210148),(1755,15101100189),(1756,140204712927451),(1757,11806488200064943972400),(1759,38388006967746293205286972),(1767,5152356030023180206816579912515638),(1769,14093884498192558989367),(1770,7637744768021773295752),(1771,16710942774),(1773,36876517584271886373928979),(1774,13208337187768711503919),(1779,11437553318590417354774),(1780,11437553318590417379350),(1781,11437553330685716389941),(1785,38387564200851427920691238),(1788,14093884489945752133694),(1789,16711139430),(1791,8301967182756440096913),(1792,13208364209916566986790),(1793,1022632168259496368033604354070),(1795,4686022490505305563183),(1796,262472305979671133941301526556),(1797,111225344864161882050388047),(1801,11474167580812160262173),(1813,14093884498193834369086),(1815,10920981455571303825425),(1820,14020088509751603200059),(1821,309519165997544756919495245870),(1826,93091014645392451370721300),(1827,11363649248705133256724),(1832,11363487112520941248532),(1835,85767678763029),(1839,7010591510957521100935),(1840,111225344855152482161532969),(1841,14905446628856175190060),(1844,123709957578897),(1853,62870046294216368882516103),(1856,107598678058758090038738980),(1859,1013398437381013534),(1866,14093884496544566591535),(1871,111225861386506744799698991),(1872,38388006967746293205286953),(1873,9150409306713055330424),(1876,9150598493085333971064),(1877,77380144848943670346776751),(1882,12885893184),(1888,108203030288100962167349295),(1890,172884213794315999365151217887529065201710),(1892,13577312604388730724400),(1893,9408956494009484279928),(1897,126036604642849102045700197),(1899,178125984538633),(1900,136351723798648),(1904,633893310308972276956525748278),(1906,1720444884026351671),(1908,1071984270166843558),(1910,2576153250165031468994611160285204),(1911,38386863053417298511839264),(1913,9445818456959310487711),(1914,1153045214430617759),(1920,314471831225602389870454898708),(1921,1693422187489140777),(1924,9445872500154771832991),(1926,115457101755155196991250463),(1928,1029997548557217048855180664870),(1931,1116971880478482441),(1932,51177428023221085793878941840464576518),(1935,16980336836),(1937,16979828883),(1938,38388007003782237519675484),(1939,408555275982403930960687833136),(1943,8117414157133615865989),(1944,72846562295392469364818062),(1946,136354475212887),(1950,1144019320927789214),(1952,136904499298358),(1954,8892267488467496304775),(1960,113945944534689999508381741),(1964,107603142224867123278454820),(1970,127557309071495),(1972,124826276857168574034927678),(1974,13208949690512576405571),(1975,111225344864161882050142253),(1985,1013430326641557663),(1987,14020097521898996146268),(1989,105563720646689),(1990,314474553190408538988696821789),(1991,38388007003775639509983263),(1992,38388006967746293205090369),(1997,17046683745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13dc59884870835 0x28bc51c806703c2 0x31c30f86130352 0x1b7437c81090c22) (w 0x15fc510812914aa 0x290c4fc85730af2 0x2842b7800b1422 0x245c06f80fb06d6)) (q (w 0x28440948f34818f 0x1ae2084c56f0016 0x1f94157886b1eb2 0x7847228ab71472) (w 0x4d61d186130352 0x1a1c0588b05145e 0x1d0c2d98db1019e 0x1b7428f8a2109e6))) (q (q (w 0x31c52b810914aa 0x245c050836b01be 0x15bc07d800b1422 0x24dc2798926818f) (w 0x28442b985811442 0x42600580c70ade 0x288409bc55d17f9 0x31c0848a570a66)) (q (w 0x2d6a063c00b0ade 0x28bc52b89370dbe 0x32f40678ecb1d52 0xdac063800b0252) (w 0x288448b80df01f6 0x110428e41098a66 0x193429d810515ca 0x201c36186651e32)))) (q (q (q (w 0x2bec1e7877314da 0xdac3c8878f0f2e 0x184c51c413f81be 0x14ec32086b7180e) (w 0x2ecc33582af0a82 0x339c5f18b6f0742 0x1fa454188011186 0x13cc4fc87df15f6)) (q (w 0x33c51785331442 0x3bb41d486f90016 0x42452a86dd14ae 0x37c07d836b0142) (w 0x2f8a0acc0c7122e 0x104166851d106e 0x4143ec812b00c2 0x391c7228f190ef2))) (q (q (w 0xea409f81590d86 0x27e452b8eed0766 0x284063869d1486 0x245c06f80fb06d6) (w 0x28bc0848a550dba 0x1060058a11019e 0x2c12082c1a90c35 0x28434380b1026a)) (q (w 0x245c06f80fb06d6 0x42452a86dd09e6 0x1043a180cf145e 0x4262998a210016) (w 0x11845fa861302cd 0x1f9c3cb812b00be 0x40408283031c8a 0x24dc0e4842d13de))))) (q (q (q (q (w 0x36c455285931d96 0x1043a1849b0212 0x288427980cf145e 0x245c05080df0a66) (w 0x3ec1f2800b1422 0x308433c82b48083 0x1943b3876b0f96 0x24dc5768b5a8213)) (q (w 0x32f476585b914ae 0x288427981290e9e 0x33c51786df0a66 0x3ec0058a550ad2) (w 0xcc209ac041018e 0x34453381a9069a 0x3a8c4fd8ea9085a 0x29444f98a5b1f06))) (q (q (w 0x35477689c50746 0x13cc1b686dd07ca 0x1b40dd8a570016 0x4d438280fb018e) (w 0x3462998a210082 0xcc0db817113dd 0x3440d788f10aba 0x10406380fb00da)) (q (w 0x288427981350e0a 0x175a036c00b0a66 0x1b44bb8937161a 0xdb42998a2109e6) (w 0x2c50881350dba 0x422036c04101f6 0x3aa452d406180c2 0x2cdc52a40c78376)))) (q (q (q (w 0x27bc063893718ca 0x295c2998a2109e6 0x10407d800b1422 0x4da063c06d01ae) (w 0x14cc51089ef1d96 0x10403680d7018e 0x1d1c24d400b8016 0x1b616e83cc8083)) (q (w 0x31e22f8577049d 0x3462bd8133103d 0x7e34d89ed003d 0x3ee6708b391bcd) (w 0x2772084c68d1dd1 0xc3a09aca550b22 0x284c4db82f7072a 0x2c372800b01de))) (q (q (w 0x1b9400541378a3e 0x2c3c5418c58827f 0x22e248808a82b3 0x6c09b851f1211) (w 0x16041488c40826f 0x1c2c2bf8e3a82bb 0x230c5948a691dca 0xc2c3ef87e91506)) (q (w 0x19b417b86dd1c0e 0x98470041678df2 0x36cc539416f89aa 0x192c3248b0f1506) (w 0xb1464b8b830ffe 0x1da41d983a90df2 0x166c0e5890482e3 0x2a0bac1370016)))))) (q (q (q (q (q (w 0x5ee2cd89050396 0x59a045c7590115 0x27840a2837901be 0x26c437189d50dc2) (w 0xa6c005808b139e 0x1d64437827c82cf 0x28244e789b70176 0x289a0c6c00b0dc6)) (q (w 0x1c143718397184e 0x56c0838956835b 0x26ea0adc2f7041e 0x6643d941cb872e) (w 0x6b40ad81cb03c2 0x6341bc870501be 0x4fc14d800b02ce 0x285209fc175026e))) (q (q (w 0x56e72b89b717ce 0x59e4de8b951479 0x2004095810705e9 0x2f043b9805f0f2e) (w 0x91429b861b08c2 0x6664a78d6d0866 0x6b64dd80c91465 0x171c525806b0ba9)) (q (w 0xbdc0648107074a 0x110c0af406b834e 0x26fc4e48dcf02f2 0x21c41f6823300d6) (w 0xf3c0f488010fda 0x190c0a1850108f6 0x6640d685bf0bea 0x1c1406f81a702ce)))) (q (q (q (w 0x5141f283790dba 0x4dc37186e102b6 0x4fc0ba800b0922 0x1b845ca8a5280d7) (w 0x4fc0ba806b1386 0x1ae00586e50016 0x50e0d3894500f9 0x35f41bc8e57140e)) (q (w 0x289c06f814282b7 0x50e6be83790dc6 0x17ac2f38d9b09a9 0xc2436782fb1b0e) (w 0x2bec53a8a8f060e 0x200429d8541161e 0x2f8c0ef807d0ffe 0xf941bc80df034e))) (q (q (w 0x1f60a185fd058a 0x2a3c12c830702dd 0x2c3c57d853b0a82 0x77c3ff8801027a) (w 0x28a44f58c9701be 0x1cfc24d8397032a 0x56c0a185fd00fa 0xde436e87050016)) (q (w 0x4fc6be82c5026e 0x301a03ec06b02ea 0x14ec2a088011a16 0x19845988b1f1b42) (w 0x28b40f085f91c8a 0x1c1452986f9072e 0x1b8c51b83790dba 0x69c06f8a3f13ea))))) (q (q (q (q (w 0x1ac03e8a0f0dc2 0x4dc0058175027e 0xbc055890080d7 0x21bc1cb890c80fb) (w 0x243c37289010116 0x2c03e89190dc6 0x2404064891a80fb 0x1b8c48786e50dc2)) (q (w 0x5d403e89030016 0x1ae0358915026e 0x147c03ec0ef1425 0x3be28f801a8157) (w 0x5ec00d80ab0015 0x167c53540ab8016 0x281c0b285bf0c86 0x282c4f184270866))) (q (q (w 0x2d5c50341378cda 0x141c29b856702ca 0x4f650589e30e0a 0x281c2fa81371135) (w 0x26dc187813d0866 0x282c50484910dca 0x1b7403586e3140a 0x2cb209fc00b0156)) (q (w 0x50e4f980f30442 0x3ca09fc0ef027d 0x328a03bc07700e2 0x35b422e84b70896) (w 0x1b8c219823f00ee 0x138429a415b8922 0x3ca0afc1b7001e 0x4fc5c641678226)))) (q (q (q (w 0x2824311813c827f 0x4f63708a150dc6 0xd94446859f0181 0x238c23c81650a02) (w 0x1ac09b813d140e 0x282c4f180ab0dba 0x28543718a090bfa 0x4f2060c00b0dc2)) (q (w 0x3047508a070866 0x2ac03586e1142a 0x147c00586e31412 0x3065c6801b027e) (w 0x2a7c25b85370541 0x1ac371807902be 0x4de00584910156 0xb5c4948f8b09e1))) (q (q (w 0x32450a873f0d2e 0x157400586e31412 0x2ac1b6806b0182 0xecc1d48048827b) (w 0x132c0b48db6827f 0x298c2b78e8714b6 0x17d4321866d1136 0x27544eb89e10b7e)) (q (w 0x1b7437189b113a6 0x289c07d8a3c82bf 0x134c26782d881f7 0xb2401b8b8308da) (w 0x4da0b4c36d035e 0x5a447a84f51f06 0x17d432185010376 0x3240d68a4b1276))))))) (q (q (q (q (q (q (w 0x4f408380ed01f6 0xdb40a286e305ee 0x56c04586e102be 0x2c03580c10dca) (w 0x140409f40c98156 0x27246e788a31592 0x3244de89bf1376 0x22c370815f06da)) (q (w 0x1ac37186e502b6 0x2c06080ab0e0a 0x16f42d488ea8193 0x190c0f0860301fa) (w 0x275451381c50eb2 0x3ee2ae8d6d0dc6 0x126c2b78b291465 0x23440e287590cbe))) (q (q (w 0x1bc44378b9113a6 0x2ac190818d01f6 0x3042ae80c91ada 0x272207dc00b00d6) (w 0x126c0e5856f1d42 0x7143ac865f0dca 0x3a844f040fd8e0a 0x70c7348cfb0ade)) (q (w 0x21b43e28e2f11be 0x3f44e981e10f66 0x2ac07d8dd70bfa 0x3042ae80c91ada) (w 0x29a207dc00b00d6 0x1ffc21f8e3b1506 0x6bc4a18171085e 0xea41d985fd058a)))) (q (q (q (w 0x39ea07ec36d0ed2 0x23a427a806f1352 0x20ec49681bb01fa 0x35f44f58a2906da) (w 0x3f43708a3281fb 0x3ec6be8a07144e 0x2ac37180c91ada 0x3042ae800b153e)) (q (w 0xebc0fd406b80d6 0x1b844e18a53020e 0xa6c1b686dd0dca 0x3267c1800e8183) (w 0x2c03580c1141d 0x27c4e7406b8156 0x173a055c00b00d6 0x35940d983ff0a7a))) (q (q (w 0x2c03e8a0b13c6 0x374a07dc0ab0183 0x200446483ed18ce 0xebc08d82890a6e) (w 0x28143aa86e5136e 0xdb403586f901f6 0xc3c055800b00fa 0x2ec61c40ab8016)) (q (w 0x2ee005806b139e 0x306005830f0182 0x185c50a801d140d 0x1ac190822d0dc2) (w 0x1f436e86e31412 0x4ec00c401d8016 0x281400e8d6481f7 0x2ec1f2836d0182))))) (q (q (q (q (w 0x76005807d0156 0x2ae3a4875713bd 0x7434e84550a8d 0x3a05dc00b00d6) (w 0x2494060cef31e12 0x13cc06b86df1356 0x278465e835b13a6 0x1c7c65685091362)) (q (w 0x156c19e83450dc2 0x2ac05d80210ba6 0x2ae005806b003a 0x27e035809f0015) (w 0x18642ae80fb0b6d 0x4e207dc9251206 0x1d9c3fd879b0102 0x37c0d285d500ca))) (q (q (w 0x1ddc3ef8a6f06f2 0x3f617b8a8f0fce 0x1e40df83b108bd 0xca410a80fd11be) (w 0xefc27e84ff14de 0x225c3ef89250772 0xde454789ab17a6 0x275c4e586dd01be)) (q (w 0x3f627982f70df2 0xf046d487ef0e61 0x19ac07e80fb0b02 0x2ae44e98b7f0b7e) (w 0x26c437c84f3019e 0x1b8437289e118aa 0x2ec3aa809f13aa 0x7437180ab0e0a)))) (q (q (q (w 0x27e005806b08fa 0x1c6a055c0ef0039 0x1be417040bb8ab6 0x142207dc36d1bd6) (w 0x3f606b80df17be 0x24ea08dcef3001d 0x3b40ca80b30182 0x35c1ad84f315aa)) (q (w 0x2ec632871f0cb6 0x1b8404f801d0ab6 0x2ac005806b0042 0x8c16a86988167) (w 0x1a6c228402388be 0x17c03c80770256 0x1e5c19482070046 0x2e743ef87e714de))) (q (q (w 0x13cc55c8b7f01fa 0x1b8407d80351696 0x1b8c04f806b08fa 0x41c17b80ab0016) (w 0x8e0598705003a 0x6542b780871245 0x13cc56a8aa51dc2 0x1c7c32d80d706b6)) (q (w 0x27c2ad80bb18ca 0x1ac00586e11392 0x32c779801480bf 0x1ea00ac55d0376) (w 0x23245f18ce7022a 0x19ac17d87731002 0x2a3c72382590a6e 0x2ae41a38ee116fe)))))) (q (q (q (q (q (w 0x1a7427980cf0396 0x1be436e89bf028a 0x248c00a890101be 0x17c482836d189a) (w 0x272404f801d0b36 0x1ac005847d0dc2 0x248c00a8901034e 0x17c482836d189a)) (q (w 0x166c01186e11392 0x2c035801d0156 0x8e00586e5013e 0x2c011875501dd) (w 0x72011c01d00d6 0x3094007405f8a3e 0x21e09d839f0032 0x11541168b1913a1))) (q (q (w 0x1ac34e800b00be 0x174c482409f8046 0x35fc12940ab9372 0x1ac34e800b0dc6) (w 0x2ee6bf89048167 0x1a744dc82cf0629 0x2ec36e80b31632 0x27c1f2822d00be)) (q (w 0x17e005806b0046 0x28ca04fc00b1bf6 0x2722059c73d019e 0x7405984930e7a) (w 0x1a7422a822d00be 0x27c011800b00d6 0x285c043892c803b 0x17e3aa80148047)))) (q (q (q (w 0x2e00586e50039 0x7622c8f65089d 0x5143e58b850025 0x9fc5c240138642) (w 0x27e135827280d7 0x1ca059c22f139d 0x2e440058de901f2 0x33ac2538aa280e7)) (q (w 0x3184147868b19ce 0x199c12c86490a76 0x2c36c80df1152 0x1242f440bb8df2) (w 0x2cc50940c18bce 0xadc35080c08167 0x3b636783991802 0x2c36c82cb0615))) (q (q (w 0x1b3c1c380c081f3 0x3ca07dc66d0d96 0x21450a40fd85a6 0x14ac233867a822b) (w 0x323c27641378fae 0x4e600586d91492 0x3e61bb82ef01f1 0x4ee00586d90305)) (q (w 0x2c36c825f1b75 0x3d44377413d86d2 0xd7a09fc00b0db2 0x1054356415b8b7e) (w 0xd8c185415f8caa 0x5a600586d905f2 0x2db20b7c0b31409 0x3ca035c3af00d6))))) (q (q (q (q (w 0xe220b8c1f715fa 0x1aac2538e950a46 0x19d412083b31b5e 0xadc00586d91d3e) (w 0x2c291816e82eb 0x5ee37589b682f3 0x1fa45c8813b00d6 0x2c36c86ef1162)) (q (w 0x35c632801a80d7 0x2a0c448817500d6 0x1b6437788a5115a 0x2852035c00b0a46) (w 0x1724509806b0d26 0x1a74291801b02f2 0x1bac022406b8016 0x2c291801b141e))) (q (q (w 0x2c03585c91426 0x148c005406b9416 0x35b4631838082eb 0x1a6c0798077089a) (w 0x5ea0c1c56314a2 0x10941b581a70356 0x5d40b78a050306 0x278c035800b0db2)) (q (w 0x2852035ca131412 0x282403581838dce 0x3362ba80cc80d7 0x1ae005852100d5) (w 0x1b640d581271e01 0x283c15f81830016 0x6c0bc804506d2 0xf403583210a46)))) (q (q (q (w 0x5ea035c00b0b92 0x2c2e4806b007a 0x1ca035c00b0916 0x2c36c87e90aca) (w 0x1ce190814505ee 0x11445881d1141d 0x282c36c832100e6 0x6c0bc817b0016)) (q (w 0x172401e806b0a46 0x172401e81830016 0xf6005848b0016 0x5ba035c5211415) (w 0x49e00580738a42 0x19e410587d50551 0x11c09541798bfe 0x3043b6872700c2))) (q (q (w 0x3ec1388c2100f6 0xfb436586cf05f6 0x3dc0cd8169136a 0xdac0d383df0cca) (w 0x1fa43cc880901be 0x2a0c5058b0f1162 0x2c36c86ef114a 0x1cbc363899c808f)) (q (w 0xebc50584c704d2 0x361433b844480c3 0x1edc3e788190182 0x205c42a407b8f12) (w 0x179c25685970b0a 0x1cbc6d786c70dfe 0x19e413883b30e56 0x1bbc4528a83161e)))))))) (q (q (q (q (q (q (q (w 0x1ea07dc00b0db2 0x114440407b9c8e 0xc846f5813d00c2 0x22c43f48b911012) (w 0x1bbc4528a83161e 0x1ea030c00b0db2 0x2c3c45887e90276 0x2c36c86ef114a)) (q (w 0x35b450389410b7e 0x3c8c52880f30076 0x1ac02389090ab6 0x49c005847500c2) (w 0x3ea023c00b0a42 0x2c09380470a42 0x283a023c03d02ea 0x1ee2908061819e))) (q (q (w 0x11c2fb85fb0c7a 0x2a023c03d0016 0x18c26040fb9b5a 0x69c07b88b30d9e) (w 0x1fa43cc80df06d6 0x1bbc4528b0f1162 0x18e00586d90bfe 0x26b4556848502bd)) (q (w 0x1ec2ff82c50cda 0x2c5c1f840f78c7a 0x6bc161812b0472 0x1f3c41780f700d2) (w 0x1e644048e510276 0x22b444887e90f8a 0x2c3c541817900d6 0x2e442a881d7114a)))) (q (q (q (w 0x1b642ff86ef1162 0x18f45f0800b024e 0x1ac03184250ac6 0x22945878a8302f2) (w 0x3ec36c85ff0dde 0x18e0058475024e 0x122444f865302d5 0x32545aa84dd1862)) (q (w 0x3ec093806303c2 0x219c45887e90f8a 0x2c3c5418179114e 0x1b642ff86ef114a) (w 0x1bb4023834d0016 0x5d407d812707ca 0x1e2a01ec00b007a 0x1ce412285b31572))) (q (q (w 0x14842a78a151b72 0x5d401e800b08ea 0x11e19c8142807b 0x6620f8c1b0031) (w 0xf601e848b0015 0x2c36c82590665 0x3de24c8db480c7 0x29d445887e901f1)) (q (w 0x165405d40f9914e 0x70400c40bb8016 0x281450a874701f7 0x273a093c9cf1252) (w 0xc009413d8e46 0x20a43eb81438002 0x3b943e887cb1046 0x14ec5378a83054a))))) (q (q (q (q (w 0x1f7c3f4864b0d3e 0x324c31089650b76 0x2c36c83790b2a 0x21320afc2f70df2) (w 0xfc09541698956 0x1f2c0098c8d1586 0x22c433a8b910f32 0x18044078c89069e)) (q (w 0xddc0ec81690c86 0x1b6412c8d2115ae 0x2c50482f713c6 0x5c42748f648027) (w 0x157450383750866 0x2c30085f31212 0x6c504803d0e0a 0x362407e403f82ea))) (q (q (w 0xec29b89091252 0x48c0b482191f0e 0x4c3dc81d9032a 0x29d415287cb15ae) (w 0xd6c1b28b910fd2 0x4fc45888a7114a 0x282401f86ef12ca 0x1be436c82f702be)) (q (w 0x2822009c00b007a 0x49c009803f82f6 0xc415401382ea 0x10843da88290fba) (w 0x182443e887b1062 0x22240a181368007 0x1f443e582551052 0xee4001864f0b8a)))) (q (q (q (w 0x29bc54182a518c2 0x1f7c3f4848d0a76 0x165464989650b76 0x2c4f186d906f2) (w 0x2422001c2f70df2 0x3f60ba801b027a 0x48e4e780a7136d 0x4c14d80fd0006)) (q (w 0x5d4093803d0036 0x32c00740038016 0x4e2ae89ef1866 0x281448489291d0e) (w 0x5d400180d701be 0x76407b8a068007 0x22c43f48ad70197 0x19b41a786430c82))) (q (q (w 0x1bbc4528b0f15c2 0x3de00585fb0db2 0x377436780cb0619 0x190432180f700c6) (w 0x19b44ae8ae1069e 0x229c53a88b10fd2 0x17ec37788a5161e 0x18e093800b0db2)) (q (w 0x24a40d481c101c5 0x32e14d801b139e 0x832031c70500c6 0x22c45c882f71c0e) (w 0x11a07bc8a51506 0x24a44db8e5714a2 0x2f3c07b8a05139e 0x38437c866d15c2)))))) (q (q (q (q (q (w 0xf40ba806301b6 0x229458788a714ea 0xc36c85fb0dde 0x1c1409380cb0016) (w 0x3402001c175007a 0xa023c38f0c9a 0x2c035800b0a42 0x1f5c00080168007)) (q (w 0x1f2c41187b1104a 0xe4c09c86010fa2 0x22944688bcf0dde 0x15f42c18afb14ea) (w 0x5b43f68a6f1722 0xbdc1e08da90ede 0x637c800b0db2 0x5e50c86eb1371))) (q (q (w 0x5d401e8001007d 0x2c6a000c9e30006 0x1ae4e7806385d6 0x6c2f9866b09e6) (w 0x229446886ef18da 0xf046d48a6f1722 0x5a065c00b0db2 0x414d80cb0246)) (q (w 0xc0ba803d0016 0x3db41fa8bf28003 0x29d45878a83179e 0x1bbc45388a51786) (w 0x1a7433685fb12ba 0x5e37c800b0db2 0x2344636866b00d5 0x6a41e08da91722)))) (q (q (q (w 0xa6c00d812309e6 0xf40058001002e 0x281a000c00302ea 0x259430083750872) (w 0x7144848e5706f2 0x28143828a150082 0xe0ba803d0016 0x26dc035c6e91429)) (q (w 0x44e781150006 0x600585211416 0x4ec07c80ed0615 0x20241b686d9079e) (w 0x229458788b10fd2 0xf944538a750612 0x4a001c00b0bf6 0x148400540138376))) (q (q (w 0x1a7c35181d48197 0x67c21d83b5139a 0x1be4005836d0db2 0x24a40098e5681b7) (w 0x211450340e181ae 0x27bc6c9850f06ea 0x1c1400589090aba 0x32c01e800106da)) (q (w 0x47a076c0df01ae 0x15c453a857d0b06 0x10ec1da88010c6a 0xdb436c819f1156) (w 0x3de37c800b01be 0x157450a89ef0239 0x38407b8909141e 0x5d401e89e301da))))) (q (q (q (q (w 0x37c06b80cb0002 0x47a06fc1750036 0x15f42c18a7513c6 0x10ec5ad88010c6a) (w 0xdb400586d91156 0x13cc66180c881db 0x30cc03b875d0352 0x4c0dd80e70032)) (q (w 0x1bb448489290aba 0x32639283e50e0a 0x17c2073c00b01da 0x35401f40ed8a9a) (w 0xdb400586d9034e 0x37c065817501ce 0x133201fc03d0002 0x14ec2a088a50752))) (q (q (w 0x3564377899b02b6 0x2c1b686d90bee 0x11ac4a440d58df2 0x12640678433141e) (w 0x278c01f80d5140e 0x5d407381a71416 0x406f800b0db2 0x5d400d80cb007a)) (q (w 0x2ff458280ec807f 0x239206ac1a9019e 0x180423d83e70c3a 0xdb400586d90c86) (w 0x39c3058a0681cf 0x401e87050956 0x5d45028a0f01be 0x259400140e78196)))) (q (q (q (w 0x39c50485fb0dde 0x24a42c980d5141e 0x41b687050db2 0x281450a80df007a) (w 0x32c01f800b02ea 0x74216878a8007 0x33c58280d50dce 0x302076c1a909e6)) (q (w 0x98418580f78d9e 0xa341d387e9161e 0x229407c853b0a82 0x15841c888991162) (w 0x39c50485fb0dde 0xc08780ed141e 0xdb438286d9142a 0x278c50580df007a))) (q (q (w 0x5d4065803f140a 0xe00081a70016 0x24a40cf850b02f5 0x2c1b686d9019a) (w 0x1a8407b40e7942a 0x1fa41e78b0f0616 0x229407c82b7074e 0x22644cd88b1114e)) (q (w 0x39c50485fb0dde 0x67c28580ed141e 0x1b6450a80cd1252 0x2c505836d0e0a) (w 0xfc50280031212 0x5d400080cb01be 0x65400c4001807a 0xb1406d88991252))))))) (q (q (q (q (q (q (w 0x33c507875d0c0e 0xf941b684eb140e 0x1c9438286d90dda 0x183450440038016) (w 0x2a7c2b78f6517e6 0x2ec484855d14b6 0x1fa45418891048a 0x22b407c8433129e)) (q (w 0x3c0c50388b1114a 0x1d6c14d860709f6 0x38449481c10032 0x278c2cd86f90016) (w 0x400189cf1416 0x2514503403f807a 0x48c30384fb0cce 0xc00586d90cfe))) (q (q (w 0x2ee01f803d0002 0x2824219860d03fd 0xa6c27d8017140e 0x2ec484872314a2) (w 0x282c00189cf007e 0xf640058001007a 0xe00585210016 0x13cc50a871911c9)) (q (w 0x33c2758a06802f 0x2c5078a15010a 0xfe0018001007a 0xb1448481a71369) (w 0x166c50a8127019a 0xc00589290c0e 0x2262042c001007e 0x1b641b6819f058a)))) (q (q (q (w 0x158205dc00b0c0e 0x181c6138a07128a 0x71472b890906f2 0x2ec4e78a150082) (w 0xf4000803f010a 0x2c1ec800b0006 0xe0e380408003 0x600585210001)) (q (w 0x26cc637843501e5 0x93a005c1a900ee 0xf6198824d07b6 0x14201fc787016d) (w 0x4219860d03a6 0x1c84282831c810b 0x12645a540bb8002 0x2ba2065c001036a))) (q (q (w 0x153c6b640cd8002 0x4016848b0a46 0x30b206fcb2101b7 0x463285d30622) (w 0x384077807c81c3 0x14206dc0df01b6 0x10cc24c894f048a 0x14ec06840518002)) (q (w 0x3a418d40d189fa 0x1ec34e805081bf 0x384c5d6405187b2 0x37e00080de80f7) (w 0x14600080510059 0x24241ad8d090631 0x2f8c30386d51132 0xb1478188b11012))))) (q (q (q (q (w 0x39e00080db00c2 0x24245028d090025 0x212076c0011252 0x6cc07640858e0a) (w 0x20242728be301ce 0x18478182c51162 0xc841f2824b01b6 0xa6a030c52100a2)) (q (w 0x205408140e7819e 0x12bc36787890652 0xd3c2f685e90c96 0x257433683b9077e) (w 0x5145058a09041e 0x22c45c886070642 0x3c0c4528a83161e 0x281207bc0db01ce))) (q (q (w 0x285447285230006 0x22c43e2820f08ee 0x282430380db1e06 0xe07380f7139e) (w 0x36c073869d0109 0x148402880610006 0x32001c001005a 0x26da006c0010e8e)) (q (w 0xf62001c5210006 0x299c0d840518326 0x310c122811101e6 0x10cc4a7892915ee) (w 0x28244e783c3149a 0x1bbc45888091876 0x278c37580db0daa 0x24240358001141e)))) (q (q (q (w 0x32c29183d9019e 0x146290800300a2 0x181c2ff80cf146d 0xc37580cb00a2) (w 0x169a001c001005a 0x400180db0e0a 0x101c1bf804e8007 0x425886f7062e)) (q (w 0xe0678002805b 0x380a027c001138d 0xe1418b405194de 0x1d407940618002) (w 0x40fc407580de 0x32e0008316810b 0xc62067c0010635 0x41a040db8002))) (q (q (w 0x3de0008a4c81cf 0xc7207cc0010715 0x418f40fd8002 0x43e0008d088207) (w 0xc42074c00101d1 0x407841118002 0x476000831281e3 0xaea08fc00103d5)) (q (w 0x42af41238002 0x4e60008abc826f 0x2b0209dc0010a5d 0x42ec413d8002) (w 0x50e00085da827f 0x2bca0adc0010601 0x45a6415f8002 0x5ae0008a8882d3)))))) (q (q (q (q (q (w 0x5820b6c00116b1 0x42ee41618002 0x5d600088ee82e3 0x2e7a0bcc0010bbd) (w 0x45a8417b8002 0x636000865c8307 0x2b1a0c9c00115e9 0x45f541998002)) (q (w 0x6ae00085ee8337 0xdf20d6c00115f1 0x457341af8002 0x6d600083828363) (w 0x2aa20dbc001178d 0x419b41c18002 0x736000838c8397 0x12f208cc0010231))) (q (q (w 0x425841cf8002 0x74e000833e83a3 0x482072c00101c9 0x40f941218002) (w 0xae000802a83ab 0xdba0ebc0010669 0x40d141df8002 0x78600081ee8347)) (q (w 0x3112000c00101d5 0x39c08c40eb9b56 0xd841b8834283cb 0x7a65a78b45152e) (w 0x2e920f5c1d901f9 0x7be1d788ab1596 0x4620f9c1d11631 0x73406d41f783a6)))) (q (q (q (w 0x1fc4448809e83f3 0x139c174829704d2 0x29e469b86cb0b06 0x3fc53d819f075e) (w 0x241452a409f8cda 0x1b2c6a18d6e83f7 0x162450841ff9732 0xb4403684168407)) (q (w 0x1b63a381cd038a 0x30aa102c4ef09c9 0xf1a002c00502b6 0x14240798077023a) (w 0xf64508415b835a 0x6c40ba80f28417 0x8460ba8200841b 0x3a607480f101e5))) (q (q (w 0x85607881d5019d 0x874110813f0419 0x75c0f085e10662 0xc108806083c3) (w 0x7e608781f880c3 0x77a106c1d3053d 0x48e09182eb0ea2 0x3cc07881d50205)) (q (w 0x89410640f18362 0xd6c06d41d580e2 0x6cc0e88571041b 0x8461d7807d0df2) (w 0x8362ce820d1a7d 0x43c06d878d02f5 0x43c1068210842f 0x1f436d81b303a2))))) (q (q (q (q (w 0x35941058003140e 0x35920d9c20b139e 0x2dbc461880910fe 0x242462d86db0a7e) (w 0x6cc4e7807d140e 0x115450280030416 0x5ec48441b38416 0x1f40b285370a7e)) (q (w 0x281c376820313c6 0x28140d980031416 0x9dc10041658416 0x3bbc326871c82f7) (w 0x2e042e181ef03fe 0x17e437c86db06e6 0x6f20d9c20f075e 0xaf40d741bd841e))) (q (q (w 0x17e4107818f181e 0x190c31f8ce10df2 0x5920d7c6db0cda 0x5960018a0502c2) (w 0xcc20f7c44b01e5 0x82e0eb821d07ba 0x8360eb82211cbd 0x1c8403886b1049d)) (q (w 0x6a409f81ab01e2 0x93c0d680768423 0x8460d4821105aa 0x59210cc52113b9) (w 0x4f4100416581de 0xc31e8a2e8437 0x88e2a08ec4843b 0x3192116c003140d)))) (q (q (q (w 0x8be2ad871f0222 0x28c43a7821d0ba6 0x8e60018a2d02ca 0x82a009c10f0025) (w 0x8540b889f302ce 0x5c6290822c82cf 0x8ee0e8847d0ded 0x6543ff8bab1219)) (q (w 0x24b40118a6f002a 0x8ec10780eb0656 0x289c0b287550b36 0xc08383af0dc6) (w 0x28b41168171145e 0x28bc7a080030472 0x274a00ac00302e2 0x5c4517801508aa))) (q (q (w 0x1b5c02340158006 0x11e57280238bee 0x33ac259857d03d2 0xed44508a97168a) (w 0x342c4528a8310ce 0x29d41d088b11012 0x1be436b86ef114e 0x8c3604171802a)) (q (w 0x5c40bb80b9064e 0xe8443388b11722 0xebc37c88a714ea 0x1bbc4528a831ba6) (w 0x77a011c0150dae 0x1f2a05cc0f91e7a 0x343c0b88ceb000a 0x22c4404819f1b5e))))))))) (q (q (q (q (q (q (q (q (w 0x29d41d088a51506 0x1be436b86ef114e 0x11c5c34005802a 0xa5436782fd0862) (w 0x262c31b85830afa 0x5142b68f8f0ec6 0x219c4588b910642 0x1b5c37788a714ea)) (q (w 0x92023c6f9002a 0x1d6c0e281cd0372 0x284a012c2eb03a6 0x5c61908165008a) (w 0x4c4848c5b18ad 0x8c45889291012 0x5436b81650dde 0x273c1d78a0b13c6))) (q (q (w 0x14dc0d38d3e8047 0x1a6c0d6890918b6 0x17dc3028a090016 0x5436b81650046) (w 0x3c2011c9cf02e2 0x1a140ea8171826e 0x18140318a0903a6 0x24a402385f30bee)) (q (w 0x1d6c00a84f301f6 0x166c01183e502de 0x3a4632402382ca 0x1d3c13188aa808f) (w 0x1bbc458880902ca 0x46a031ca130dae 0x1d3c558855b197a 0x59450980631252)))) (q (q (q (w 0x17dc37585c880c7 0x8c00a89b700c6 0x326064816480c7 0x14dc0d6820d01e5) (w 0x266c6ac82150746 0x1b5c0eb80c906e6 0x32649489b70056 0x14494801302c9)) (q (w 0x46e01180631416 0x282403a86131985 0xb9c0d68f83001e 0x150429d81bf06aa) (w 0x25a46ac88e50a6e 0x32408d890918b6 0x2c3c5418d0b0742 0x2294494880914ea))) (q (q (w 0x1bbc00288b1114e 0x282c4f180150dae 0x1be401189b70056 0x59427989cf00c6) (w 0x18e3758a08800b 0x26dc00a80050bee 0x8c4db80a70046 0x32a002ca0f02ca)) (q (w 0x29e0ba80238402 0x2842064c19913b9 0x166c0fd874f0242 0x169208dc00502ca) (w 0x150429d864f052a 0x2e0403d8cef0ae2 0x5de07b85e48243 0xdcc7c68bbf0241))))) (q (q (q (q (w 0x3fc0cb86db0df2 0x7cc50841218782 0x13420ccc165000a 0x353c16188e50aba) (w 0x28440b2819f0332 0x6661e080050406 0x6e409c806107c5 0x7140e68025036a)) (q (w 0x8d40cc89cf01ce 0x28443aa8725136e 0x17c4948165000a 0x5940028a110dca) (w 0x24a40908906804b 0x282c4f180150236 0x1450886e5136e 0x59202fc0251212))) (q (q (w 0x69c0d9406183e6 0x273a09cc1650b36 0x17c030813903ca 0x5408d80251212) (w 0x26dc1018a0b13c6 0x5940028a110dca 0x962908005941e 0xaaa02fc59b00e5)) (q (w 0x1c475481c9050e 0x2b546ba86bb0012 0x6a465e80470252 0x6ac0c982d509e6) (w 0x1860e9874f0ab6 0x24dc090804f122d 0x27e4521801502ca 0x2e0411185708237)))) (q (q (q (w 0x2841b98bbf1a7e 0x27e45218005122e 0x5436d86f9075e 0x6b41b987408273) (w 0x4c00589170142 0x33ba005ca3902ca 0x245c09c83730cf2 0x1408381650026)) (q (w 0x5436d800b0df2 0x18452a800b8236 0x27140e989dd02ca 0x84208dc02503ae) (w 0x1d3c0d58047043e 0x6ce75181e08333 0x7ec0ccc55b0331 0x2c0dac1650b36))) (q (q (w 0x245a005c0250236 0xd6c1b980db021e 0x14240b181828373 0x3c407480f3027a) (w 0x1c401e4163842a 0x6a40b1803d8442 0x4f40a0818282c7 0x85407880e901e6)) (q (w 0x24dc7518162827b 0x271410a81b9189a 0x6d41f287050016 0x2e00280250236) (w 0x216c3348a711549 0x1c9427981a90d7a 0x2e40a0c00302ca 0x6d438287250642)))))) (q (q (q (q (q (w 0x5940fb82eb0eb6 0x50407c80f08173 0x5940fb875b02ae 0x277405c89c505d6) (w 0x46c0da87050016 0x3b5c740400b804a 0x204c3b581e3046e 0x3ea05cc7d10f9e)) (q (w 0xa0410040f98eb6 0x43c0b9800101fa 0x3dc08c40018006 0x7240488f4481fb) (w 0x4a456a8d7b1d52 0x64c2798cbd008e 0x1d3c2ad81ab031a 0x3cc3098ad28233))) (q (q (w 0x256c27c8a390306 0x23c448b820f025a 0x48407580f5055e 0x45c2c0888f1086) (w 0x290c00a8937017a 0x1be41d7810713f2 0xf94005811914aa 0x940b28005138a)) (q (w 0x4e415881da81eb 0x3d400983af0142 0x5941f2811914aa 0x944e281070016) (w 0x67404c40f5800a 0x1e243e787831936 0x5f40bf84430262 0x21d43cb87ab1962)))) (q (q (q (w 0x30543f887f30cf2 0x16fc1078ba5183e 0x3c29b8a390946 0x7c456a85f30c26) (w 0x290c00a80e31836 0x1be43ad810713f2 0x142c0859114aa 0x245c0cb89c50782)) (q (w 0x2c07a89dd0e46 0x2660b284f3004a 0x340461880270129 0x1fcc433826f0f56) (w 0x16fc1078ba51e22 0x17cc30986411472 0x27e452186bb0d72 0x8a04ac6db020e))) (q (q (w 0xb9420284091af6 0x35c0ce40e38006 0x1cc446887990a12 0x5407180950cd6) (w 0x295437c875b020e 0xf0400285810b22 0x2c3918917138a 0x2640e388f109e6)) (q (w 0x3d44ee8165126e 0x35c0d0411b804a 0x17cc30980db1472 0x2dfc15784050812) (w 0x1a40cb8a55012a 0x128446840958006 0x19ac34187311472 0x46c2ac8db1012a))))) (q (q (q (q (w 0x295437c875b002a 0xf0400285810b22 0x2c3918917138a 0x2640e388f109e6) (w 0x3d44ee8165126e 0x3d44ee80f9004a 0x204ac165004a 0x210c1ad88f10386)) (q (w 0x3342ae8a55189a 0x1d404e409982ca 0x240e482db0122 0x16f40d5818d035a) (w 0x1d3c2ad8cbd008e 0xdcc626409189e6 0x26448b809114aa 0x2464ee893702ca))) (q (q (w 0x266001821b019d 0x28e461881dd1349 0x1aec35c86130c82 0x1e9c54187310cd6) (w 0x6743c8878f10ce 0x35ec071809901ae 0x4042c089f91486 0x295436d86f901ee)) (q (w 0x71c47880150b22 0x5dc48b875b0276 0x24dc04a800b0122 0x59400284f3004a) (w 0x10141428eaa813b 0x67207ac003026e 0x35c172828313ca 0x57c0b481750402)))) (q (q (q (w 0x2742ac8db101ea 0x1be407b81010b02 0x71c478859114aa 0x2c048875b0276) (w 0x13cc0128937012a 0x2760018165000a 0x19342f4841d07a9 0x109c1568d010cd6)) (q (w 0x344587850700a6 0x1e3c198826f10ce 0x89c2df85f90f22 0x35c09b8a39033a) (w 0x3cc04c840f0dd6 0x290c0d68d7b01c6 0x1b6c09d80f70202 0x103c172820080a7))) (q (q (w 0x36c407a815f02ea 0xe8c1dd80530ab2 0x3dc00a84f3013a 0x71c478859114aa) (w 0x5dc48b875b0276 0x59404a800b0122 0xc0128005126e 0x32f4754812880a7)) (q (w 0x2dc0a8812a8123 0x23c426b80690586 0x1e4c3c281bf105a 0x200c40285b50f92) (w 0x15e428b864d0a6e 0x2d041f6856f0afe 0x5942cd85711702 0x1be400289f91486))))))) (q (q (q (q (q (q (w 0x2761b980150db6 0x1ca425484b50169 0x14ec2a084691b66 0x2a0c53a87850e1a) (w 0x25a43ff8801100a 0xdcc37c80690586 0x2ae401940b58fa2 0x3a8c40489948067)) (q (w 0x2dbc0518dff1186 0x6fc01985371b62 0xecc1d480b511e2 0xdcc330809d0746) (w 0x24452a86f90db6 0x542798013122e 0x27e4521800b000a 0x14c07e89dd0056))) (q (q (w 0x2e04a802502ca 0x1c7a012c16503e6 0x31d444340338222 0x131c6bb88d1121e) (w 0x2a745af4053875e 0x6fc29b88dd16de 0x313449180871dc2 0x1b6c335805318e6)) (q (w 0x8bc0108b7f0df2 0x13cc314804f1572 0x1b8c00280151632 0x59400580250eaa) (w 0x312405c40538006 0xefc1dc86d11b66 0xcac19481dd0c9a 0x2e443b88e811a02)))) (q (q (q (w 0x21e443b87bb10ca 0x33045f48051084e 0x1be436d8ddb0cd6 0x17e4107810716fe) (w 0x26c455c80210b7e 0x11540fe80c913aa 0x1400a84f30c52 0x943aa86ed0dc6)) (q (w 0x5940058053028a 0x2e00586e50006 0x59c751803d0279 0x16440fd4025842a) (w 0xf62cd805f0432 0x14e00589610009 0x245202fc16501c2 0x29bc00987ff19ae))) (q (q (w 0x83c075832b126a 0x17c01086e3146e 0x2c083805302ca 0x2452043c3af000a) (w 0x27d40cf8121042e 0x8400a86db147e 0x744005816500be 0x33ba043c053010e)) (q (w 0x2efc5c0869507ae 0x28dc4fa81a706e6 0x1b6c37c80530dc6 0x14083800b002a) (w 0x4c48a4005875e 0x840438935000a 0x2c029816500be 0x16029800b14fa))))) (q (q (q (q (w 0xa6a00ac10f01b5 0x6f2002c00b000a 0x289c005c0050cda 0xd5a029c0031376) (w 0x14162800b18ea 0x14c450680c08017 0x219c33685bf0466 0x22945418b0f114e)) (q (w 0x1464488ad1122 0x2e1401d804680bf 0x27c15b82bf06a2 0x273445080ff0ec6) (w 0x5945098a0b033e 0x229454188b11722 0x284436b86010dde 0xc0028a0700fa))) (q (q (w 0x69c5c780c2810f 0x11c00984250136 0x21c49481bf09ea 0x239445880791012) (w 0x1b5c30089f10dde 0x59403e8a131422 0xc1d78a07000a 0x316c0e185b6810f)) (q (w 0xd4c2b788e50a6e 0x18045a289f11e4a 0x5943928a110eba 0x1c141d783e50d3a) (w 0x1404386430db6 0x16ba048c003140e 0x31415f8361094a 0x3e44132849d1146)))) (q (q (q (w 0x282433685f50b7e 0x1be432180910dc6 0x282c5038005010e 0x8a043c003075e) (w 0x3cbc0798e7b0112 0x158c0cd84f500ea 0x8e0018165037e 0x31f47c38a1d1cc1)) (q (w 0x8c5098643168a 0x2d9c1ad81a71212 0x202453a8891146a 0x24a445888a7115a) (w 0x36bc377824b11ca 0x80c37186d713e2 0xb1430185031412 0x166c4db83af010e))) (q (q (w 0x278c00283e502ca 0x8e0018a0b140e 0x22c4404805f00c5 0x284436b86010dde) (w 0x282c503800500fa 0xc011802b0642 0xd6c00a8c5a80bf 0x75c1f2860106a6)) (q (w 0x17c32186db0046 0x560018a07000a 0x5402fc6e51421 0x20642cb40158046) (w 0x2ab429884a51842 0x282c33685bf0f42 0x229458788a710ce 0x20241f888ad1122)))))) (q (q (q (q (q (w 0x1b5c30186ef1162 0xb14503807d1422 0x8c0158005002a 0x18e01180630006) (w 0x316c29b81bb0001 0x2264792892906b6 0x180c1f281651b5e 0x1b6c32180230056)) (q (w 0x1400a82c5140e 0x8c02f800300c6 0x8e0b280b3002b 0x17e3bc87af023d) (w 0x222c2a08e0b0b0d 0x29045878f8712e6 0x108c0d7863f181e 0x63c1078ea112ce))) (q (q (w 0x1be40b2859b0cda 0x1430186430db6 0x3c4255856a80c7 0x24240e2800103a6) (w 0x19ac33688351412 0xd3c377853706b6 0x5943008f2506a6 0x544e78a0b13c6)) (q (w 0x1450386430db6 0x3592043c0030046 0x2844101808b00c6 0x281c50589cf010e) (w 0x540b2802313c6 0x9c02f40158006 0x143398df88047 0x148400a405f802a)))) (q (q (q (w 0x32c0bd816c810f 0x22600180f702ea 0x140a6814f1ab9 0x17f40294091802a) (w 0x28bc3718a27000a 0x2432029c003010e 0x93c02782af17c6 0x23a4103849100f2)) (q (w 0x2e440838cb50656 0x8471588d11012 0x289c02981d10ba6 0x28bc4dd86e3075e) (w 0x21c00a800502ca 0x1eb42d040538006 0x3c3402e88d10126 0x1449b81170b02))) (q (q (w 0x24e04389c5002a 0x23c404d84f511fd 0x1ffc6288cb5055e 0x540b28f690a2a) (w 0x1433683af010e 0x179c103843d0126 0x19b42df81ff14f6 0x28408383af00a6)) (q (w 0x27140238005019a 0x24e0b28087002a 0x117c25d822902b5 0x1c94255844d0ad6) (w 0x1c400480050d3a 0x28e40f68092812b 0x11c03880950127 0x156c002808703a2))))) (q (q (q (q (w 0x31c2b5409582ca 0x1c942558225089a 0x27603880050d3a 0x174c02380710126) (w 0x21c0028165012a 0x20b401380068127 0x136408586470b9a 0xb242408b9110ce)) (q (w 0x127406288d11192 0x5942cd83af098e 0x162c32186db0df2 0x3e4422185bf0cda) (w 0x223a003c015000a 0x5434e8165003e 0x7e0878005010e 0x59400f8013126d))) (q (q (w 0xdcc5c0401f810e 0xebc00f89170142 0x190c36d86f9138a 0x166c043809303f6) (w 0x7e029800502ca 0x7d204ac04f02c9 0x27e4878c75034e 0x41c04f85f5000d)) (q (w 0x7ec3218015075e 0x140b2859b010e 0x3e4411588a2800f 0x26fc4de8ac9123a) (w 0x1b8c04a800718e6 0x166c04981fb003e 0x21c00a800502ca 0xca003c053028a)))) (q (q (q (w 0x156c1258c650e96 0x100431c401f82ca 0x15e468b86cf05fa 0x1efc6cc8de700be) (w 0x29bc5418d2d10ce 0x1ffc40088030412 0xebc0838b6717b2 0x6dc52189c50142)) (q (w 0x21c00a801f0ba6 0x180c0b283e5028a 0x1400382c500a6 0x180c027800a8067) (w 0x166c04381fb000a 0x1c22005c1650dc6 0x247431f8411071e 0x16fc13282471d42))) (q (q (w 0x2c4df89bd0cda 0x1b6c37c81450dc6 0xcc0fd80530c86 0x14162859b010e) (w 0x2e0b28007002a 0xd5c1b98013122d 0x223c00589c5126e 0x1c162803303f6)) (q (w 0x140b2859b00a6 0x174a003c087002a 0x166c0fd813503a2 0x305a005c08702ca) (w 0x1433682470046 0x120467a81ce8047 0xe8c71580c51192 0x2a6c01182af081a)))))))) (q (q (q (q (w 0xd6c048836706f6 0x290c0a281650b36 0x190c36d89dd03a6 0x108c2df80150b16) (w 0x1be40028a2f0bea 0x21c4e280070016 0x146c41340338006 0x22dc45e8323161e)) (q (w 0x33844518dbf1592 0x17d42df803300a7 0x1be400a80050cda 0x21c51786db138a) (w 0xce00180070016 0x28e41ad809d01e1 0x74c0fc89170066 0x17e043800713ba))) (q (q (w 0x2a2049c0e90a11 0x16ac6d884490d22 0x5944f780931d52 0x3c409b80e9010e) (w 0x2a6c49b8019013a 0x338445b8a831822 0x245c0198a3900be 0x140b2859b03f2)) (q (w 0x544e28a2f0016 0x1c04389dd03a6 0x2446df40338006 0x17e00a80050b02) (w 0x87c0a5858d0739 0x93c55c805900aa 0x1a74392849100e2 0x59401981d1000a)))) (w 0xab 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,990895282853224489),(1,229),(2,1040496),(3,12214853697),(5,69827310387240),(6,1148541612991119505),(7,14631420108),(9,15100797085),(10,1040470),(11,8892344040863793070096),(12,140752589160607),(13,1835104),(14,1044961571347480772),(15,9334917294142528675881),(16,138555177050236),(17,172882718392538332335826670797054401675304),(18,5111781308504488411586801311875112),(20,130868728892618215167950853),(21,12281454625),(22,9187523489934785699880),(23,139103321989175),(24,5172628535200413421734717394321528),(25,136351656697896),(26,17047003262),(27,279807093712908628154850344992),(28,1148549861475516536),(30,1117016410968219712),(31,130869171668525777130979336),(32,140202833617056),(33,140204376522854),(34,9335137992514502336598),(35,16980385926),(36,262464748901864310168371920935),(39,1843357),(40,124825649627337668176429078),(41,11602063208966021232729609249514786363694226309175),(42,475423987704353068495089426472),(43,574473698252265853157117050920),(45,574473698805677192465142054952),(47,38388006922709194332430365),(48,76473708761177072908304424),(49,314474552821523216903898062889),(53,12281954390),(54,9408852893623251083304),(56,9195020328),(57,68177841881152),(58,9799082121),(59,9799016488),(60,9731907624),(61,2398346975799004094493),(62,16711123030),(66,11611185285),(67,1040505),(68,7121289989797885239337),(69,136904298733608),(70,4787193422950786455203540353810564),(71,3911115110478942609445),(74,1286271),(75,309519165776233361033744687133),(76,101165002948649),(78,1040432678053077032),(80,1116978477548445729),(83,1026924081482924073),(85,9187307311102673289270),(87,131402243891334),(88,1148550411231813822),(92,17879000303912840880295891351770832262696129603369532913762310),(93,1139540461318799524),(94,1116979577060073505),(101,12617973924),(103,12349374612),(104,15385147557460805148701),(105,67102393472023290514137230),(106,9408974517204221149224),(111,12349374611),(114,100615918157854),(115,16711688377),(116,1220742),(118,52782329741340),(119,1835095),(120,103366442139688),(121,9798992004),(122,5192920853160082869862402442633377),(125,140752589430943),(129,103366442385556),(130,1085491218408939560),(132,1148545463832141990),(134,2089303610390289922561633939619871),(135,1286293),(136,12685090965),(138,69276749447232),(139,12215107735),(140,9335169526510873215096),(142,12416491669),(145,1139543209829449768),(146,287236245327364463160044789837),(147,567506335378702366),(154,1117016410968490048),(155,12953559214),(158,623979815028291137987385802792),(159,16980091054),(161,9445602264933326913681),(162,1491011),(164,8560118009300698333224),(166,2576175538829464527169595507990557),(172,8377090783556487747642057330319454),(174,23386178469684169463282470294964488780612375339062),(176,125350835830825),(178,1835135),(179,828762947421708328),(181,133),(183,68176164077632),(184,869295894830301224),(188,1148557009375207615),(193,10335994003),(204,1139543211976884264),(206,10330361345905977884689),(208,2109625640724032447088760203673608),(209,106115221455005),(212,16175145000),(216,12617973907),(217,76473708499932007080329256),(219,16980050077),(220,9150413791618904105021),(224,9408979013657022939356),(229,16711622839),(230,12953559197),(231,567611759503734256304188192345529577177117),(232,16711622696),(233,12953526312),(235,12416639016),(245,12617678885),(246,1117019159479066729),(247,113812809334916),(250,309517653216830649460676886550),(253,138546787582048),(257,8053899350),(258,4169256924873459286047),(261,824254949747769384),(262,855784545185751080),(266,12349120552),(270,2031716),(271,96218475716648),(274,127004801294376),(278,819286),(279,140754468741305),(280,314474553079777626238512078879),(286,14020088508101261893661),(290,15101280465),(291,314471832996706020120186093616),(294,8560118003803140194344),(295,8560118009300832550952),(302,38085258954455229361668140),(310,107598678058756990325628973),(314,130870204740245898366582796),(333,16107044928),(334,13208377720165559361615),(337,881489780646695517812570234948),(339,477902587829124472164515381380),(372,2398346975799809409055),(374,132503030603816),(383,262463237633895815541051154436),(391,16711139414),(413,314474553079768619039928582175),(421,9150666052579048063017),(428,981889732597473426),(485,106115691282591),(486,140200686117036),(492,1835129),(496,1842008532686258180),(521,1441187618577842207),(524,111225344864159681416273961),(525,3911115110478942609412),(529,38387896246749454301323311),(530,10469974044),(533,178125984538628),(539,9445872508401713119451),(554,16711688304),(555,1148554810285105300),(564,15053020595190753755202),(569,2576145825548512433942821435940895),(571,10920981455571303841809),(583,126941195970631135958433804),(584,16712015912),(586,2031840),(587,1711436585126035507),(589,140754602959008),(591,138554371768461),(597,15638257704),(623,9445881516151394803902),(625,8032601757908981983470255819898884),(662,129661795582611912733114394),(665,16643981409),(674,10920940892388331929607),(677,140202765910112),(681,1153060608935755995),(682,314473646385435442063478226985),(709,38388006967746293205229647),(745,139104932864184),(776,10330604571072852557832),(778,136354945024120),(793,17047486590),(799,943345372953688209717109497897),(803,13134644792563942072388),(817,1135039063399366828),(830,13503584177088541343790),(839,9408884439712303276198),(845,15100780691),(858,279807395833728110513388732462),(905,1657456611449176112),(944,544994935452770372),(946,1022563257273840241868556894227),(947,1787965337157812228),(964,1769972931565568044),(969,3449113),(972,3547417),(978,3547421),(981,3514655),(982,3547423),(992,3481897),(994,3547433),(995,1135012671898640540),(1019,68009752068149049088393352),(1028,3547457),(1032,3318085),(1065,1396163716931960851),(1068,13208337187768711651407),(1070,1044949473967538311),(1075,3416421),(1076,3449189),(1077,3481957),(1082,3481959),(1096,3481969),(1100,36574286156377732552196128),(1105,38388006967746293205024828),(1145,1148554809277931665),(1185,1441214007528095761),(1190,1148541615004549255),(1210,37782916774043986040168465),(1248,1148550411634614448),(1271,15101173908),(1275,299616552193046385068060434461),(1301,2150098843603716459575852614696964),(1320,15100780677),(1326,11806208974138932191261),(1335,3383607),(1338,3416445),(1344,855785096552194183),(1345,3383679),(1350,17113595990),(1357,9150310206077084893214),(1372,1843405),(1378,140204712927420),(1394,262470492037476332793191841836),(1399,125732897434907099368128553),(1412,1148557009308385505),(1415,3383655),(1420,136905372737720),(1422,633901471333153050184327495877),(1433,126035128889807458127020068),(1458,111225787599531549271793705),(1461,1143994579432841342),(1467,126035128867289459990233148),(1471,633901471333153050184327495884),(1480,3547447),(1483,107598678099293235598630948),(1485,126035128889807458127282244),(1490,11437445230550092947487),(1501,9150598493084864209016),(1503,4611978784842451255318),(1510,14020088513050473963612),(1521,1441220604597764125),(1524,13208364209366676987945),(1529,14093884496544566927454),(1533,314470925933374897526839713823),(1534,1148550411231936732),(1540,279807698323495988993156718633),(1565,11806479219254303727645),(1567,2576175539736601708340870654853168),(1571,9372026932528314458153),(1576,38387453479834795660148768),(1579,1441187619047702557),(1581,864776898751414333),(1586,16980385940),(1599,131956026753228),(1604,206716307046501),(1616,1117018059497611305),(1624,108202698242202934377373737),(1627,936862535100989575),(1632,1076487869727113412),(1648,14020097521898996146236),(1650,14020088509750529450013),(1660,933438225492970886117168898080),(1663,124826276857169123924820030),(1675,10920940921525859852293),(1692,13208332683068297371689),(1709,4868352777064012446959420474491016),(1712,123709689569415),(1713,37783101313557161721536541),(1721,15385156583353502965820),(1729,1441187618913443871),(1747,1605725),(1752,1117016417478754424),(1759,38388006967746293205286972),(1770,7637744768021773295752),(1785,38387564200851427920691238),(1791,8301967182756440096913),(1796,262472305979671133941301526556),(1815,10920981455571303825425),(1820,14020088509751603200059),(1841,14905446628856175190060),(1856,107598678058758090038738980),(1872,38388006967746293205286953),(1873,9150409306713055330424),(1876,9150598493085333971064),(1882,12885893184),(1888,108203030288100962167349295),(1892,13577312604388730724400),(1893,9408956494009484279928),(1897,126036604642849102045700197),(1900,136351723798648),(1914,1153045214430617759),(1921,1693422187489140777),(1926,115457101755155196991250463),(1931,1116971880478482441),(1935,16980336836),(1939,408555275982403930960687833136),(1944,72846562295392469364818062),(1970,127557309071495),(1975,111225344864161882050142253),(1985,1013430326641557663),(1987,14020097521898996146268),(1997,17046683745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743082 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x15406582af1e4d 0x190c36d866d01e2 0x1c005800513a6 0x156001803303a2) (w 0x19b437c80530029 0x16fc00285f50db6 0x93c2d8885c80a7 0x74424880710dee)) (q (w 0x3c401182af00aa 0x14c1ad836706f6 0x240c211805f124a 0x1b6c32180950bea) (w 0x2c37c89d313ae 0xcc0b281d1000a 0x5940458003000e 0x65c0a6400b8066))) (q (q (w 0x2752011c015000a 0x1b8c003800b0116 0x26c2005c1650066 0x1c0b2800b0116) (w 0x7c2e9400b8066 0x166c0fd8135005e 0x2c003808702ca 0x15740e28000803f)) (q (w 0x1bc3fb4001839a 0x1d2017c4f50136 0x37546ff80a301a6 0x3a44f78ea918fe) (w 0x1a7427a8f83005e 0xce0b28087000a 0x30fc44a8153007d 0x2bba01fc0050d5a)))) (q (q (q (w 0x14dc2648b9b0cd6 0x3aa463f85b5014a 0x28bc34e8427085a 0x3e0c0028ca1010e) (w 0x232029c00302ca 0x3aa42d1825b0cc6 0x1340c48191028e 0x3e0c029845b0096)) (q (w 0x59400c87050d3a 0x1404388f1058e 0x15600180090022 0x1ab401f8d731119) (w 0xfe00286430db6 0x38ba02ac44d00a9 0x3e1c46187c503d6 0x27bc75485b50a6e))) (q (q (w 0xfc265805501d2 0x23c40d28069058e 0xfec20584030066 0x24dc0028ca10032) (w 0x59400089170046 0x1660018087145e 0x40c0d8808501e5 0xcc07483f70796)) (q (w 0xb1c478802f805e 0x640438005055e 0x2ae4754403382ca 0x116c025804d0316) (w 0x113402a835900a6 0x5947c180870022 0x38bc0ec80ce8023 0x14dc7c388c30f8a))))) (q (q (q (q (w 0x3a44f78ea90b6a 0x1a401f84cb0022 0x1465088f1034a 0x28bc48b8023126e) (w 0x460018165010e 0xbe0b2802f0031 0xbc1718407014d 0x6402c80330022)) (q (w 0x245c0118a9b126e 0x28e44ee859b0002 0x5940058a4300c6 0x1c00f8145145e) (w 0x2752008c003010e 0x5144e989d700c6 0x1b8c00f800b000e 0x24b200cc0030022))) (q (q (w 0x540028a270462 0x18c487402f8006 0xbc00081451222 0x59400c875901f6) (w 0x2c00f80110dc6 0x24c4031892e8067 0x3ec01780330046 0x1b8c00f800b028a)) (q (w 0x59400880190eb2 0x2ac0ae8ea08023 0x1b8c0738759137a 0x444e289b11376) (w 0x5942cd80070016 0xc0438015000a 0x1ad47b78048800f 0x5fc09981310526)))) (q (q (q (w 0x10fc3d6889102fa 0x2fec6f988d1119a 0x28e40f6866d1e1a 0x27e45218321000a) (w 0x6dc48b802b145e 0x40409a83b50b02 0x75c10a81b3126e 0x5942cd81fb000e)) (q (w 0x2e0018015010e 0x75c0b2809d008d 0x166c0fd800b000e 0x72005c08702ca) (w 0x91463f8011885a 0x1434e85531dea 0x6600181650ab6 0x444151861117e5))) (q (q (w 0x1e644338a8301ae 0x22344458c65084e 0x91420c8f1f112a 0xac2ad80150996) (w 0x143368165000e 0x16d45dd8f64803b 0x39434e834b008e 0x27e45178a3908e6)) (q (w 0x1c002800b1942 0x166c0fd855b026a 0x7e001808702ca 0x7c27a8f170039) (w 0x2c6508a2f1472 0x166c0fd8135000a 0x76001808702ca 0x302435f85150aa9)))))) (q (q (q (q (q (w 0x19b41628015048e 0x2ea00fc5bf000a 0x594632811d0222 0x3d94213801f0c82) (w 0x64023801d0b62 0x28bc51c847301ca 0x4d40038ca113f2 0x1434e800b0696)) (q (w 0x5942cd808703f6 0x18440ac40198006 0x225444580690f32 0x132c27a841911e2) (w 0x394089866d0056 0x27e45178a3908e6 0x35c09a80051942 0x2400380190132))) (q (q (w 0x21c0fd8015008e 0xc00581650b36 0xcc4540885c8013 0x1ffc28a8cfe803b) (w 0x741d18c5107e2 0x39408980190012 0x28e41a5866d08e6 0xac51789f90d3a)) (q (w 0x328409a82c5000e 0x5402380050016 0x5942cd808703f6 0x2600386eb0006) (w 0x28e410683a31145 0x59c75184ab027a 0x6e419d8937004a 0x28bc00a800507ca)))) (q (q (q (w 0x8540048705010e 0x2e001800703ae 0xd6c4648ed30195 0x1b6c37c8dbf17e6) (w 0x28bc00280090c86 0x1a00cc003010e 0x82c0b8401d8dd6 0x24dc1e88ea3041a)) (q (w 0x7451c80190b02 0x21c00a800b13ba 0x2e00381d7042a 0xdcc4ee8a9b0111) (w 0x24dc1ad81251c12 0x15e42c08ce11f0e 0x3a842c585bf0c7e 0x540b2859b0cda))) (q (q (w 0x1b6c4fc8a43000e 0x21c51780090c86 0xc002800b1942 0x1400e8a38800b) (w 0x1600386e5010e 0xd6c1ec8ac51429 0x284c4db89291b06 0x702003c521000a)) (q (w 0x28541ec85930ab6 0x148400280031426 0x32244588809000e 0x2844004c21d0bee) (w 0x288403081988017 0x147c00540158a3e 0x645848a208033 0x29540058a57002a))))) (q (q (q (q (w 0x2600280030012 0x73c24380270855 0x283c3218647172e 0x398c2c9881101aa) (w 0x315c67c826d1252 0x316c0d38be314ba 0xf9450a804f1212 0x282c36d87050b7e)) (q (w 0x229c43388b11012 0x2400285f71912 0x148c50289b7043a 0x193c1b881f48017) (w 0x2bc24f80be802b 0x4141768b1d0d7a 0x13cc0d481c900f2 0x2c50840198006))) (q (q (w 0x7d200ec5210017 0x35200fca4f0c86 0x3cc4f78039129a 0x8e528869b021e) (w 0x64765842d1ec9 0x13cc06a81a90936 0x2f41d6801f0e86 0x245c1b983e5126e)) (q (w 0x143828a570046 0x216429d808e8033 0x2c3c5998b7709a6 0x1ffc400803712ea) (w 0xdcc2df89430592 0xc200fc6430bea 0x1c400f88f109ea 0x354527803901d2)))) (q (q (q (w 0x245c00c80a10b26 0x1c1410e80ef0046 0x41c52b8a430012 0x14005801d138a) (w 0x1484002806a8013 0x2476c80090017 0x1450a4009800a 0x282437380198a42)) (q (w 0x185200ec5210012 0x2400e8a39000a 0x32c10f813e8013 0x124403b8057049a) (w 0x29640e880df0dc6 0x3ba00ec0050012 0x240e88a151632 0x1f1c6ad401f800a))) (q (q (w 0x5243af810f04f2 0x1bdc06780cb00b6 0x1b8c1f2849100ee 0x1c1400481d101be) (w 0x1401a801f003a 0x294a00ec0090dc2 0x7e0028a251632 0x2600486e50039)) (q (w 0x191c14e808f172d 0x6452b401d8c86 0x148c2994023800a 0xbe0bc8122804b) (w 0x1400485210229 0x3b2c2c780108063 0xbc06a81a909e6 0x1b9c011800913ba))))))) (q (q (q (q (q (q (w 0x8c0188a4f1442 0x8f40e74011804a 0x2475a402f94ea 0x8c036801a8063) (w 0xf40b7403383a6 0x216433786a4806f 0xbc29d85410836 0x1d845cb8ec1004e)) (q (w 0x219c32186d50b7e 0x22444528b0f114e 0x2a343008c89115a 0x281c4db8a0b1212) (w 0x134c247403d8006 0xfe32485410106 0x747608541005d 0x369a024c5bf10ce))) (q (q (w 0xef4196404b884e 0x12c01784970426 0x191c02488791722 0x34453a88670c86) (w 0x17434780ac805f 0x126112844d0212 0x191c026c4270a0d 0x2b94026803e80a7)) (q (w 0x21a445f823d19ca 0x13614e805310d6 0x15ec5e6852d1181 0x14e27e86fb0266) (w 0x125401b85210079 0x9400480310066 0x38e2018c0230022 0x32dc6d8403386ce)))) (q (q (q (w 0x12c029804d0b5a 0x28bc36d8a43084e 0xde00188711422 0x2041f0812f02a9) (w 0xf6572846906f6 0xf2025c53b00a5 0x1e9445f803f0066 0x191c436886b10d2)) (q (w 0x190c36d8a43006e 0x21c414e804b0076 0xde0018a2f1422 0x1b6c32384290039) (w 0xfc0f38ae4803b 0x9d2014c07f0052 0x9c572837b0582 0x22fc01980290852))) (q (q (w 0x74436886b10d2 0x3b0401b807f00ca 0x16fc0178871053a 0x190c36d8a43028a) (w 0x41c00688f1034a 0x3a403880d7138a 0x2844025869d0072 0x1b448b80411536)) (q (w 0x4d401189dd03a6 0x28bc00480251442 0x7600180110062 0xa603884ab0091) (w 0xa451c81ed0039 0x3ec01c811701d2 0x343a380110d3a 0x27740e980251442))))) (q (q (q (q (w 0x3601880230012 0x32008c4ff0ec9 0x2782006c0230dd2 0x24006801d8dc2) (w 0xb40744009800a 0x1b840e88035019e 0x1400680090922 0x3600286328013)) (q (w 0x9600483ad0219 0xa633583a309bd 0x2e2016c0051f35 0xbf41d582af0a8a) (w 0x214c194832b0d7a 0x2e440ee86410c9a 0x1eec4328e810b96 0x2fa4028842710f2))) (q (q (w 0x2dfc36d866b1982 0x83c1178ab90042 0x28f44f085f90b7e 0x115400f87550c52) (w 0x41c00c8a570dc6 0x28cc5008a4b1392 0x289450a8a5309e6 0x140018009005a)) (q (w 0x295c0e5801e805f 0x14016802f0032 0x2400181608033 0xf642a5801f81de) (w 0x5c494402d8032 0xdcc44c89f70586 0x242430286d71426 0x26dc5088045140e)))) (q (q (q (w 0x5e0018009000a 0x1d0c24d81950a42 0x4aa017c6e1009e 0xbfc3c9806701ba) (w 0x1ec17480151006 0x241b983ad14ba 0x22140988788802b 0x34e428a867d02fa)) (q (w 0x21d43d58cb117d2 0x17e45d287f10fe6 0xae415889c11472 0x41c5178a43055e) (w 0xc0048005075a 0x29bc5d280428063 0xeb401883e90ffe 0x1d0c24d8195126e))) (q (q (w 0xf9408c8a5506e6 0xc600486e1122e 0x3cc40c1816b03dd 0x1a1c0c281870302) (w 0x164c5fe8db10162 0xc43a1849b0dc2 0x65400b802f138a 0x1d0c370849b009e)) (q (w 0x68200bc02d0032 0x1b84527402f80d2 0x6400b8a0f0a42 0x1ae41418102802f) (w 0x3d41e683f907fa 0x2ff46d880b10d0e 0x13cc37089ef1d96 0x2e92018c7430936)))))) (q (q (q (q (q (w 0x1e3c53780510052 0x83c01880d7033a 0x71c51c88f10bf2 0x277408387050dce) (w 0x27145178a9b026a 0x1d0c370849b0a42 0x6400b829b022a 0xc004802d0b36)) (q (w 0x5e00c86e9000a 0x180c2fe86e3144d 0x6600180091942 0x6a014c29904b9) (w 0x2b14509401b803e 0xd6c2908005142a 0x4c21281a71132 0x32244588809000e))) (q (q (w 0x7ea003c21d0dae 0xc2cd8a571612 0x6434e8007000a 0x24ea003c009058a) (w 0x2ae4012800f1dea 0x2b140ca89c9147a 0x10dc6b081110b7a 0x11c2e9874b18ca)) (q (w 0x1b8c010807d0ab6 0x14162869d000e 0x2c003c0090006 0x3b62005c01b002e) (w 0x6c003800b000a 0x72c2e9400b802e 0x5c003800b0042 0x104c07640078036)))) (q (q (q (w 0x166c00b82c5136e 0x202461d85210012 0x2400b8f031162 0x9c764841a8017) (w 0x20145bb8b331122 0x30ec29d85411002 0x43c48b83731ac6 0x290c51780390c86)) (q (w 0x1a740058a57001f 0x5c00382c50032 0x1400180090036 0x25c08789088017) (w 0x28541018a0708ae 0xc00486ed0d3a 0x4c49d401f800a 0x25c107891b040a))) (q (q (w 0x51451989c9147a 0x4e0018009000a 0x1a447b88f311a5 0x243c48081a1004a) (w 0x289a010c0090dc6 0xc0808025002a 0x26ec04b89bc802b 0x960018009028a)) (q (w 0xc49688f311d1 0x7d40ee8028804f 0x25c5998b651d92 0x4ac03480270c86) (w 0x940838bbf002a 0x20143c988910e26 0xdcc61d88011006 0x35c08781950042))))) (q (q (q (q (w 0x4c39f84570936 0x51400586e3003e 0x6c16280190d3a 0x240028017000e) (w 0x13c62d88988017 0xf9400c8a110daa 0x4e004802b058a 0x8c0098521001d)) (q (w 0x6c16280190d3a 0x240058017000e 0x1e00586e50006 0x2e24a859b00e6) (w 0x345c0ee80d91455 0xb1c717819d08ee 0x10407f81c711ca 0x5c00c8127142a))) (q (q (w 0x2424505822d0b36 0x125400389cf0002 0x29d401980050012 0x22c445387990f8a) (w 0x432189091e06 0x5c4e7822d136e 0x1b540a28495000e 0x246a005c0090016)) (q (w 0x1400489e10002 0x1ac290800a801f 0x1d9a005c521000a 0x77417f84e30022) (w 0x1f0471784771a2e 0x27143c7879514de 0xec37482c7033a 0x35c07488f10202)))) (q (q (q (w 0x10401c81c71536 0x28bc521859b0032 0x2844000891713f2 0x125400389dd14ae) (w 0x2400580170d3a 0xc3c000c003000a 0x1c00e4003800a 0x2005c0050002)) (q (w 0xbc47a40118dc2 0x1b8c51e8019188e 0x33c06b86e51392 0x24ec0cb803501ce) (w 0x4005875901f6 0x3c00b869d0006 0x240038011001a 0xa9c0a14003800a))) (q (w 0x4dc00181c716d6 0x37c3ac80cb02d6 0x4401a800d0346 0x14000800b01ce) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  intro h12 h28 h44 h64 h76 h100 h106 h107 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743082 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,Z4101,Z932,Z932⟩,Z1644,Z2658⟩,⟨⟨Z261,Z3816,Z261,Z261⟩,(R u85 Z1108 85),(R u37 Z1906 37),Z2837⟩,⟨⟨(R u12 Z519 12),Z3945,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1256,(R u57 Z2083 57),(R u57 Z3118 57)⟩,⟨⟨Z753,(R Z4024 u107 107),Z753,Z753⟩,Z1529,Z2401,Z3375⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,Z4138,Z970,Z970⟩,(R u37 (R u1 Z1678 1) 37),Z2686⟩,⟨⟨Z334,Z3841,Z334,Z334⟩,(R u85 Z1159 85),Z1957,Z2863⟩,⟨⟨(R u12 Z570 12),Z3964,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1341,(R u44 (R u12 Z2233 12) 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u12 Z784 12),Z4042,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1550,(R Z2459 u64 64),Z3454⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1029,Z4155,Z1029,Z1029⟩,Z1783,Z2753⟩,⟨⟨Z403,Z3878,Z403,Z403⟩,Z1198,(R u101 Z1997 101),(R u57 Z2916 57)⟩,⟨⟨Z656,Z3983,Z656,Z656⟩,Z1433,Z2349,Z3297⟩,⟨⟨Z813,Z4060,Z813,Z813⟩,Z1572,Z2511,Z3512⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3767,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1068 85),(R (R u100 Z1870 100) u108 108),Z2797⟩,⟨⟨(R u12 Z473 12),Z3904,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1221,(R u100 Z2044 100),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z706,Z4004,Z706,Z706⟩,Z1504,Z2370,Z3317⟩,⟨⟨Z898,Z4078,Z898,Z898⟩,Z1601,(R Z2593 u122 122),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R Z4126 u107 107),Z941,Z941⟩,Z1649,(R Z2670 u36 36)⟩,⟨⟨Z287,Z3825,Z287,Z287⟩,Z1129,(R u37 Z1911 37),Z2841⟩,⟨⟨Z525,(R Z3951 u107 107),Z525,Z525⟩,(R Z1310 u28 28),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R Z3179 u64 64)⟩,⟨⟨Z771,Z4028,Z771,Z771⟩,Z1536,Z2408,Z3401⟩⟩,⟨⟨⟨Z61,Z3674,Z61,Z61⟩,⟨Z985,Z4142,Z985,Z985⟩,Z1731,(R u100 Z2690 100)⟩,⟨⟨Z346,Z3860,Z346,Z346⟩,(R u85 Z1170 85),(R u37 Z1961 37),(R Z2883 u64 64)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z3971 u107 107),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2281 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u12 Z790 12),Z4046,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1557,Z2471,Z3462⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3742,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1037,Z4159,Z1037,Z1037⟩,(R u100 Z1797 100),Z2767⟩,⟨⟨(R u1 Z408 1),Z3882,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1202,Z2009,(R u57 Z2924 57)⟩,⟨⟨(R Z670 u69 69),Z3987,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1443 u76 76),(R Z2354 u42 42),Z3301⟩,⟨⟨(R Z824 u76 76),Z4064,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1580,Z2560,Z3519⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3778,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1077 21),(R u37 (R Z1888 u5 5) 37),Z2804⟩,⟨⟨(R u106 Z495 106),Z3910,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1225,(R u100 Z2048 100),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z717,Z4010,Z717,Z717⟩,Z1511,(R u106 Z2374 106),Z3322⟩,⟨⟨Z903,Z4086,Z903,Z903⟩,(R Z1627 u28 28),(R Z2616 u59 59),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z946,(R Z4130 u107 107),Z946,Z946⟩,Z1655,Z2678⟩,⟨⟨(R Z298 u69 69),Z3829,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1140 21),(R u101 Z1933 101),Z2851⟩,⟨⟨Z550,Z3955,Z550,Z550⟩,Z1326,(R u44 Z2171 44),Z3183⟩,⟨⟨Z775,Z4032,Z775,Z775⟩,Z1540,Z2417,Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z995,Z4146,Z995,Z995⟩,(R u100 Z1751 100),Z2695⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,Z1187,(R u37 Z1971 37),Z2900⟩,⟨⟨Z621,Z3975,Z621,Z621⟩,(R Z1388 u89 89),(R u101 Z2311 101),(R Z3237 u59 59)⟩,⟨⟨(R u12 Z795 12),Z4050,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1561,Z2481,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3749,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1041,Z4163,Z1041,Z1041⟩,(R u100 Z1848 100),Z2776⟩,⟨⟨(R u65 Z437 65),Z3886,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,Z2025,(R u57 Z2928 57)⟩,⟨⟨Z689,Z3992,Z689,Z689⟩,(R u21 Z1452 21),Z2359,Z3305⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4070,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1585,Z2567,Z3525⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3786,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1083 21),(R u101 Z1892 101),Z2813⟩,⟨⟨(R u106 Z505 106),Z3915,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1229,Z2052,(R u123 Z3083 123)⟩,⟨⟨Z721,Z4014,Z721,Z721⟩,Z1515,Z2385,Z3328⟩,⟨⟨Z921,Z4090,Z921,Z921⟩,(R (R Z1631 u28 28) u64 64),(R Z2643 u113 113),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z959,Z4134,Z959,Z959⟩,Z1659,Z2682⟩,⟨⟨(R Z323 u5 5),Z3835,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1144 21),(R u101 Z1937 101),Z2856⟩,⟨⟨(R (R Z563 u76 76) u107 107),Z3959,(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,(R (R Z1337 u89 89) u122 122),(R u44 Z2179 44),Z3204⟩,⟨⟨Z779,Z4036,Z779,Z779⟩,Z1544,(R Z2434 u107 107),Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1014 u28 28),Z4151,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u106 Z1755 106),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z396,Z3874,Z396,Z396⟩,Z1193,(R u101 Z1986 101),Z2909⟩,⟨⟨(R Z644 u5 5),Z3979,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1425,Z2332,Z3293⟩,⟨⟨Z806,Z4056,Z806,Z806⟩,Z1566,Z2485,Z3501⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3757,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1061 85),Z4167,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R (R u100 Z1865 100) u108 108),Z2791⟩,⟨⟨(R u12 Z460 12),Z3900,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1217,(R Z2033 u36 36),(R u57 Z2950 57)⟩,⟨⟨Z697,Z4000,Z697,Z697⟩,(R u85 Z1487 85),(R u106 Z2366 106),Z3309⟩,⟨⟨Z883,Z4074,Z883,Z883⟩,Z1589,(R (R Z2588 u113 113) u122 122),Z3545⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3792,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1104 85),(R u101 Z1898 101),Z2824⟩,⟨⟨(R u12 Z515 12),Z3941,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u57 Z1242 57),Z2057,(R u57 Z3106 57)⟩,⟨⟨Z745,Z4018,Z745,Z745⟩,Z1519,Z2394,Z3338⟩,⟨⟨Z926,Z4097,Z926,Z926⟩,Z1638,Z2651,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z933,Z4102,Z933,Z933⟩,Z1645,Z2660⟩,⟨⟨Z262,Z3817,Z262,Z262⟩,(R u85 Z1109 85),(R u37 Z1907 37),Z2838⟩,⟨⟨(R u12 Z520 12),Z3946,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1288,(R Z2086 u42 42),(R u57 Z3124 57)⟩,⟨⟨Z754,Z4025,Z754,Z754⟩,Z1530,Z2402,Z3384⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,Z4139,Z971,Z971⟩,(R u101 (R u65 Z1692 65) 101),(R u100 Z2687 100)⟩,⟨⟨Z335,Z3854,Z335,Z335⟩,(R u85 Z1167 85),Z1958,Z2872⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z3965,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,Z1352,(R u44 (R u12 Z2242 12) 44),(R Z3210 u122 122)⟩,⟨⟨Z785,Z4043,Z785,Z785⟩,Z1553,Z2464,Z3456⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1030,Z4156,Z1030,Z1030⟩,Z1785,Z2764⟩,⟨⟨Z404,Z3879,Z404,Z404⟩,Z1199,(R u101 Z1998 101),(R u57 Z2917 57)⟩,⟨⟨Z657,Z3984,Z657,Z657⟩,Z1435,(R Z2350 u42 42),Z3298⟩,⟨⟨Z818,Z4061,Z818,Z818⟩,Z1573,Z2541,Z3514⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3774,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1069 85),(R u37 Z1873 37),Z2801⟩,⟨⟨Z476,Z3905,Z476,Z476⟩,Z1222,Z2045,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z707,Z4006,Z707,Z707⟩,Z1506,Z2371,Z3318⟩,⟨⟨Z899,(R Z4083 u107 107),Z899,Z899⟩,Z1605,Z2594,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R Z4127 u107 107),Z943,Z943⟩,Z1650,Z2675⟩,⟨⟨Z288,Z3826,Z288,Z288⟩,(R u21 Z1130 21),(R u37 Z1912 37),Z2842⟩,⟨⟨Z528,Z3952,Z528,Z528⟩,(R Z1311 u28 28),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R Z3180 u64 64)⟩,⟨⟨Z772,Z4029,Z772,Z772⟩,Z1537,Z2411,Z3408⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,Z4143,Z988,Z988⟩,(R (R Z1734 u36 36) u42 42),Z2691⟩,⟨⟨(R Z348 u69 69),Z3861,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1171 85),(R u37 Z1962 37),(R Z2884 u64 64)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z3972,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2287 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z791,Z4047,Z791,Z791⟩,Z1558,Z2475,Z3465⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3743,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1038,Z4160,Z1038,Z1038⟩,(R u100 Z1798 100),Z2768⟩,⟨⟨(R u1 Z415 1),Z3883,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1204,Z2011,(R u57 Z2925 57)⟩,⟨⟨Z671,Z3988,Z671,Z671⟩,(R Z1445 u76 76),(R Z2355 u42 42),Z3302⟩,⟨⟨Z830,Z4065,Z830,Z830⟩,Z1582,Z2562,Z3521⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3780,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1078 21),(R u101 Z1889 101),Z2806⟩,⟨⟨Z502,Z3911,Z502,Z502⟩,Z1226,(R u100 Z2049 100),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z718,Z4011,Z718,Z718⟩,Z1512,Z2375,Z3325⟩,⟨⟨Z904,Z4087,Z904,Z904⟩,(R (R Z1628 u28 28) u64 64),(R Z2618 u59 59),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,(R Z4131 u107 107),Z954,Z954⟩,Z1656,(R u100 Z2679 100)⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,(R u21 Z1141 21),(R u101 Z1934 101),Z2852⟩,⟨⟨Z555,Z3956,Z555,Z555⟩,Z1328,(R u44 Z2172 44),(R Z3184 u64 64)⟩,⟨⟨Z776,Z4033,Z776,Z776⟩,Z1541,Z2418,Z3434⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1010 u28 28),Z4147,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R u106 (R u100 Z1752 100) 106),Z2700⟩,⟨⟨Z376,Z3866,Z376,Z376⟩,Z1189,(R u37 Z1972 37),Z2906⟩,⟨⟨Z622,Z3976,Z622,Z622⟩,Z1421,(R u101 Z2317 101),(R Z3261 u125 125)⟩,⟨⟨(R u12 Z796 12),Z4051,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1562,(R Z2482 u108 108),Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3752,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1044 21),Z4164,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u100 Z1851 100),Z2777⟩,⟨⟨(R u65 Z443 65),Z3896,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1214,Z2027,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z691,(R Z3997 u107 107),Z691,Z691⟩,(R u21 Z1462 21),(R u106 Z2361 106),Z3306⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4071,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1586,Z2579,Z3528⟩⟩,⟨⟨⟨Z179,Z3787,Z179,Z179⟩,(R u21 Z1085 21),(R u101 Z1894 101),Z2814⟩,⟨⟨(R Z506 u76 76),Z3916,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1230,(R u100 Z2054 100),(R u123 Z3085 123)⟩,⟨⟨Z723,Z4015,Z723,Z723⟩,Z1516,Z2388,Z3331⟩,⟨⟨Z923,Z4092,Z923,Z923⟩,(R (R Z1632 u28 28) u64 64),Z2647,Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3651,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z962,Z4135,Z962,Z962⟩,(R u37 (R u1 Z1666 1) 37),(R u100 Z2683 100)⟩,⟨⟨Z331,Z3837,Z331,Z331⟩,Z1154,(R u101 Z1939 101),Z2858⟩,⟨⟨(R u12 Z566 12),Z3960,(R u12 Z566 12),(R u12 Z566 12)⟩,(R (R Z1338 u89 89) u122 122),Z2181,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z780,Z4037,Z780,Z780⟩,Z1545,Z2435,Z3445⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨(R Z1015 u28 28),Z4152,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u106 Z1758 106),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z400,Z3875,Z400,Z400⟩,Z1194,(R u101 Z1987 101),Z2910⟩,⟨⟨Z645,Z3980,Z645,Z645⟩,Z1427,Z2339,Z3294⟩,⟨⟨Z807,Z4057,Z807,Z807⟩,Z1569,(R Z2486 u108 108),Z3508⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R (R u100 Z1866 100) u108 108),Z2793⟩,⟨⟨(R u12 Z462 12),Z3901,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1218,(R Z2034 u36 36),(R u57 Z2951 57)⟩,⟨⟨Z701,Z4001,Z701,Z701⟩,Z1500,(R u106 Z2367 106),Z3310⟩,⟨⟨Z894,Z4075,Z894,Z894⟩,Z1591,(R (R Z2589 u113 113) u122 122),Z3550⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3793,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1105 85),(R u101 Z1901 101),Z2829⟩,⟨⟨(R u12 Z516 12),Z3942,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u57 Z1245 57),Z2061,(R u57 Z3111 57)⟩,⟨⟨Z746,Z4019,Z746,Z746⟩,Z1520,Z2395,Z3339⟩,⟨⟨Z927,Z4098,Z927,Z927⟩,Z1639,Z2652,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3617,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z934,(R Z4124 u107 107),Z934,Z934⟩,Z1646,Z2662⟩,⟨⟨(R Z272 u5 5),Z3820,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1111 85),(R u37 Z1908 37),Z2839⟩,⟨⟨(R u12 Z521 12),Z3947,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1293,(R u106 Z2161 106),Z3158⟩,⟨⟨Z756,Z4026,Z756,Z756⟩,Z1532,Z2404,Z3395⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z972,Z4140,Z972,Z972⟩,(R u101 (R u65 Z1698 65) 101),Z2688⟩,⟨⟨Z344,Z3858,Z344,Z344⟩,(R u85 Z1168 85),(R u37 Z1959 37),(R Z2880 u64 64)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z3966,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R (R Z1363 u28 28) u59 59),Z2276,Z3211⟩,⟨⟨(R u12 Z788 12),Z4044,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1554,Z2465,Z3458⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1032,Z4157,Z1032,Z1032⟩,(R Z1787 u36 36),Z2765⟩,⟨⟨Z405,Z3880,Z405,Z405⟩,Z1200,(R u101 Z1999 101),(R u57 Z2918 57)⟩,⟨⟨(R Z666 u69 69),Z3985,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1438,(R Z2351 u42 42),Z3299⟩,⟨⟨Z819,Z4062,Z819,Z819⟩,Z1574,Z2542,Z3515⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3775,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1073 85),(R u37 Z1875 37),Z2802⟩,⟨⟨Z491,(R Z3908 u107 107),Z491,Z491⟩,Z1223,Z2046,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z709,Z4008,Z709,Z709⟩,Z1507,(R u106 Z2372 106),Z3319⟩,⟨⟨Z901,(R Z4084 u107 107),Z901,Z901⟩,Z1606,Z2604,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z944,(R Z4128 u107 107),Z944,Z944⟩,Z1653,(R u100 Z2676 100)⟩,⟨⟨(R Z294 u69 69),Z3827,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1131 21),(R u37 Z1913 37),Z2849⟩,⟨⟨Z531,Z3953,Z531,Z531⟩,(R Z1312 u28 28),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R Z3181 u64 64)⟩,⟨⟨Z773,Z4030,Z773,Z773⟩,Z1538,Z2412,Z3428⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,Z4144,Z989,Z989⟩,(R u106 (R u100 Z1749 100) 106),(R u100 Z2692 100)⟩,⟨⟨(R Z350 u69 69),Z3862,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1180,(R u37 Z1969 37),(R Z2885 u64 64)⟩,⟨⟨Z618,Z3973,Z618,Z618⟩,(R Z1367 u59 59),Z2299,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z793,Z4048,Z793,Z793⟩,Z1559,Z2476,Z3467⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1039,Z4161,Z1039,Z1039⟩,(R u100 Z1801 100),Z2770⟩,⟨⟨Z429,Z3884,Z429,Z429⟩,Z1205,Z2019,(R u57 Z2926 57)⟩,⟨⟨Z681,Z3990,Z681,Z681⟩,(R Z1446 u76 76),(R u106 Z2356 106),Z3303⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4066,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1583,Z2563,Z3522⟩⟩,⟨⟨⟨Z173,Z3783,Z173,Z173⟩,(R u21 Z1080 21),(R u101 Z1890 101),Z2811⟩,⟨⟨(R u106 Z503 106),Z3913,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1227,(R u100 Z2050 100),Z3052⟩,⟨⟨Z719,Z4012,Z719,Z719⟩,Z1513,Z2379,Z3326⟩,⟨⟨Z906,Z4088,Z906,Z906⟩,(R (R Z1629 u28 28) u64 64),(R Z2619 u59 59),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,(R Z4132 u107 107),Z956,Z956⟩,Z1657,Z2680⟩,⟨⟨Z305,Z3832,Z305,Z305⟩,(R u21 Z1142 21),(R u101 Z1935 101),Z2853⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z3957,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,Z1331,(R u44 Z2175 44),Z3199⟩,⟨⟨Z777,Z4034,Z777,Z777⟩,Z1542,Z2424,Z3436⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3706,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1011 u28 28),Z4149,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u106 (R u100 Z1753 100) 106),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z378,Z3868,Z378,Z378⟩,Z1190,(R u37 Z1974 37),Z2907⟩,⟨⟨(R Z639 u5 5),Z3977,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1422,(R (R Z2325 u105 105) u125 125),Z3291⟩,⟨⟨Z797,Z4052,Z797,Z797⟩,Z1563,(R Z2483 u108 108),Z3498⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3753,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4165,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u100 Z1856 100),Z2778⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3897,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1215,Z2031,(R u57 Z2947 57)⟩,⟨⟨Z692,(R Z3998 u107 107),Z692,Z692⟩,(R u85 Z1475 85),(R u106 Z2362 106),Z3307⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4072,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1587,Z2580,Z3534⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3789,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1102,(R u101 Z1895 101),Z2815⟩,⟨⟨Z512,Z3917,Z512,Z512⟩,Z1232,(R u100 Z2055 100),(R u123 Z3087 123)⟩,⟨⟨Z724,Z4016,Z724,Z724⟩,Z1517,Z2390,Z3333⟩,⟨⟨Z924,Z4095,Z924,Z924⟩,Z1635,Z2648,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3661,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z967,Z4136,Z967,Z967⟩,(R u37 (R u1 Z1672 1) 37),Z2684⟩,⟨⟨Z332,Z3839,Z332,Z332⟩,(R u85 Z1156 85),(R u101 Z1940 101),Z2859⟩,⟨⟨(R u12 Z567 12),Z3962,(R u12 Z567 12),(R u12 Z567 12)⟩,(R (R Z1339 u89 89) u122 122),(R Z2196 u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u12 Z782 12),(R Z4040 u107 107),(R u12 Z782 12),(R u12 Z782 12)⟩,Z1546,(R u44 Z2436 44),Z3446⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3721,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1026,Z4153,Z1026,Z1026⟩,Z1765,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z401,Z3876,Z401,Z401⟩,Z1195,(R u101 Z1995 101),Z2911⟩,⟨⟨Z647,Z3981,Z647,Z647⟩,Z1429,Z2343,Z3295⟩,⟨⟨Z811,Z4058,Z811,Z811⟩,Z1570,(R Z2487 u108 108),Z3509⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,(R u85 Z1064 85),(R (R u100 Z1868 100) u108 108),Z2794⟩,⟨⟨(R u12 Z470 12),Z3902,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1219,(R u100 Z2042 100),(R u57 Z2953 57)⟩,⟨⟨Z702,Z4002,Z702,Z702⟩,Z1501,(R u106 Z2368 106),Z3312⟩,⟨⟨Z896,Z4076,Z896,Z896⟩,Z1596,(R (R Z2591 u113 113) u122 122),Z3557⟩⟩,⟨⟨⟨Z247,Z3794,Z247,Z247⟩,(R u85 Z1106 85),(R u101 (R Z1904 u69 69) 101),Z2830⟩,⟨⟨(R u12 Z517 12),Z3943,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u57 Z1248 57),(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨⟨Z747,Z4020,Z747,Z747⟩,Z1521,Z2398,Z3341⟩,⟨⟨Z929,Z4099,Z929,Z929⟩,Z1640,Z2654,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3618,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z936,(R Z4125 u107 107),Z936,Z936⟩,Z1647,Z2665⟩,⟨⟨Z284,Z3823,Z284,Z284⟩,(R u85 Z1112 85),(R u37 Z1910 37),Z2840⟩,⟨⟨(R u12 Z522 12),Z3948,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1309 u28 28),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3178⟩,⟨⟨Z758,Z4027,Z758,Z758⟩,Z1533,Z2406,Z3399⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z979,Z4141,Z979,Z979⟩,Z1712,(R u100 Z2689 100)⟩,⟨⟨Z345,Z3859,Z345,Z345⟩,(R u85 Z1169 85),(R u37 Z1960 37),(R Z2881 u64 64)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z3967,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2278 37),Z3231⟩,⟨⟨(R u12 Z789 12),Z4045,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1556,Z2469,Z3460⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1036,Z4158,Z1036,Z1036⟩,(R Z1788 u36 36),Z2766⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,Z1201,(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨⟨(R Z669 u69 69),Z3986,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1441 u76 76),(R Z2352 u42 42),Z3300⟩,⟨⟨Z823,Z4063,Z823,Z823⟩,Z1579,Z2554,Z3517⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3776,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1879 37),Z2803⟩,⟨⟨(R u106 Z492 106),Z3909,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1224,Z2047,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z715,Z4009,Z715,Z715⟩,Z1510,(R u106 Z2373 106),Z3321⟩,⟨⟨Z902,Z4085,Z902,Z902⟩,Z1608,(R Z2615 u59 59),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,(R Z4129 u107 107),Z945,Z945⟩,Z1654,Z2677⟩,⟨⟨(R Z296 u69 69),Z3828,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),Z1931,Z2850⟩,⟨⟨Z538,Z3954,Z538,Z538⟩,(R Z1314 u28 28),(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3182 u64 64)⟩,⟨⟨Z774,Z4031,Z774,Z774⟩,Z1539,Z2416,Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3694,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,Z4145,Z990,Z990⟩,(R u100 Z1750 100),(R u100 Z2693 100)⟩,⟨⟨(R Z352 u69 69),Z3863,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1182,(R u37 Z1970 37),Z2899⟩,⟨⟨Z619,Z3974,Z619,Z619⟩,(R u123 Z1385 123),(R u101 Z2304 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u12 Z794 12),Z4049,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1560,Z2477,Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3747,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1040,Z4162,Z1040,Z1040⟩,(R Z1817 u107 107),Z2771⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1206,Z2021,(R u57 Z2927 57)⟩,⟨⟨Z687,Z3991,Z687,Z687⟩,(R u21 Z1449 21),Z2358,Z3304⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4069 u107 107),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1584,Z2565,Z3524⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3784,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1081 21),(R u101 Z1891 101),Z2812⟩,⟨⟨(R u106 Z504 106),Z3914,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1228,Z2051,(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨⟨Z720,Z4013,Z720,Z720⟩,Z1514,Z2382,Z3327⟩,⟨⟨Z920,Z4089,Z920,Z920⟩,(R Z1630 u64 64),(R Z2620 u59 59),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z957,Z4133,Z957,Z957⟩,Z1658,(R u100 Z2681 100)⟩,⟨⟨Z308,Z3833,Z308,Z308⟩,(R u21 Z1143 21),(R u101 Z1936 101),Z2855⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z3958,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,(R (R Z1336 u89 89) u122 122),(R u44 Z2177 44),Z3200⟩,⟨⟨(R u12 Z778 12),Z4035,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1543,Z2428,Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1013 u28 28),Z4150,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R u100 Z1754 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z379,Z3873,Z379,Z379⟩,Z1191,(R u101 Z1985 101),Z2908⟩,⟨⟨(R Z643 u5 5),Z3978,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1424,Z2329,Z3292⟩,⟨⟨Z805,(R Z4055 u107 107),Z805,Z805⟩,Z1565,(R Z2484 u108 108),Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1060 85),Z4166,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u100 Z1860 100),Z2790⟩,⟨⟨Z459,Z3899,Z459,Z459⟩,Z1216,(R Z2032 u36 36),(R u57 Z2948 57)⟩,⟨⟨Z694,Z3999,Z694,Z694⟩,(R u85 Z1481 85),Z2365,Z3308⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4073,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1588,Z2583,Z3540⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3791,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1103 85),(R u101 Z1896 101),Z2823⟩,⟨⟨(R u12 Z513 12),Z3940,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u57 Z1239 57),(R u100 Z2056 100),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z731,Z4017,Z731,Z731⟩,Z1518,Z2392,Z3337⟩,⟨⟨Z925,Z4096,Z925,Z925⟩,Z1636,Z2649,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z968,Z4137,Z968,Z968⟩,(R u37 (R u1 Z1677 1) 37),(R u100 Z2685 100)⟩,⟨⟨Z333,Z3840,Z333,Z333⟩,(R u85 Z1157 85),(R u101 Z1941 101),Z2860⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z3963,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R Z1340 u122 122),(R u44 (R u12 Z2230 12) 44),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u12 Z783 12),Z4041,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1547,Z2437,Z3447⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1027,Z4154,Z1027,Z1027⟩,Z1782,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z402,Z3877,Z402,Z402⟩,Z1197,(R u101 Z1996 101),(R u57 Z2915 57)⟩,⟨⟨Z648,Z3982,Z648,Z648⟩,Z1431,Z2345,Z3296⟩,⟨⟨Z812,Z4059,Z812,Z812⟩,Z1571,(R u57 Z2490 57),Z3510⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,(R u85 Z1066 85),(R (R u100 Z1869 100) u108 108),Z2796⟩,⟨⟨(R u12 Z471 12),Z3903,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1220,(R u100 Z2043 100),(R u57 Z2955 57)⟩,⟨⟨Z704,Z4003,Z704,Z704⟩,Z1503,Z2369,Z3314⟩,⟨⟨Z897,Z4077,Z897,Z897⟩,Z1598,(R (R Z2592 u113 113) u122 122),Z3563⟩⟩,⟨⟨⟨Z258,Z3797,Z258,Z258⟩,(R u85 Z1107 85),Z1905,Z2832⟩,⟨⟨(R u12 Z518 12),Z3944,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u57 Z1251 57),(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨⟨Z749,Z4021,Z749,Z749⟩,Z1527,Z2399,Z3353⟩,⟨⟨Z930,Z4100,Z930,Z930⟩,Z1643,Z2656,Z3614⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
