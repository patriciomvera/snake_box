import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 12819341473) (lf 62129454227497) (lf 3391859)) (node (lf 17044376608787) (lf 6241787981) (lf 140203907735759) (lf 10603749406)) (node (lf 1384489) (lf 5839151175) (lf 2056315) (lf 138551887888456)) (node (lf 12550840499) (lf 140202833862863) (lf 3383707) (lf 12550840499))) (node (node (lf 11342585993) (lf 1459208065542299714) (lf 132506789388489) (lf 3473791)) (node (lf 86440483642843358226989070) (lf 7449747535) (lf 141303419363537) (lf 1925155)) (node (lf 1532079) (lf 8120967241) (lf 14020088513050138345532) (lf 136354475212896)) (node (lf 12819259559) (lf 12986944728738600452128) (lf 3391797) (lf 12819259559))) (node (node (lf 82208726765350394861289480) (lf 118211393167559) (lf 1958123) (lf 10200834072)) (node (lf 10805813401) (lf 53331750363153) (lf 1007715) (lf 138549740404776)) (node (lf 4228243495) (lf 68725987057693) (lf 14093884496544365527102) (lf 16643981419)) (node (lf 68723570810925) (lf 1062977070778040516) (lf 3359063) (lf 68723570810925))) (node (node (lf 1286293) (lf 128106595131529) (lf 139104127590605) (lf 10469269532)) (node (lf 11611218085) (lf 132506252353681) (lf 8389566565) (lf 15033172035)) (node (lf 132503030849705) (lf 69825498701911) (lf 17249067233) (lf 132503030849705)) (node (lf 69823216607263) (lf 1071984270166999206) (lf 3375461) (lf 69823216607263)))) (node (node (node (lf 1613961) (lf 12685025441) (lf 62129453998121) (lf 3219847)) (node (lf 119857371906203) (lf 7315628109) (lf 140203773452463) (lf 125354929586206)) (node (lf 3288670245) (lf 122609976533143) (lf 8523833435) (lf 126458199326806)) (node (lf 3557187621) (lf 140202699612319) (lf 3440925) (lf 3557187621))) (node (node (lf 92919001391241) (lf 15369576645) (lf 128108474212521) (lf 85771570872336)) (node (lf 122606352326807) (lf 16040730831) (lf 141303419117745) (lf 17046683683)) (node (lf 3288703013) (lf 6241869907) (lf 141304224522429) (lf 15301697636)) (node (lf 11946737814) (lf 1153045214564941984) (lf 3547567) (lf 11946737814))) (node (node (lf 7674638256168252850316) (lf 117661570236615) (lf 68727060930661) (lf 109961363914776)) (node (lf 123705863905425) (lf 123709085573321) (lf 811059) (lf 117659824472116)) (node (lf 12819243183) (lf 16980353243) (lf 1153061709118554302) (lf 17046683755)) (node (lf 16980091067) (lf 1062977070777794724) (lf 3490135) (lf 16980091067))) (node (node (lf 10671562903) (lf 1044949476249747592) (lf 9298240007368015970476) (lf 117658213859356)) (node (lf 15369314469) (lf 6107619411) (lf 8121147495) (lf 16107044931)) (node (lf 132503030833321) (lf 69825498701855) (lf 17249050865) (lf 132503030833321)) (node (lf 1564847) (lf 1908841) (lf 3539301) (lf 1564847)))) (node (node (node (lf 1613989) (lf 140750240579744) (lf 128108608659625) (lf 3441021)) (node (lf 85837127663781805736280084) (lf 15906513101) (lf 1974385) (lf 139648580960286)) (node (lf 792726454291169416) (lf 122060220711062) (lf 16980598971) (lf 136353804124246)) (node (lf 3557072917) (lf 8265145767599913156766) (lf 3227943) (lf 3557072917))) (node (node (lf 24740957921293) (lf 1876165) (lf 136904835670185) (lf 117657408552976)) (node (lf 18144022470673) (lf 16040845519) (lf 9445818464107209818288) (lf 117659019165736)) (node (lf 12684992677) (lf 14832853203) (lf 1153060609606779068) (lf 139653278580836)) (node (lf 8120606745) (lf 6913040483) (lf 3227975) (lf 8120606745))) (node (node (lf 29139004465171) (lf 1646665) (lf 68726792429645) (lf 126454038577176)) (node (lf 303139) (lf 123709085573265) (lf 2056371) (lf 12080472116)) (node (lf 16040452263) (lf 15101304989) (lf 141304359002361) (lf 139654083887216)) (node (lf 16980091061) (lf 108202919607636519910162470) (lf 3178845) (lf 16980091061))) (node (node (lf 117658348617879) (lf 1794253) (lf 62129856897103) (lf 10469859356)) (node (lf 15369412773) (lf 14698602707) (lf 7986798679) (lf 117661166649416)) (node (lf 16174686377) (lf 69825364418639) (lf 17249018081) (lf 16174686377)) (node (lf 17114325167) (lf 57731273498665) (lf 3457383) (lf 17114325167)))) (node (node (node (lf 1122313) (lf 581699) (lf 136904835915977) (lf 3359103)) (node (lf 8117414157133615890572) (lf 14832738445) (lf 13577312604388730732592) (lf 14362001443)) (node (lf 1044931881915941000) (lf 6510272537) (lf 2072701) (lf 126458870415456)) (node (lf 103366241173668) (lf 9371950412022486253726) (lf 3244331) (lf 103366241173668))) (node (node (lf 17043571204103) (lf 56629748359175) (lf 909419) (lf 136349106503696)) (node (lf 53328528777233) (lf 53331750412305) (lf 1007733) (lf 11275165736)) (node (lf 15906218125) (lf 1810525) (lf 69827243663423) (lf 136354877866086)) (node (lf 16845873339) (lf 107598678076773038304280612) (lf 3293515) (lf 16845873339))) (node (node (lf 10537345173) (lf 5436416069) (lf 132507057823917) (lf 136349643374616)) (node (lf 1351717) (lf 132506252353741) (lf 137454121795762) (lf 138550545711156)) (node (lf 1450033) (lf 16980353181) (lf 141304358969569) (lf 1450033)) (node (lf 139100905971885) (lf 131407277777095) (lf 3473761) (lf 139100905971885))) (node (node (lf 87971199107220) (lf 1925339) (lf 69826438291503) (lf 139648446742556)) (node (lf 127005338443943) (lf 14094467220) (lf 17181909224) (lf 13422649416)) (node (lf 1466419) (lf 140202833862875) (lf 3293443) (lf 1466419)) (node (lf 17114325167) (lf 66527500755017) (lf 3408241) (lf 17114325167))))) (node (node (node (node (lf 1155209) (lf 17248542909) (lf 66527500738633) (lf 3252619)) (node (lf 32437673631771) (lf 5436448781) (lf 140203907735727) (lf 109961766567966)) (node (lf 26940786663461) (lf 6376054855) (lf 8523849851) (lf 139651399532616)) (node (lf 1532083) (lf 140202833862815) (lf 3522823) (lf 1532083))) (node (node (lf 11342651529) (lf 13758963909) (lf 132506789388457) (lf 3506559)) (node (lf 86441664369572614550798358) (lf 6375989319) (lf 132507191877809) (lf 16107044899)) (node (lf 1925295) (lf 6510157849) (lf 114852565098911132447113276) (lf 138553498501216)) (node (lf 12819161239) (lf 141302345490653) (lf 3473717) (lf 12819161239))) (node (node (lf 6493974569610265067656) (lf 127007486189767) (lf 1925347) (lf 92369177608216)) (node (lf 10805813393) (lf 62127843385361) (lf 1007699) (lf 139649252048936)) (node (lf 7449468967) (lf 68725718491165) (lf 14093884494345342271550) (lf 16644923512)) (node (lf 68723570810909) (lf 1062977070778040484) (lf 3408215) (lf 68723570810909))) (node (node (lf 12147990677) (lf 1044949476249747652) (lf 139104127590573) (lf 92369446043676)) (node (lf 125905692598437) (lf 8855378520966094717072) (lf 8389566517) (lf 15301640259)) (node (lf 11879702673) (lf 53332690001951) (lf 141304224751841) (lf 11879702673)) (node (lf 1564859) (lf 1044962122311188646) (lf 3391845) (lf 1564859)))) (node (node (node (lf 1351821) (lf 17248526513) (lf 132506789404901) (lf 3375485)) (node (lf 119859250954395) (lf 100344827939109294114897932) (lf 8855513644349823500462) (lf 10604077086)) (node (lf 89464347790445215167578120) (lf 122060220809414) (lf 8523833403) (lf 14362173526)) (node (lf 3557187605) (lf 140202699579599) (lf 3522845) (lf 3557187605))) (node (node (lf 110512261177481) (lf 1646789) (lf 136905372803273) (lf 86871082516496)) (node (lf 8191210140627843104910) (lf 14027448463) (lf 9445818464107210014928) (lf 98967321215016)) (node (lf 11879686309) (lf 8255152219) (lf 139104127525053) (lf 15772450916)) (node (lf 12752044182) (lf 1153045214564843680) (lf 3178821) (lf 12752044182))) (node (node (lf 7674638256168252833928) (lf 126457663258823) (lf 62129722662989) (lf 117657945423896)) (node (lf 15100813465) (lf 132505178595529) (lf 111830139851395718072385586) (lf 123157382692916)) (node (lf 16040468655) (lf 14832853149) (lf 1153061709118423230) (lf 17047576702)) (node (lf 139100906021045) (lf 1892455) (lf 3359067) (lf 139100906021045))) (node (node (lf 118208171548823) (lf 1044949476249731208) (lf 9298226494919463764140) (lf 123155772080156)) (node (lf 12148121765) (lf 6107586579) (lf 8121147479) (lf 16643981379)) (node (lf 11879686289) (lf 69825364451415) (lf 17249050849) (lf 11879686289)) (node (lf 1564831) (lf 62129454243941) (lf 3359079) (lf 1564831)))) (node (node (node (lf 882795696851353736) (lf 140750240481440) (lf 136905372803303) (lf 3473789)) (node (lf 85837127663781805736280076) (lf 14832738501) (lf 13577312605488510992464) (lf 11274616867)) (node (lf 1044931881915957412) (lf 999917328870719638) (lf 17114816731) (lf 138552827412566)) (node (lf 93091568025196665124454420) (lf 9371954918371161194654) (lf 3375401) (lf 93091568025196665124454420))) (node (node (lf 42333143965709) (lf 1630279) (lf 9150666052579048063176) (lf 123154966773776)) (node (lf 53328528793629) (lf 16040714383) (lf 9445818464106941382832) (lf 123156577386536)) (node (lf 15906218149) (lf 14832853147) (lf 1139548160517701820) (lf 15435915366)) (node (lf 8120508441) (lf 15504023779) (lf 3162443) (lf 8120508441))) (node (node (lf 29139004497941) (lf 44535120453701) (lf 68726792429613) (lf 10201423896)) (node (lf 319523) (lf 132505178595473) (lf 1859795) (lf 15772057652)) (node (lf 16040583343) (lf 139103322218701) (lf 141304359002353) (lf 138555109113976)) (node (lf 12684992669) (lf 108203214755541699262988326) (lf 3318163) (lf 12684992669))) (node (node (lf 1253401) (lf 1925325) (lf 69826572574799) (lf 15771861020)) (node (lf 1368103) (lf 14832787605) (lf 2039929) (lf 123158724870216)) (node (lf 132503030800529) (lf 69825364418591) (lf 17248952545) (lf 132503030800529)) (node (lf 17114325151) (lf 66528037642343) (lf 3506535) (lf 17114325151)))) (node (node (node (lf 40133315338247) (lf 811075) (lf 136904835915945) (lf 3383707)) (node (lf 1302559) (lf 15906480269) (lf 132507192107217) (lf 15033172003)) (node (lf 10994736881380318609442) (lf 8120885321) (lf 14020088513050675347548) (lf 15033262176)) (node (lf 103366241173652) (lf 1843297) (lf 3309867) (lf 103366241173652))) (node (node (lf 25840603766799) (lf 56630687948871) (lf 876643) (lf 139647641436176)) (node (lf 10805829785) (lf 44535388905489) (lf 1007735) (lf 15771959336)) (node (lf 8707709976289488437388) (lf 68725987057755) (lf 14093884496544902529118) (lf 139653412798566)) (node (lf 9224227824150620029082) (lf 107598678058756990325784612) (lf 3342667) (lf 9224227824150620029082))) (node (node (lf 12147957909) (lf 110514274869385) (lf 139104396091597) (lf 138548666662936)) (node (lf 55528894308389) (lf 123709085556881) (lf 8389599349) (lf 139650057355316)) (node (lf 62125695688745) (lf 9298167940976811278492) (lf 17249067257) (lf 62125695688745)) (node (lf 9298010295745849426076) (lf 131407277777063) (lf 3490145) (lf 9298010295745849426076))) (node (node (lf 84122707067016) (lf 128657491869900) (lf 140203907735783) (lf 10603487262)) (node (lf 15503532199) (lf 120960373522580) (lf 2097401) (lf 15772221512)) (node (lf 3959857203) (lf 123710025162959) (lf 3350935) (lf 3959857203)) (node (lf 17114325151) (lf 66527500754985) (lf 3457393) (lf 17114325151))))) (node (node (node (node (lf 1220745) (lf 17248542897) (lf 57731139051561) (lf 3449251)) (node (lf 50029859676187) (lf 6241755205) (lf 132507191861423) (lf 117658348077086)) (node (lf 2751782949) (lf 103367511432038389123694614) (lf 8389615707) (lf 123159664394326)) (node (lf 1482805) (lf 140202699612375) (lf 3522833) (lf 1482805))) (node (node (lf 13490135177) (lf 125907840344261) (lf 136904835899593) (lf 3539327)) (node (lf 86441664369572614550765582) (lf 14027448519) (lf 141303419347153) (lf 16643981347)) (node (lf 128655344124076) (lf 8120967193) (lf 14020088509751603462204) (lf 139653010145376)) (node (lf 12752142502) (lf 141302345490641) (lf 3522869) (lf 12752142502))) (node (node (lf 7674566190327676371080) (lf 127008023060679) (lf 2056427) (lf 98966247473176)) (node (lf 15100813469) (lf 62128917192721) (lf 1007667) (lf 12080144436)) (node (lf 7449600047) (lf 12839366271999406604316) (lf 141304358756543) (lf 16912449643)) (node (lf 12685107381) (lf 1044961022799544484) (lf 3424599) (lf 12685107381))) (node (node (lf 1482901) (lf 936859236700815496) (lf 9298240007368016167116) (lf 98966515908636)) (node (lf 12148088997) (lf 8855446076609906966672) (lf 7852564533) (lf 15435874371)) (node (lf 16174686383) (lf 69825498701903) (lf 17249050873) (lf 16174686383)) (node (lf 12819325087) (lf 1071984270166769830) (lf 3424613) (lf 12819325087)))) (node (node (node (lf 1351829) (lf 17248526497) (lf 136904835916005) (lf 3391869)) (node (lf 1286173) (lf 14027432133) (lf 9372026984762365821102) (lf 131951999451166)) (node (lf 97318121824421) (lf 122060220809366) (lf 17114833147) (lf 15772336214)) (node (lf 33538661834773) (lf 122609976598687) (lf 3359007) (lf 33538661834773))) (node (node (lf 110512261243017) (lf 15369576645) (lf 136905372803241) (lf 92368640737296)) (node (lf 1318945) (lf 14966972615) (lf 9445818464107210014896) (lf 11274838056)) (node (lf 12685025453) (lf 104576584825608357357961242) (lf 1153060609606910172) (lf 131956697071716)) (node (lf 3557105689) (lf 1153045214430625952) (lf 3227973) (lf 3557105689))) (node (node (lf 82814444134824463330082835) (lf 126458200129735) (lf 62129722662957) (lf 123155503644696)) (node (lf 15100813457) (lf 114912858284177) (lf 2056419) (lf 125356405981236)) (node (lf 12819226791) (lf 15101305037) (lf 1153061708313116862) (lf 136355548954736)) (node (lf 12685058221) (lf 108203214782563847118798918) (lf 3391835) (lf 12685058221))) (node (node (lf 14429659287) (lf 12175328519692063703106) (lf 1957999) (lf 125354795368476)) (node (lf 125906229502117) (lf 1761491) (lf 8523800679) (lf 16912449603)) (node (lf 16174686381) (lf 52232909938719) (lf 141303956250849) (lf 16174686381)) (node (lf 2089151) (lf 66527500755045) (lf 3408231) (lf 2089151)))) (node (node (node (lf 4765048839) (lf 140750106263712) (lf 132506789404873) (lf 3506557)) (node (lf 85837127663781805736230924) (lf 15906480325) (lf 13577312605488510992432) (lf 12080021539)) (node (lf 1044928033423917192) (lf 6510272585) (lf 17114816699) (lf 139652339056726)) (node (lf 103915996995749) (lf 9371954918371161129118) (lf 3424553) (lf 103915996995749))) (node (node (lf 95118293082253) (lf 56630151028807) (lf 8855486620552901755048) (lf 126453501706256)) (node (lf 53328528793617) (lf 1712209) (lf 9445818463007429755056) (lf 125355600674856)) (node (lf 12684992653) (lf 14698569883) (lf 1153060608667254972) (lf 15772467302)) (node (lf 1531963) (lf 128658297356515) (lf 3195211) (lf 1531963))) (node (node (lf 10537345173) (lf 4899528773) (lf 139104396091621) (lf 15771828248)) (node (lf 417827) (lf 123709085556937) (lf 1859763) (lf 131953475846196)) (node (lf 16040452239) (lf 16980353229) (lf 17249067261) (lf 139654620758136)) (node (lf 16980091053) (lf 108203214782563847118569510) (lf 3375457) (lf 16980091053))) (node (node (lf 88520954929301) (lf 1794255) (lf 69826572574767) (lf 131951865233436)) (node (lf 10846892702916925472774) (lf 14765670596) (lf 991337) (lf 125357748158536)) (node (lf 16174686353) (lf 69825364353055) (lf 9482770506747171700960) (lf 16174686353)) (node (lf 17114325179) (lf 62129454243913) (lf 3539303) (lf 17114325179)))) (node (node (node (lf 40134926016521) (lf 1613893) (lf 128108608430249) (lf 3408255)) (node (lf 52231030448159) (lf 1695823) (lf 132507192107185) (lf 15301640227)) (node (lf 1433773) (lf 5839069209) (lf 14020088513050675347516) (lf 15772418144)) (node (lf 99517749035156) (lf 53332690051153) (lf 3326251) (lf 99517749035156))) (node (node (lf 43432789811215) (lf 56630687883271) (lf 1007723) (lf 85772107743256)) (node (lf 15100813471) (lf 62128917192781) (lf 974931) (lf 131952670539816)) (node (lf 3288719399) (lf 68725718605853) (lf 14093884496544902529086) (lf 16107044971)) (node (lf 1548349) (lf 107598678076773038304034852) (lf 3391821) (lf 1548349))) (node (node (lf 1253525) (lf 114912455614601) (lf 139104396091565) (lf 139648178307096)) (node (lf 55528894341157) (lf 132506252353737) (lf 8121131109) (lf 13422362691)) (node (lf 62125695639569) (lf 1826911) (lf 141304358904033) (lf 62125695639569)) (node (lf 1564735) (lf 128108608413863) (lf 3514795) (lf 1564735))) (node (node (lf 87971199107208) (lf 1679437) (lf 132507192058063) (lf 92369580261406)) (node (lf 15503581351) (lf 14765555860) (lf 2040040) (lf 131954818023496)) (node (lf 3557187603) (lf 140202833862871) (lf 3416479) (lf 3557187603)) (node (lf 140200551768223) (lf 66528037642341) (lf 3482023) (lf 140200551768223))))) (node (node (node (node (lf 1351817) (lf 17248542881) (lf 66528037642313) (lf 3187075)) (node (lf 102265185861787) (lf 5167947789) (lf 140203773452495) (lf 123155906297886)) (node (lf 3288670247) (lf 118211661586583) (lf 8389615675) (lf 125358687682646)) (node (lf 4094074931) (lf 122610245099679) (lf 3522835) (lf 4094074931))) (node (node (lf 13490266249) (lf 13758963909) (lf 136904835899561) (lf 83572547584016)) (node (lf 88521357615255) (lf 14966989007) (lf 132507057660081) (lf 16912449571)) (node (lf 1417261) (lf 8120770585) (lf 141304224768221) (lf 126459138850916)) (node (lf 12752142486) (lf 1153045214564942032) (lf 3522875) (lf 12752142486))) (node (node (lf 7674638247921714299016) (lf 127008023109831) (lf 1941613) (lf 10201096216)) (node (lf 10805780625) (lf 101553901283135817486237712) (lf 811091) (lf 109963242962996)) (node (lf 11879702695) (lf 15101305051) (lf 1153061709118554334) (lf 16913358972)) (node (lf 12685107357) (lf 1062975421309026468) (lf 3473751) (lf 12685107357))) (node (node (lf 1237015) (lf 1044945627757707400) (lf 8855504637150434525356) (lf 109961632350236)) (node (lf 125906229469349) (lf 1728595) (lf 8523817079) (lf 1925187)) (node (lf 11879686313) (lf 53332689936415) (lf 141304224686305) (lf 11879686313)) (node (lf 17114325179) (lf 1071983720075411622) (lf 3457381) (lf 17114325179)))) (node (node (node (lf 1613973) (lf 140750240579760) (lf 128108608659657) (lf 3416479)) (node (lf 51129237069837) (lf 14832771277) (lf 9372022478413690945710) (lf 136350046027806)) (node (lf 128104447402149) (lf 118211594469526) (lf 16980599003) (lf 131955757547606)) (node (lf 4094074917) (lf 140202699579551) (lf 3522847) (lf 4094074917))) (node (node (lf 1155085) (lf 1679557) (lf 132506789159081) (lf 109960827043856)) (node (lf 18144022470681) (lf 16040714439) (lf 8892402629997261095088) (lf 109962437656616)) (node (lf 15906250925) (lf 14967087323) (lf 1153060609606910140) (lf 136354743648356)) (node (lf 8120606761) (lf 1859683) (lf 3211591) (lf 8120606761))) (node (node (lf 1220629) (lf 126458200178887) (lf 68727060930605) (lf 125354526933016)) (node (lf 8264866511433774596240) (lf 132506252353743) (lf 2056403) (lf 126455917625396)) (node (lf 11745419407) (lf 16980386013) (lf 1148555359906676926) (lf 138554572243056)) (node (lf 12685058205) (lf 108203214782563847118798886) (lf 3490139) (lf 12685058205))) (node (node (lf 14429708439) (lf 1695949) (lf 69826572574823) (lf 126454307012636)) (node (lf 15369347237) (lf 1794259) (lf 8523800663) (lf 17046683715)) (node (lf 11879653521) (lf 69825364451359) (lf 17249018097) (lf 11879653521)) (node (lf 12819226783) (lf 57731273498697) (lf 3424615) (lf 12819226783)))) (node (node (node (lf 79187223900077411688054791) (lf 565315) (lf 132506789404841) (lf 3539325)) (node (lf 121508719763613) (lf 15906611405) (lf 13577312605488242360368) (lf 13422362659)) (node (lf 1044931881915957384) (lf 8120967255) (lf 9372081034554964132026) (lf 125359358771296)) (node (lf 103915996881045) (lf 9371954918370892693662) (lf 3522857) (lf 103915996881045))) (node (node (lf 918828892453732493) (lf 56630687899719) (lf 893035) (lf 131951059927056)) (node (lf 53328528777241) (lf 62128917192783) (lf 974965) (lf 126455112319016)) (node (lf 15906349229) (lf 9224371956933029675162) (lf 2089087) (lf 131956831289446)) (node (lf 94905178124558541550665754) (lf 107598678076773038304280644) (lf 3244363) (lf 94905178124558541550665754))) (node (node (lf 99516339658901) (lf 4899528713) (lf 132507057823949) (lf 131951596797976)) (node (lf 811043) (lf 132505178579145) (lf 1728691) (lf 136351522422836)) (node (lf 8781505959783715618958) (lf 14832738461) (lf 141304358969585) (lf 139654889193596)) (node (lf 16980091037) (lf 108203214782563297027211302) (lf 3408225) (lf 16980091037))) (node (node (lf 88520954929289) (lf 1925327) (lf 69826438291535) (lf 136349911810076)) (node (lf 11745435815) (lf 14765670548) (lf 17181909224) (lf 126457259802696)) (node (lf 8855234388183685070992) (lf 123710025195735) (lf 3227907) (lf 8855234388183685070992)) (node (lf 140200551866527) (lf 62129454243881) (lf 3375473) (lf 140200551866527)))) (node (node (node (lf 10268844169) (lf 55530505183301) (lf 136905372803301) (lf 3441023)) (node (lf 52231030431771) (lf 5436465223) (lf 132507192074417) (lf 15435874339)) (node (lf 1925293) (lf 8120885273) (lf 14020088513050675216444) (lf 131956428636256)) (node (lf 103366241058964) (lf 6510321745) (lf 3375413) (lf 103366241058964))) (node (node (lf 113261375897743) (lf 98530627489893313900199942) (lf 1941739) (lf 86871619387416)) (node (lf 88521223381137) (lf 62128917192777) (lf 974899) (lf 136350717116456)) (node (lf 7449485359) (lf 68725987057741) (lf 14093884496544902398014) (lf 16108052592)) (node (lf 68723570860085) (lf 125909316706469) (lf 3178833) (lf 68723570860085))) (node (node (lf 12147957909) (lf 128106595147913) (lf 132507057627309) (lf 86871887822876)) (node (lf 99517413531813) (lf 132505178546321) (lf 8121131061) (lf 14362001475)) (node (lf 11879702697) (lf 69825498701915) (lf 17249067249) (lf 11879702697)) (node (lf 69823216705567) (lf 1071984270166999238) (lf 3539297) (lf 69823216705567))) (node (node (lf 87971199090824) (lf 5436448837) (lf 132507192058031) (lf 98966650126366)) (node (lf 126455515512999) (lf 1761367) (lf 17181909224) (lf 136352864600136)) (node (lf 1482931) (lf 123710025162911) (lf 3547567) (lf 1482931)) (node (lf 12819341489) (lf 62129454227529) (lf 3359091) (lf 12819341489))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14fa3acc17f034d 0x7c4092475b8a06 0x183c2f141e783ce 0x66a3aec5f90bc7) (w 0xe2c185475f839e 0x170630d85c08ec3 0x175c3b1c60f0c19 0x1d9e26a83e08ecb)) (q (w 0x151a3b4c46f0a79 0x3c17b476b899e 0x1dbe177876d85ea 0x1dc629684cf05ed) (w 0xc323b9c50d0a59 0x186c30c477580d6 0x14fc3bcc60b0eef 0x140c27783730a3e))) (q (q (w 0x1df611582f88ef7 0x1d8c2fc477f80ca 0x1e0e249851b0f03 0x1e162b285710e45) (w 0x7960f281ef0249 0xf320f7c0bb00f9 0x155429847878762 0x15943ab47898a1a)) (q (w 0x2ec343478b8ab6 0x17fc265478d8196 0x106427e45818b02 0x1d4c2aa87548bff) (w 0x11ec2a4478b8f16 0x13fa3c7c50d03da 0x7ec0d347918862 0x193c212865883f7)))) (q (q (q (w 0x10a41e047938c92 0x1e5e07d83e28f2b 0xc3a2edc5dd0bb5 0x88c17a4799848a) (w 0x1e76286852e8f37 0x182a3cfc3ed0e2d 0x17c33247a18c36 0x1e8e0b381248ccb)) (q (w 0xeb23d2c22305f9 0x186c2fb47a785ba 0xe823d5c5eb0f53 0x10c427e47ad86ba) (w 0x166c2e985b88f5f 0x1ec608d826d0b73 0x69a3d9c171041d 0x74429847b583ba))) (q (q (w 0x2ec0f982128f6f 0x46c2bd859c8f73 0x167617682f68af7 0x1d523ddc1ed034d) (w 0x144409247bd89de 0x1dd61c787748f7f 0xbda332c0590cc9 0x5fc0cd47c186b2)) (q (w 0x1f1609581248f87 0x193a2d0c60f0b41 0x6aa3e3c65707fa 0x32c36547c981ee) (w 0x1f3606587048f97 0x6a23e7c61b0bd5 0x166c08d47d189ae 0x18663d486188b37))))) (q (q (q (q (w 0x84a3d4c2af091d 0x15c03f47d382e2 0xd0404a47d58182 0x3040eb82148faf) (w 0x1f6e30286108fb3 0x147a3eec3dd09f9 0xd5c3d247df8682 0x1f8e05c83a08fc3)) (q (w 0xbe23f2c3390a3d 0xbb418647e78462 0x15602a807e8fd3 0x17123f5c2290789) (w 0x14342a345c58c0a 0x77c0f0811a8fdb 0x166430185768fdf 0x4cc23445778002))) (q (q (w 0x4623f8c3c1078a 0x1fce234812f0266 0x72e0e581d90249 0x7662be860d0a3d) (w 0xee22bec0eb0339 0x5fc0ce47f58982 0x1fe623083c08fef 0x13623fdc0db0775)) (q (w 0x17742e447fd8306 0x1ffe0c181248b93 0x9ea400c1e30421 0x12cc25682a508be) (w 0x12cc09784aa9007 0x201e255846b100b 0x83a404c5150249 0x11aa405c14d028e)))) (q (q (q (w 0x203625684b30522 0x203e07e87ff034d 0x165a408c17f0331 0x3e409245978afe) (w 0x11242b786d481f3 0x112435e48138d9a 0x169240ac6b50ade 0x15dc08d457f8afe)) (q (w 0x3b607688108aef 0x1cb208dc5990235 0x16dc1364405880a 0x16960e281248b33) (w 0x17642dbc5fd0bf5 0x205e006819a8bf7 0x206615f82c50c5d 0x14fa40dc4630785))) (q (q (w 0x1114404481d898a 0x207e0c181ba9013 0xbda410c50d0a91 0xf12411c04f0672) (w 0x8c417e48258462 0x1ac41b086c2904f 0x11600f80449053 0x146a415c4490a35)) (q (w 0x70428e482d8672 0xb403f444f889e 0x16960e685a4905f 0x20c629d86190929) (w 0xbe20adc47502b6 0x1a40d3483385da 0x12cc14884ac906b 0x20e60a7803e906f)))))) (q (q (q (q (q (w 0x169440bc8171021 0x15c427d483b82fe 0x20fe00882f8907b 0x205a420c065033a) (w 0x11bc29d484382fe 0x20c04287b0908b 0x212630c8496908f 0x16e43f7484b8a76)) (q (w 0x16e6019803104da 0x169409280eb1021 0x5fc0d281e303d2 0x6b441e87430dae) (w 0x181430f40eb8366 0x213624481248fdf 0x5da427c55909f5 0x84c108814b025a))) (q (q (w 0x1f6e3ed85e490a3 0x4441948538a3a 0x215e1bd830a90ab 0x6722cbc5970215) (w 0x2166032817f10aa 0xbb4187485b8dae 0x7b41be854a90bb 0x20f442d871090bf)) (q (w 0x20ea42dc1b3035a 0x1d0c0d686d7029a 0x2f4038483b8366 0x218e17f807310c3) (w 0xe8c432c01105f9 0x2ac177808a90cf 0x84c43380711082 0x7140a3814f10c6)))) (q (q (q (w 0x6740cd81cf0b4a 0xbfc03981a700ca 0x1b5c41d817f0e86 0x216c07581b3035a) (w 0x71c0e981248117 0x3ae3d085ea8157 0xec422483cf0a3a 0x17ae21284fc829f)) (q (w 0x22a0a7c4e1029d 0x3c40ce408b907a 0x123241dc17f0f43 0x80c4214841855e) (w 0x11dc23c87b090b7 0x219e03287a090c7 0x1f440d3814d01fd 0x11bc0a7486989ae))) (q (q (w 0x1c0ce414f8a06 0x21b602d807f10d7 0x2aa437c1650425 0x21c6109821503d2) (w 0x59409280ab1001 0xf32400c87102da 0x17c0ce48738982 0x21de16a83ac90eb)) (q (w 0x214196487986a6 0x179630285e490f7 0x17ba43ec0850121 0x140c42547ef8fde) (w 0x17c62fe85f09097 0x27404fc09f0121 0xb3c1bd83aa813b 0x4940f181a490ff))))) (q (q (q (q (w 0x22060b2816d01fe 0x220e0d2814701fd 0x211a442c02500a9 0xec2bb48878076) (w 0x29404180810072 0x14722bbc0b10146 0x1f6c29148898892 0xf740d4488b877a)) (q (w 0x17f42f3488d861e 0x1f400280788bcf 0x223e00482f88bfb 0xce417e489180fe) (w 0x225600482fc9127 0x66a44bc40d09f9 0x51c109489980be 0x7a40b681249137))) (q (q (w 0x2276108821503c6 0xf5244fc0fd0349 0x84a450c53b0606 0x11bc32b857310c2) (w 0x183c2f6861d1142 0x139c26d851f0c1a 0xed2306c2ff0a06 0xbb426c82f9077e)) (q (w 0xd1c30685170c96 0x1940ce88650672 0x194429b865b0caa 0xec411983d2877f) (w 0x19441fd83be8a2f 0x69407980fd028e 0x7140de817f0eb2 0x74432a85a503d2)))) (q (q (q (w 0x71632c81af0c8a 0x15341c1837d00e1 0x15843ac81a502a2 0x16940f481c50cba) (w 0x6bc322817f0caa 0x78c09241c58cb2 0xefe0f681a48707 0x7140d788430c89)) (q (w 0x158442f41c58cb2 0x20f404581c48c1b 0x7160bf88988117 0x217e0bf80cb10d9) (w 0x1f12430c40b0e5d 0x66c0cf81810292 0x5fc4364181842a 0x219602f82f88f8b))) (q (q (w 0x1e0628d87810931 0xeb2450c2ed10c9 0xc442348a38522 0x22960588091012a) (w 0x1692453c5030f01 0x226c0d248a982ca 0x7a42d2489b83d2 0x18ea455c2150426)) (q (w 0x3fa456c75102ba 0x15240d2848308f6 0x6920dcc1f50372 0x5340d448af82a2) (w 0xf3a0a6c17f0eb2 0xdf418648b18762 0x22d60a381aa9167 0x1d6245bc3b107a5))))))) (q (q (q (q (q (q (w 0x217c04548b983da 0x217e40485488117 0x18ba45dc31d0dfd 0x17ba45ec6fd02ba) (w 0x60c0dc45ef8c0a 0x6e60968165024a 0x1fc012831b0d8d 0x22c1cd87cb00ba)) (q (w 0x72409248bf835e 0x1b42fe48c183aa 0x1f2c45f86c91187 0x1f2e04581af0736) (w 0x76a45fc3b3078d 0x2082462c11d0242 0x1522463c8c10296 0x84c44d814b09a2))) (q (q (w 0x4dc09248c983da 0x84c25888cb83c6 0x36c43084aa919b 0x164c291810b088e) (w 0xf7a255c4e30c16 0x21ea2c9c8070766 0x211c04985b905d2 0x114c228857703c2)) (q (w 0x181430885890a46 0x16342e5810b0b2a 0x12ac397861b01b6 0x3cc2c983e90816) (w 0x76c0c18881034a 0x23340ac812d03fe 0xb3c1d582ad0562 0x1bac3a187410202)))) (q (q (q (w 0x1b5c0e184e30d4a 0xdcc14e86770162 0x22c46287530a06 0x1ce445f872e8127) (w 0x229c23784470892 0x10240ae82c31096 0x1d0c049889c8217 0xdcc085874d0ae6)) (q (w 0x1b5c3a984e309de 0x6e40bb40938116 0x23241088213025a 0x24c3aa856103da) (w 0xd441a6834704f6 0x18e417e8339069e 0x9400f80090dfe 0x17403f8019000e))) (q (q (w 0x40403380690d1e 0x663e580cb0e86 0x24e0f488b50425 0x6606580190bf9) (w 0x32c00c88c30e21 0x16a42c740198f96 0x6e603480788217 0x620edc06d0fd1)) (q (w 0x140c29e4019907a 0x19140d986d68957 0x6bc0d686588a47 0xc3a291c5230b13) (w 0x20f4291458f8466 0x1ef200cc08b0032 0x120c404408b89d6 0x22722c9c54d0a96))))) (q (q (q (q (w 0x8522cac8ab1152 0x152a2dcc1cd02da 0x7de404812503ee 0x604268843f0a5d) (w 0x6060e882110336 0x123a2e5c3730eb5 0x1104245448f8882 0x1236220848c8917)) (q (w 0x119a232c43f08c9 0x10fc2344467887e 0x11ae21f846a88d3 0x2102302c4410f51) (w 0x15c3af47a98882 0x3d606980f480af 0x88211fc219047d 0x13bc2e54221842e))) (q (q (w 0x47e08f88028b97 0x53a21fc43f0fe5 0x1384445414f87d6 0x82e10588c68ebf) (w 0x23dec43910c5 0x160c00b40018af2 0x1362c3804c802f 0x9b20dbc5a7036d)) (q (w 0x16d413645798b66 0x9b62dd826c8b07 0xcb2145c5bd0515 0x173c19645878b9a) (w 0x132e30084ca865b 0xa2a2c6c61b0b19 0x183c2c3428b8c1e 0x132e30784ca8b0f)))) (q (q (q (w 0x162a196c5dd0659 0x16a42c2458b8b52 0x5e2d480168b0b 0x6da026c5a90099) (w 0x181c2bc41b78b52 0x160e30485828af3 0x16b22c8c6030b21 0x180c2d845a78c06)) (q (w 0x62e980008b53 0x53a2d6c80f0355 0x7fc105414f89da 0x1084114826a83ff) (w 0x1d0c13d420b85ba 0x16ce27088888b63 0x119c2dac1370a61 0xbf414a84cf0b77))) (q (q (w 0x16f61a7877105ee 0xa2a2e6c1e7034d 0xd0c10f80330576 0x11bc367428b88a2) (w 0x3940ce42bb8daa 0x16ee2dd852c8b9f 0x29214ac2f5052a 0x29401e80a3110e)) (q (w 0x7fc0f88212807b 0x5ac1c140a39182 0x29610a821102c6 0x58c0ffc1e90425) (w 0x8421c1c0a51182 0x130428d40a38146 0x13842f187630772 0x14c409787be8ba7)))))) (q (q (q (q (q (w 0x14342a545dd8a6a 0x14c426888168c03 0x5ac0b181248c07 0x181e0f581a682d7) (w 0x183e0bf860980de 0x1d8230dc5110a61 0xd543cd47bf8482 0x1f2e2aa86008f37)) (q (w 0xf323f9c4470925 0x14fa401c3b108de 0xee434e453f83be 0xeda403c0d101ae) (w 0x14743a2480f8892 0x16ca420c437087a 0x8ac13548618a06 0x21ee2aa879c90c7))) (q (q (w 0xb1e16385790b7d 0x1fa22dfc2450615 0x10ec1dc488180de 0x83c0e68592910f) (w 0x22c2444c55f03da 0x1f0a09fc13f027a 0x11ec259488b83a2 0x22ae0e888109153)) (q (w 0x14ea45ac1ed041d 0xbea45fc43d0872 0x13a445b42fb85da 0x221e21b8886916f) (w 0x2202463c2ed0f31 0xa4c1ad48c9871e 0x11743ce48cd85f2 0x11fc07e83e08f3b)))) (q (q (q (w 0x22240b6859281fb 0x9ea444c55f03da 0x7a410748cf8e1a 0x150c25d854091a3) (w 0x1506037868e8977 0x164a2a1c7ef0975 0x217a469c55f03ce 0x157c0b6816503ce)) (q (w 0x235626782f490bf 0x235e0e780630f85 0xeda46cc3550b61 0x114413f851b0fb6) (w 0xbb42df427f89c2 0xb2c16b85b08b7f 0x7f60fe859291b7 0x23761b2835f0b31))) (q (q (w 0x153a202c4090809 0x59409248df855e 0x15bc27d48e182da 0x30e061821491c7) (w 0x12642fdc5fb0741 0x2396176877e8933 0xc2a473c22704d5 0xed2474c241071a)) (q (w 0x2413143b58886 0xc1c43448eb84d2 0x22c40818494860f 0x14ea476c5b70772) (w 0x120c2a448ef8a06 0x116c1aa877291e3 0x23d62ab84f691e7 0x138410f8451076d))))) (q (q (q (q (w 0xc9419186fe843f 0x8fe00a823e91ef 0xa7e150829f0799 0xc2a150c0f70349) (w 0x1f741f048f9870a 0xd1c13d48fb87be 0xbe247ec2f5069a 0x15bc27f48ff8452)) (q (w 0x1fa480c42b09ff 0x2416012890380ba 0x241e23785030f05 0x13b423785031061) (w 0x158e2b184fa9063 0x16e012805b00fd 0xbf2484c0cb1209 0x1154296490b869e))) (q (q (w 0x24c4608210921b 0x28a487c06903d6 0x23840ff40a383da 0x244644e81c91182) (w 0x21b400484d710c9 0x245606589029227 0x12d248bc47b10bd 0x32c461491988ae)) (q (w 0x247602e82fc9237 0x2424357831b0d61 0x20f406588c30d7e 0x24862ad84fa923f) (w 0x1aba491c3170d61 0x230c3588025062a 0x247c359805d00fe 0x249e1f484fc924b)))) (q (q (q (w 0x147c3b2c7650741 0x138c28181c3058a 0x198c31686c10d7a 0x31c2b2856f0d86) (w 0x18b605689210182 0x18b433183410d81 0xc32316c0c10aca 0xd740ed466380da)) (q (w 0x1ec26b888e9253 0xd8c33e806903f6 0x1acc49486b11052 0x18b427d41fb923e) (w 0x7ec492891f0d66 0x24036807a83f7 0x2496176862d85f2 0x13ea0fdc05d03f5))) (q (q (w 0xbb449149298aca 0x83c24e887a9247 0x127641084831182 0x1abc495c05d0ef9) (w 0x13c0c9492d8642 0x24c602e82f8925f 0x1872491c9231259 0x70c3ad850303b2)) (q (w 0xa1c04a41d98682 0x248e49186be925b 0x7ee48f86b303f6 0x2082499c5550145) (w 0x15a448849358aaa 0x24e600f807e926f 0x122a49dc41309f9 0xab412543d987b2)))))))) (q (q (q (q (q (q (q (w 0x24fe187830d127b 0x8d623882350799 0x8424a0c46f0975 0x14924a1c5b903ce) (w 0x83443649458fb6 0x17c26b819b128f 0x1fc106819e9293 0x252443280090022)) (q (w 0x7ee0fd86ab00be 0x1acc0fd84fb1245 0xa6c23441fb923e 0x22be0a988ae88d3) (w 0x1afa48fc22b05f9 0x156c27c49239242 0x219e0bf88669293 0x7ec32183251245))) (q (q (w 0x252e19286be9247 0x180a4a6c1fb0c86 0x13b4422460383a2 0xec4270880e908b) (w 0x146c1cf8492901f 0x187431087630b6e 0x1384276846f0a76 0x205435e86b70a06)) (q (w 0x10ac20c86c10d6a 0x13ec49483e9084a 0x190c19186af09fa 0x253449186c303f6) (w 0x211430c8492873f 0xbb417a461988de 0xf6e1ed80fe8d6b 0x7ac36183690cf9)))) (q (q (q (w 0xf6c1df46b783da 0x152c2a684d1115e 0xc321edc55b09f2 0x19f403781a709ae) (w 0xf6c361882906d2 0x252c1cf835d0d6e 0xbd21cfc1fb0c86 0x239435743db8452)) (q (w 0x190c18f83270d62 0x20f435f467d83f6 0xe7c359867d0d6f 0x205616e84b48cfb) (w 0xe0a414c7ef0a79 0x6c435b4383819a 0x7ec321867d0d56 0xee20fdc39f0d66))) (q (q (w 0x1521cfc3b107d6 0x440cf40558046 0x1ade030891e8cfb 0x1dd2491c47b0a8d) (w 0x1e9436e477585da 0x2ec04447a58636 0x2ec03c40898182 0x226044807e9297)) (q (w 0x2224a6c02d00f5 0xd642994089805a 0x14340ea852e8a67 0x85c3fd446388c6) (w 0xb441d547fb8436 0xc34156830e929f 0xbdc14982f892a3 0x233646682f692a7))))) (q (q (q (q (w 0xea20b9c1730095 0x1fbc1e6495586a2 0x256600c86ac92af 0x86423789571089) (w 0xc2a10dc5030436 0x1d74249495b85da 0xdcc10d475d876e 0x135c294819a92bb)) (q (w 0x219602f886505fa 0x1f023cdc2ed0f35 0xccc17b495f80b2 0x14d2044c089066a) (w 0x32c1d443339146 0x8a417e43358ad6 0x1b9e373827a9147 0x15324b0c56b0f6d))) (q (q (w 0x14b24b1c2a70552 0xa4417a8965899e 0x9141f2428d851a 0x259e1a3876e87cb) (w 0x1fea4b4c28f0519 0xc5436e47fb89ca 0x25b620d84fc92d7 0x12ca4b7c0590b39)) (q (w 0x8a413149718596 0x25ce12082cb0842 0x9924bac24304d1 0x92c1854977854e) (w 0x167602f859c92f3 0xc324bdc2290d69 0x17403d497d85e2 0x1b44c0c02512ff)))) (q (q (q (w 0x76c156885c9307 0xcbc17a498580da 0x261437382f1061a 0xc84370498580da) (w 0x261e17682f5069a 0x26124c4c4d30781 0x1b7427e86eb130e 0xb7413549859306)) (q (w 0x1b74164826a930f 0x262e18b831b0dc2 0x261436f83170dc1 0x1b74012898a931b) (w 0x262e4c286df0636 0x1b9c02e834d0f49 0x1b7c4c6898b12ce 0x13f437546e7930a))) (q (q (w 0x25ac37046e78dce 0x1e924b3c5630f4b 0x1a044ae86ef109e 0x259c376886900d2) (w 0xbe417686df09e2 0x1ba41f4805d0dca 0x107c2138897084a 0xbb449846818dce)) (q (w 0x1e840d786c48f4b 0x1ab402e88ff09ae 0x1a0437586e70852 0x1e8602e883a8dcf) (w 0x1b7c373831b0db9 0x1a0634086eb0f4a 0x143422a85530a59 0x15462a884fa8dcf)))))) (q (q (q (q (q (w 0x1ab443287fb0d89 0x17b43d786ed0bc6 0x864401896b0436 0x13bc1f484fb0dc6) (w 0x13f449086ef06c2 0x10644b542198d02 0x86627e82190dca 0x86610c83170dd5)) (q (w 0x1b7210dc55709f5 0xc5c37583151202 0x1b7a10cc2190dd2 0x86602e82191066) (w 0x1b822abc56f0869 0x2562340c219107a 0x1ab610c86e1005a 0x7b445984d7034d))) (q (q (w 0x230c36f46c580da 0x240c35686dd0636 0x1bac10c86e10196 0xd3c17a42198d02) (w 0x24007807a8d03 0x1b72356c21900da 0x1ab436f831b0456 0x9c41ca46e38432)) (q (w 0x86611582188dcb 0x1b7418a86ad0dbd 0x1bac41e86e10432 0x10b427e42198dc6) (w 0x1b8620f84fc8d5b 0xe52371c05f1115 0x21ac03d46ed8a8a 0x1fee26881a68ddf)))) (q (q (q (w 0x1e8a0a5c14b0919 0xecc3cb448d82be 0x8d61fa82348f47 0x208241dc65504f5) (w 0x232c296486583ce 0xc08848698a62 0x1408840038016 0xbc447c400b801a)) (q (w 0x6062b281809117 0x1f7e28181c30fbd 0x14ba3d1c4110f45 0x226a459c4cd03ae) (w 0x53c351489b89a2 0x34c2ac856d0d52 0x156418c869a8ab3 0x109420c869d0d3e))) (q (q (w 0x215434c831d0d2e 0x1a9c3fb84fb09fa 0x210c03281bd1252 0x15b60f482a08ab3) (w 0x34c278823707a5 0x11241dc485581ae 0x19ec0ee88349197 0x1884422853d06d2)) (q (w 0x34c23783cf0be2 0x13ea33dc4ed01ae 0x10b420f842b0aae 0x5fc1f4867b0d46) (w 0x1a9c28185590c82 0x1a7c41e869b1252 0x107e27e89210d52 0x184c33083410a35))))) (q (q (q (q (w 0x112440385e700ae 0x1034351869d09c2 0x107c27e83e90826 0x1aa4281883d0d36) (w 0x1a9c2ac86411242 0x146a02bc17f1252 0x1a7422488070fb6 0x155e23783ce883f)) (q (w 0x205a2acc0650b9d 0x5fc43a45cf83a2 0x20d60bf85588cf7 0x1a6c34b80cb00b5) (w 0x1b434c83170636 0x53402b86a50c82 0x1a9441a86930366 0x16940e2414d80ae))) (q (q (w 0x1a9435081b30c82 0x53441a869300ae 0x53607f81a480af 0x11bc34b842b0d45) (w 0x35c06983cf10aa 0x135c0ce487587d2 0x1a7c42a869691f3 0x8424acc4130856)) (q (w 0xbb447f495d8176 0x25ae23d882092cf 0x13f22a1c543079d 0x10b447a4985884e) (w 0x1a74270841e9317 0x26361ae8844883f 0x155a4c7c55b0d51 0x14ea4c8c0d701a6)))) (q (q (q (w 0x1fa4c9c50306c2 0x112440349958046 0x11ec40649978d3a 0x79c437480d8abe) (w 0x16e64a185b90b4a 0x1640c981c30cc1 0x138c06880d5009e 0xbda437c0570d2a)) (q (w 0x138c43787630fca 0x1f962d080570d2a 0x1f924a1c1ed0fa5 0x1a5427184cb05ce) (w 0x1f9606a80d700ae 0x70c33080c11121 0xb9c2d0886f0fca 0x15c34a84e30996))) (q (q (w 0x1a8a330c0d501ae 0x10b434e88070892 0x1a5427183e9084e 0x1a4c27e87e580ae) (w 0x178c02b8695035a 0x1a542718996900f 0x265e351889180ae 0x1a5440381b10d49)) (q (w 0x1986330864100ae 0x1a92403c48112e1 0xfa427a897189fa 0x266649086a889eb) (w 0x38408c499b8a06 0x201c1278266933b 0xc6c35186970abe 0x3ec00880e91122))))))) (q (q (q (q (q (q (w 0x8c17f81170232 0xf242348012933f 0x1a8c448823101d2 0x8c4cf817102ce) (w 0x6c4349864110de 0x146402b8695035e 0x178c27a85030d52 0x1684330899b0d4a)) (q (w 0x10bc214899688d3 0x6bc349831b0d2e 0x178c27a80570d2a 0x11a4330899b0d4a) (w 0x23d41f4895888d3 0x168614883c089eb 0x32c330c05d105d 0xc5c18d869b0d2e))) (q (q (w 0x6bc0d886930c82 0x263a417c0570d2a 0x23d620c869f10ea 0x160419c82e705ed) (w 0x21bc3548503083e 0x17a42f0857f0ab6 0x215434f840d1122 0x13ec27e88f50d2e)) (q (w 0x1a5427180d701aa 0x1a9423485ed00ae 0x21d427e40d5905e 0x13d4354893b0d3e) (w 0x11a42f680d50d46 0x1a7a06ac82f0d4a 0x240434b88551276 0x20bc35284690bda)))) (q (q (q (w 0x13d64178970883f 0x1a7c20d81ad0d25 0x215602b869510aa 0x106434f89911331) (w 0x1a8c27a88550d2e 0x17b406a8641083e 0x35641786a508d2 0x107e02b81ad0d29)) (q (w 0x35606a83e909e9 0x119a234c1830349 0x1a9a27ac29b0272 0x2302417c0d51252) (w 0xa9c1d648558906 0x143c1ed85ba90eb 0xa9c171839905de 0xeb40518911051a))) (q (q (w 0x32c1c18335121e 0x93a051c34f0d42 0xa36133826b054a 0xcd601682290852) (w 0x1a6a051c56b0145 0x6c432080a3062e 0x354353882f0d4a 0x28e17f80570d2a)) (q (w 0x1aa427589210d49 0x1db2051c0a309de 0xc8c34d40d58672 0xeec353821d0d02) (w 0xf3c2f685e30fca 0x2484354846f09da 0x1a7434b869f09ca 0x13f421384310836))))) (q (q (q (q (w 0x34c20f8693124e 0x15c34a80d701a2 0x1a6417688e30d46 0x13b42ab40d18146) (w 0x179c448840d0d3e 0x34c2cf85a30f9e 0xfa447186a301ae 0x34c437862c81a7)) (q (w 0x24a435389210d52 0x1904051869905da 0x1a52068c4fd01a2 0x34435280570362) (w 0x35e1a9833281a7 0x2332199c1af0d25 0xb44bf435380ba 0x107e3f78844881b))) (q (q (w 0x1904036802312fd 0xccc051869901a6 0x15c34a80d10d4a 0x28e10c864680af) (w 0x25aa068c55508c5 0xfb445b40d38aa6 0xcce1a4876e8433 0x1f7a231c3eb1005)) (q (w 0xa0413f455789c6 0x167e2af85b884ff 0x12721c1c56b0705 0x9d41cb449d8aaa) (w 0x13b423143938726 0x118e2778992872f 0x22aa0ecc4e303b1 0x13b42a145a381be)))) (q (q (q (w 0x36c27283ba8a87 0x13d404c45b98762 0x16642d382208133 0x13ac278873889eb) (w 0x169e11b83cc8b33 0x1c52316c0cb00fd 0x1a42320c36906c6 0x1906320868506c2)) (q (w 0xe7a323c7f50b65 0x11244834691928a 0x1a5619086f08d27 0x18ae31580b90cbd) (w 0x18ac05980b50c51 0xf9c220884c816b 0x18a618b869487cf 0x18ae16282c10df9))) (q (q (w 0x125a32fc8750751 0x12ea09ec13d0286 0xdac29d41439092 0x15c2bb46978a12) (w 0x1a6602b88468aef 0x1ef234dc0571149 0x15c000469d80ae 0x166e02b859a8003)) (q (w 0x15ea01ec0570079 0x15c08d457b80ae 0x15e02b87b08237 0x207234fc32f0721) (w 0xcbc1ca44bf897e 0x3ec20883e08d43 0x4ac25746a38766 0xfac2a1412b8266)))))) (q (q (q (q (q (w 0x3d2352c3b108de 0x9ea07ac11b0b22 0x215449a411b8e3a 0x1a9e14782648b23) (w 0x1aa608b80070225 0x69a291c52303f5 0xd123b7c4d700da 0x1ffa1a2c5790ba2)) (q (w 0x17460d585cd01ee 0xda3d8c1e70a9d 0x8ac48e47bd8272 0x1f9600282648fbf) (w 0x1aea3f7c22b05fa 0x1b40d447f5835e 0x200e01189028fff 0x25e23b4c5030ed1))) (q (q (w 0x156c2a4481d85da 0x211e0bf814c905f 0x1b4a424c233072d 0xd8441847f58fea) (w 0x15c439f811b0892 0x9e413b82730ade 0x7600e8596909b 0x110c22282ed09b1)) (q (w 0x106437d444582fe 0x15c408d88fb0646 0x9e413b82730882 0xe943f744418886) (w 0x1c7412285bf0746 0xc7c19286fb119e 0x9cc2208743064e 0xf1a139c27904ee)))) (q (q (q (w 0x640fd43a38462 0x1106176876c874b 0x1f441864443869e 0x165e03681aa89b3) (w 0x44a2dfc5030a39 0x1bea42ac3b901b2 0x40c1e7486f862a 0x1aec2f185ef073e)) (q (w 0x118c218861d0c3e 0x13f41f4884d10de 0x112427683b109c2 0x1d2c2b7873f08de) (w 0xd7440e484d8ab6 0x9dc37d82bf0c32 0x140c39a84fd07d2 0x179447648758892))) (q (q (w 0x182c30886130f9e 0x25bc33948918762 0x224428d83390682 0x1c3443a84310d76) (w 0x13f427083e9109a 0x11bc22484ed0a06 0x156c3a5856f0e7e 0x24843a546738e6a)) (q (w 0x7ac3ee81aa914b 0x76c0368395061e 0x9dc437870d05da 0x106c1d2871d04f2) (w 0x13f445285370832 0x1116222870c90df 0x13ec43782730ca9 0x1cfe471873e84e7))))) (q (q (q (q (w 0x1cac43a884d0e19 0x13f439a84270862 0x15c438e855b0e96 0x17f239ac5650e8e) (w 0xe543a5c0bb00d6 0xc54386827904ee 0x19cc39584250df6 0x9cc2ad85710e3a)) (q (w 0x13f427d85650e8e 0x1bec18a870d103a 0x9dc339872b084a 0x1d1c2b8871d09fa) (w 0x9de13984fb0aca 0x6b4369885b108d 0x1cd435d82770caa 0x48c139873f09f6))) (q (q (w 0x9ce02c80788247 0x229a13bc21d1125 0x36c46542798672 0x1d0a339c4e30762) (w 0x1aee35d81230366 0xd961b284770a75 0x6fe28381bf0a39 0x141e19d82b700ad)) (q (w 0x211229dc6bb0ca9 0x7ac10946bb8a06 0x5fc2ac853a8e57 0x1d0c32a81b10da6) (w 0x184413453b8246 0x97c12d83c88ab3 0x97e40183a484b7 0x195638e853b0196)))) (q (q (q (w 0xf3a369c2e10961 0x130623788450982 0x195409183170e85 0x5040a283ce8e3b) (w 0x51638e84448283 0x1116190840d0df5 0x48c3a181450fe9 0x48c2228742828b)) (q (w 0x1b40a2853b0caa 0x48e38e870d0a76 0x16020a2c0c104e5 0x40c45842738656) (w 0x78c0f481248207 0x14fa195c123034e 0x10841e444458a16 0x7b43e5450b88aa))) (q (q (w 0x15542b587248a77 0x19560f6854a8a7f 0xf0237dc4cd0781 0x79a205c3b30816) (w 0x48c09241e78246 0x79609181e4824b 0x1fc22d6c1230b59 0x48c2d2470d8246)) (q (w 0x2ae09180aa8b4b 0x165238ec12310e1 0x48c44e45958246 0x1cfe09188c08e6b) (w 0x7da0e5c1230395 0x48c2e641f78246 0x9ee091827a8b9b 0x1772052c1230149))))))))) (q (q (q (q (q (q (q (q (w 0x48c0b545dd8246 0x1d0e091885e82d7 0x12723a3c12311a5 0x48c470449d8246) (w 0x1fd609188fc8fe3 0x245a2cfc1230b3d 0x48c49b48038246 0x21360918932908f)) (q (w 0xe0a400c1231001 0x48c43443838246 0x217e091886490b7 0x2032246c1230919) (w 0x48c3d8480d8246 0x3e609180f88f63 0x17422c8c1230b21 0x2f431f41238246))) (q (q (w 0x19aa2e8c78d0c9a 0x181a3c6c0c10196 0x21960bf860780d2 0x132434c1710e55) (w 0x59c0f3404d8102 0xf0a040c211042a 0xf0e21180e308b2 0x108c07184590791)) (q (w 0x164e0f6859290df 0x84a438c1c90919 0x123243ac1e7091a 0x224e10a821103c6) (w 0x72439f848d03fd 0xec41dc41ff9126 0x6ec0538070913b 0x29e09181250306)))) (q (q (q (w 0x5ca091c3b10775 0xef20b9c0c905c2 0x74c43a43bb8892 0x2062b08081038e) (w 0x1caa0e3c0e71021 0x59c05341d390e2 0x29e0f6820f02be 0x492026c17d0099)) (q (w 0x74c449417d83c6 0x792395c56b017a 0x21c64ae821502ce 0x1a8a0bec1e902f9) (w 0x2002351c7a30f52 0x115437d47a38ae6 0x123a37dc90d0846 0x221c39448758596))) (q (q (w 0x2aa443c0d901ce 0x224e449871d02be 0x216a452c7a907c1 0x15b42d241f983f2) (w 0x188c260456d82fe 0x171e2e385c90be2 0x206a2e4c41b09f1 0xb6c2d8481b81c6)) (q (w 0xb841d642d185a2 0x22de24284b085b7 0xc12439c46f10e5 0x4a424a48c18466) (w 0x7de0fe81f68253 0xf220fec0c51125 0xe5a449c457044a 0x8b41e448cb846e))))) (q (q (q (q (w 0xee2469c42901d2 0xb641d648e18322 0x23d616b84b491db 0x123a040c0c50101) (w 0x74c43848fb859e 0x57c2ee41d38176 0x1d523ecc7d903ae 0x5f410748718a76)) (q (w 0x29a47ec17108ba 0x462053c1ff0a1a 0x5242ee490d8056 0x34606881e68293) (w 0x127c3a145dd8a96 0x15241588600893f 0x6b40fd46018a1a 0x694405814c8e87))) (q (q (w 0x169e27885a6829b 0x79a0a8c1510915 0x11f4259480b88ba 0x1cbc1ff874c88fb) (w 0x8b407883c4921f 0x8b60af820e81e3 0x45a1e2c1af03f5 0x122449a4911891a)) (q (w 0x3e607c8910922f 0x13063e787770981 0x249e05d80690125 0x1a6e04a80330d35) (w 0x692452c8a507c5 0x3ec2d1893382fa 0x79c48b493582fe 0x5f248bc73f03aa)))) (q (q (q (w 0x3dc35449378b46 0x1fe611287f8928b 0x49223ec2cb08f9 0x3f429a895988ba) (w 0x257629884cd0a22 0x104e20984150dfd 0x22fa44ec3f11139 0xa6c3de496b8eee)) (q (w 0x224e21088928f7b 0x1a5a2dcc3f10b71 0x139c477469789de 0x5ce014817292e3) (w 0x113a3b4c4ed0ed1 0xfac339444f89c6 0xd9627683648ce7 0x1e8a1ddc4e10775))) (q (q (w 0x157c4a147a3818a 0x136028804c9287 0x23f2028c4e11055 0x13b42e3482b8ad2) (w 0x130627684c08b8f 0x2242053c555014d 0x2c401e489187ee 0x14d42888958807b)) (q (w 0x121425948fd8a62 0x109439849598596 0x1e7c38c498f8e06 0x193c1f686508f3f) (w 0x72c30d81249323 0x186e26685308397 0x16c24c9c50f0b75 0x34485499785de)))))) (q (q (q (q (q (w 0xecc20782290fd6 0x26660f686009217 0x12ca4cdc9170f11 0x3417e447f88fe) (w 0x26861188825133f 0x257439f820908fd 0xd3c16e87a7082a 0x24a4291447f8ad6)) (q (w 0x14342da87728f4f 0xecc20787ea8b6b 0x8440a482148ee7 0x23661a488d88293) (w 0x17224d1c4d70ed9 0x20ac25a45c98aca 0xc64390482b82e2 0x1cfa4d3c5c9134b))) (q (q (w 0xd3c4ae8171128a 0x22bc3d4495d8ad6 0x186c26883e10f2e 0x1aa230dc0fb0a62) (w 0x3ec4ae861b0412 0x15ac0ff834f1336 0x1e5c20e88ba8f2f 0x17263d385c9134e)) (q (w 0x1e5e1d980e91049 0x1722053c917014d 0x8040d245c9863e 0xd3c30d81ff1346) (w 0x193420e847f0ad6 0x3ec18d83170c92 0x1e9c2e482ff014e 0x29c4b68658814f)))) (q (q (q (w 0x22ea053c7a70b92 0x100437a447f863e 0xe42202c4050dfa 0x9ea2e4c26f04e2) (w 0xc7c36b461b86aa 0x186e1a4861a8f4f 0x9ea0a4c56b0291 0x197c19987a985b2)) (q (w 0x32c2b3834f075a 0x16b60be85ac8acf 0x22da24ec1ed0939 0x22ee39f852b0412) (w 0x8a4210898911fd 0xbbc17a445588aa 0x6c432b49178692 0x21ec405820e92bb))) (q (q (w 0xbbc04383369017 0x61429140878a1e 0x143e26b81a4866f 0x164206fc0df0331) (w 0x12c2291c1d503ce 0x1646153845d025a 0x1bea230c46104f5 0xc6c37946fb8462)) (q (w 0xac615884b090f7 0x72439f87f1116d 0x217c2c887ec916f 0xde449145918902) (w 0x26260d9864c90bf 0x116c08d842f12b1 0xc6c3b880870de6 0xbfc090849d0726))))) (q (q (q (q (w 0x21e3ec81d302e2 0x21a0e9c73f11f9 0x1932043c1d300ba 0x1b2c04383938362) (w 0x22ea043c6030e42 0x5f43d981570556 0x4740b881ff01ee 0xd541a4811b090a)) (q (w 0x9a430284b282af 0x10bc01682cb08fa 0x1cfc405831b0de6 0xd541a4811b02ae) (w 0x1c43e4415782e2 0x9a608e872b02fa 0xc6c324445b83a6 0xde413d447d863e))) (q (q (w 0x127602e85bc890b 0x662259c0cb0cbd 0x7443db80e709a2 0x265c16483a681cf) (w 0x159c328419987b6 0x11844b28680874f 0x21ea301c34f0462 0xce43ef4605862e)) (q (w 0x193437186ca8d03 0x1cae18b831f078a 0x257a298c8d50a61 0x30404c8533099e) (w 0x2660eb835900b2 0x75e238823b0f0d 0x1a5a238c8bf0e91 0x1a40f7453388de)))) (q (q (q (w 0x1dc621487ea8d2f 0xfce32883f30cad 0x11a648881e308d1 0x1ede0398935014d) (w 0xeb44b4838305c5 0x1f261a780cb0966 0x21a3ecc3a50e55 0xc5c279856902ae)) (q (w 0x1cfc10082a0810f 0x4cc009415789ae 0x55c29784670f7a 0x26411582f9099e) (w 0x1740ff80c7005a 0x174433042a186aa 0x8f400044678c9a 0xc14093804d0b36))) (q (q (w 0x4942fa81df03c2 0x3dc45886a50b8e 0xb9c0d281bb01e6 0x81c11582f909ae) (w 0x22403d807f00ce 0xb441a86cb0e36 0x119c02e837308de 0xa8429f85290a4e)) (q (w 0x26433586050fbe 0x1c5c32680870e3e 0x1f6418b84eb0f3e 0xbfc13440878146) (w 0x159c2b4834f03a6 0x127204cc0870fb2 0x55c29841bb8ad6 0x55e0ff800f0eda))))))) (q (q (q (q (q (q (w 0x2642b585bd069e 0x21e18f87d9010e 0x1ddc1cb83031281 0xb5c13d40998f9e) (w 0xd3c37d41d38596 0x193419a8604847b 0x21c3ec831705fe 0x8f62b4823c84d3)) (q (w 0x1f642b580cb03fd 0x11f40ab88a28543 0x9a41a782a10ad6 0x39a043c7d9010e) (w 0x134c3b840e78ad6 0xc7c043426987b6 0x15ac19a87c8810f 0x1f6417f83a70376))) (q (q (w 0x21c32883170e32 0x123446881248543 0x2584268851101be 0x15ac0d886cf03a2) (w 0xc5c38c834f0fb2 0x207a043c2a1010e 0x244428881c903c6 0xb402e808901f6)) (q (w 0x21c3268605083a 0x1cac3db872b062e 0x159c0dd4089810e 0x2260448087014e) (w 0x1f640448935010d 0x6ee1d286048113 0xb8c0e4802901f1 0x12cc1d6814912d2)))) (q (q (q (w 0x29c1a7856b0196 0x104440d8605047a 0x6ec04380890766 0x29c1a780e6814f) (w 0x29e04486050376 0x103c3cb890b0e55 0x21e0538089010e 0x22639083150dfd)) (q (w 0x29e04384fb0aca 0x1922073c0870111 0x39a07cc3150632 0x492053c3a5014e) (w 0x145407e83df023e 0x200c2a484cd0a26 0x39e0f6855f08f6 0x3f627e841b0e85))) (q (q (w 0x47e19289210e81 0x1d0419089810df1 0x47c329806d1242 0x1b4208fc7490e16) (w 0x1be447281498362 0x194c4278741064e 0x1c2c08f871b0d8a 0x25bc338411f8e92)) (q (w 0x99a0ddc3390682 0x1be44a6802d001e 0xfa41fd83f90d72 0x10e41eb83cf0466) (w 0x12ea0e4c06d0876 0x6ac26c81dd06ba 0xf744c0824a847b 0x13f4186830f055a))))) (q (q (q (q (w 0xa8603681a709ae 0x150c39982ed1119 0x13f421c843b07d2 0x6840ee80f300da) (w 0x20a41e841a18542 0xfa41ee873309da 0xd74188823309fa 0x10ec21c843d0342)) (q (w 0xa840ee80f300da 0x246c0dd871a8343 0x8f430e87630a36 0x6a40bf86d109c6) (w 0x10dc49487450342 0x6860368439087a 0x4040d083c50e81 0xc8446386f88377))) (q (q (w 0x8f4065871a847b 0x17bc0e487331186 0x774079853d0c3e 0x10f40bf87590352) (w 0x1d04273806d0872 0x103437c41a98342 0x1ae448d871b0642 0x1b40d486d10376)) (q (w 0x256a0d0c1a10e82 0x6a619386f90482 0x194c0d4883d0e81 0x6a6385811f0342) (w 0x8bc0ddc34704f5 0x1c2c17687f50eda 0x43410741a98352 0x7442b581a5021b)))) (q (q (q (w 0x1b440bf89371156 0xe942b187410362 0x8f644388108393 0x1ccc12282d711d5) (w 0xff41f686f90e7a 0x1ca411e83e90806 0x6f40a483a5038e 0x18742f187630a3a)) (q (w 0x20f43a084db12e2 0x10f421b81c90e8a 0xddc13d86530872 0x6840d4835d06f6) (w 0x1aa20a4c70b023e 0x25ac30541a981f6 0x744345884106d2 0x69a0e3c1bd0c1e))) (q (q (w 0xda40ee868b00de 0x210a0e4c4710a7a 0x1be20e3c70b038e 0x1ccc2ff823d8646) (w 0xc943a081c709da 0x23bc3bc8520838f 0x19c43a283690682 0x183c0e781d10d16)) (q (w 0x6f421c843d086e 0x1c2c0e384b71086 0x10e421e81c8838f 0x71c32941c98a6e) (w 0x6c432941c78e36 0x6840a481c70da2 0x1102150c11f0e16 0xce44d143358672)))))) (q (q (q (q (q (w 0x1d8c310851b0392 0x10f421b85ed0be2 0xfa427f873c8393 0x1d140e48787072e) (w 0x139427684391252 0x1ccc11985eb0e52 0x20b43b641c9848a 0xd7445f861d0ec6)) (q (w 0x72421e84370616 0x1f921d3c2ed09c6 0x245c13d82f9054e 0xbb4185879b0456) (w 0x7260e483a70e8a 0x72427685ff0e65 0x1b441508741047a 0x194c0a4871b038e))) (q (q (w 0x47e385811f0342 0x9bc16b848f0255 0xd9c1d0412b823a 0x6862b988688293) (w 0xc34187838d0495 0x72635483a4838f 0x75622e81d50a69 0x8f632581b10e21)) (q (w 0x116a150c4fb08fd 0x1fba1b3c34f0ad6 0x15ac0cc82c9055a 0x180c150826f069e) (w 0x158c32c83330ad6 0x55c2de4199810e 0xd3c2b583a506ce 0xc2a0abc19905fe)))) (q (q (q (w 0x55c11e41998482 0x55e0ab86c90ac6 0x168c49b822d0395 0xe942b5815703a2) (w 0x12c20abc443069e 0x139c38a41cb855e 0x6661bd8198845b 0x21e41a7865f04f5)) (q (w 0x55c06583330ad6 0x24c0368398847b 0xb8c06b873f124e 0x15ac1d4865f075a) (w 0x8f4065884d0666 0xd3c0ab83830ace 0x35e1bd894e8127 0x55e29084b90a49))) (q (q (w 0x8f611484290791 0xa86243824707bd 0x178c2f781030771 0x11bc418861d0c3e) (w 0x112427083b10d76 0xbe4198835a8207 0xd0445342e385fa 0x3042b788008663)) (q (w 0xd3e0c187f08667 0x6821b3c0e10221 0xe1413d41a1817a 0x24f418743838716) (w 0xe36176806d03b6 0x21da151c2a300ad 0xfc40814399869a 0xf3c11f83cc874f))))) (q (q (q (q (w 0xe942b88790847f 0xddc1a383a887a3 0x9d41bb881c87af 0xabc0f6854c87bb) (w 0xf7e2b0837d0496 0xeda1bfc37f1101 0x8d402b425384a6 0x5fc2d2819a846b)) (q (w 0x6940868810876f 0x1952086c17f0ada 0x1c321f6c1ed0ff6 0x13ea1fdc2630b42) (w 0x1b6c0e28195128e 0xff607286da832b 0x103638183230cb9 0x1b0a21bc83d0e49))) (q (q (w 0xc6438a44398032 0x1c9432e82f905da 0x210c0cb84390022 0x1d5436d819507fa) (w 0x65e008899e832b 0x12e02582ab0085 0x19720b1c1630155 0x744c742ab8e86)) (q (w 0x3cc1d084490bbe 0x22b40d282c50932 0xfa42b782070ea2 0x13f427d86410c76) (w 0xbb405680bb018e 0xbe403f833909ae 0x1740038011032e 0x24a43ab883d0e4a)))) (q (q (q (w 0x25f200ec6c301b2 0xa3c1724387870e 0x1d5400e82aa8873 0xbb418a8714803b) (w 0x10c4381805d107e 0x1d5441e872509fa 0x13142d942ab803a 0x4400682f88877)) (q (w 0x1ebc206443d85da 0x65400e82ab086e 0xd2c13d401d8eaa 0x91c42b419586ae) (w 0x65c1a681ba8557 0x6cc450865c8377 0x10341e286da881b 0x103600e86c30022))) (q (q (w 0x65a21bc34d11d9 0x17f405d8395065e 0x76c03689510376 0x6c41fe41bb85da) (w 0x7420681bb0cba 0x6c41fe86c28377 0x1c921cac01d0366 0x344ca43fd862e)) (q (w 0x1c5400e83fd0196 0xe561ca865d0376 0x740dd83fd0e29 0x25f200ec395074a) (w 0x10ec0c941bb86ee 0x17a42f3857f0c26 0xe5622484e3073e 0xbda1fec9010e05)))))))) (q (q (q (q (q (q (q (w 0x25b41d2440d8696 0xe6c3c284fa8877 0x116e2ae88a88887 0x119e17883470ed9) (w 0xd6a238c45f11e9 0x9ea24ec26f04ea 0x199417b44b38482 0xfa25bc3390682)) (q (w 0x21442a4415582aa 0x12ee1a6827a8973 0x1a9a064c0c905b5 0x142442242db849e) (w 0x16bc2d4858311ba 0x136649486d8898b 0xeb41bb82cf0f51 0x21fc25d43778752))) (q (q (w 0xdde1bb834706ee 0x1f3c2f282530f0d 0x94e1d8860b0c22 0x204c27080d5120d) (w 0xfa421386cf0d9a 0x13ec27e82ed12da 0xafc26c83610d92 0x20f436586ad0daa)) (q (w 0x112430c40d58dae 0x106c21386cf0d9a 0x140c06a84fd07d2 0x1ab436a82bf09b2) (w 0x35636b883d0d96 0x35420dc9210db5 0xc5436540d58dae 0x8744984427907a)))) (q (q (q (w 0x184408485e5077a 0xbb425b8051114e 0x225c366881309c2 0xafc20484d90a06) (w 0xebc21e83a28213 0x111c08385ef079e 0x186442586cd0c3e 0xaec2768103108a)) (q (w 0x136428181090d9e 0x41e36a82bf0812 0x1b2408383230c89 0x248436d86ab084e) (w 0x20f436584fb0ade 0x1b241ae8880820f 0x4261b4867f06c2 0x35449086db020e))) (q (q (w 0x35636b883d0d96 0x1b5435584ed0205 0x24043d786cf07d2 0x1b3426c85ff09fa) (w 0x1b5c06a86c70bd6 0x1b1c1e886cb0212 0x1b5c20d86d701aa 0x40e1a7820e81ab)) (q (w 0x8fa083c21d1065 0x1f3c3bb8109898a 0x1c740b180a4847f 0xaee16b891882c7) (w 0x99a1d1c4570815 0x129c08c43bd804e 0xef412e80e911a6 0x9c13543bd8452))))) (q (q (q (q (w 0x222a1dec229077a 0xacc0aa424b8496 0xace074877082ab 0x1b1a1e8c2310f49) (w 0xc8432286c91306 0x1d82205c325062e 0xb143f1441b8ed6 0x3460688600884f)) (q (w 0x25ea253c5550bb9 0x8cc1e644b78c36 0x131617384c70616 0x1db226cc22b04c9) (w 0x9bc37244ff8c36 0x144619286d68a13 0x46228ac55311e5 0x1b4a290c0e9004e))) (q (q (w 0x223a0bac1750ae6 0x17444a452580ba 0x14a617685248a4f 0x124a298c0c100fd) (w 0x14a44bf45358f56 0x1a8417b453f80da 0x158e27980d48a87 0x19142b2c3250d95)) (q (w 0x159e2b186d70a7e 0x1b1a2b5c2ed0fcd 0xd1c13d83270332 0x158c36b853f0c8a) (w 0xbb417b82ed0ace 0x159217bc2ed12a6 0x1b5c29f8645069a 0x10da2b2c4410ac6)))) (q (q (q (w 0x158c28845678ae6 0x1f92288c53f0c8a 0x1b1c25982c9001e 0x14fc322827b064e) (w 0x1b2c17b85630dae 0x1b2c23385650a22 0x136c2df400f8a22 0x216c0a987ec85ef)) (q (w 0x54e2a9850d0a96 0x119e2a784d10349 0x237a116c08b0459 0x195a124c249055a) (w 0xc9c37845118366 0x159623f871108fa 0x3b2288c5110e99 0x9aa076c17d0b4a))) (q (q (w 0x35a16bc22305ae 0xd342d840d7819a 0x13cc1164583868e 0x16862aa8998845b) (w 0x1592044c6050111 0x73406f456580e6 0x168e2a9879c81bf 0xaea0dfc4e3037d)) (q (w 0x7a407642bb8842 0x16a62aa878e81db 0x75a2c8c5530b21 0xe2c20d41d789e2) (w 0x13c62b488b68837 0x94a2d7c5691055 0x12f4262425387de 0x2c6058869a897b)))))) (q (q (q (q (q (w 0xe8a126c3df0499 0x144c42f43a3844a 0x51c1f043df8aba 0x1420a3c4cd1012) (w 0x5bc48644c58a06 0x21ac00882648b7b 0x1ada2dfc17f0fee 0xd1c1ed45dd86a2)) (q (w 0x9c4ce43db85de 0x12e444d81768bbf 0x7b41098211025a 0x144c1c4854a825b) (w 0x1bbc26b852482ef 0x8343e1438980f6 0x1c8c18b875309f6 0x22a225cc7c50196))) (q (q (w 0x6cc36045e98abe 0x17c1c445ed8cb6 0x1b425c87128713 0x23e21c4c38900be) (w 0x12e602f8525000e 0x17d6466832f03b5 0x6740de80d90d21 0x11a2301c4490336)) (q (w 0x12341b3446981f6 0x11aa1b3c1e302fa 0x35214dc1390536 0x118429640d58816) (w 0x129c06883850c36 0x102c36540d18a1a 0x158c36b8101074a 0x3e00786c88817)))) (q (q (q (w 0x239a117c22f05f9 0x144194461804e 0x183e00387ea894f 0x20242a7463b89a6) (w 0x158c3d3448b8916 0x8c48a400f801e 0x102c35580d50d96 0x1ff2007c00f0c8a)) (q (w 0x4b206ac1251012 0x1584040812d82c6 0x58e2af87d28103 0x3a205c4f10a5d) (w 0x1f4c1d2452f8b3e 0x84c1a788828ac7 0x167e2d2800e869f 0x233a0e8c1d1001d))) (q (q (w 0x233a1bcc3790702 0xea41d58347059e 0xe242f642cf886e 0x110c18c8722886f) (w 0x17b63a983890cb6 0x17b21dbc065076d 0x21643894437886e 0x8ac1334437886e)) (q (w 0x191643988448bdb 0x244a32fc34d045d 0xff43a8466180ee 0x1a34480868287fb) (w 0x19c647186fc8ccb 0x8340cd80750eb1 0x66e27d817f040e 0x19fe132849d049d))))) (q (q (q (q (w 0x1dc2ff822b0fbe 0x176c1d082b500da 0xd041b485570c2a 0x2b433a874f0e3e) (w 0x1ec13082f880ef 0x2c426b804f09fa 0x28c0ee81e1034e 0x1cda130c73d00e6)) (q (w 0x9840ec84ed0bfe 0x176c1d082b900ee 0x155c30b86150b16 0xda40cd800f0386) (w 0x18dc33286750682 0x31c05d80c10e3e 0x24841fe80ad0196 0x19c448089290e9e))) (q (q (w 0x13d203bc671120a 0x16fc15a83a106be 0x2274091823308a2 0x17942ed83d306ca) (w 0x184430a87cf0eee 0x2dc1a0851f0c16 0x73c499867501e6 0x1f0c2be80d9037a)) (q (w 0x13b41d880650fee 0x1cb439b86bd09c2 0x109420c84310a06 0x1ba432b871f07d2) (w 0x1d443a786fd0e7a 0x24a4471883d09fa 0x3c0bf80771242 0x9863a186568247)))) (q (q (q (w 0x98215cc0610ef9 0x1bf43d7812300ee 0x12d447d84ac8247 0x48e471812286bf) (w 0xff625a88750959 0x1d0a20cc0711171 0xbb415c45bf8f5e 0x199606289548573)) (q (w 0x20ca1fdc3b307f5 0x80444c46718cfa 0x3c0bf806d0eb2 0x1a2e18b870e8ceb) (w 0x3a33ac74d0cea 0x144435e468d90ce 0x1a6e41a800e8d23 0x1c7c09186750d22))) (q (q (w 0x260c345871e8ceb 0x1d3433a895d0e9a 0x1d3233ac6fd0246 0x195a345c1230362) (w 0x19d437e868b120a 0x1d3419286568d17 0x1a2c007805b0246 0x19d638f86fd0cea)) (q (w 0x3a034c0690bf9 0x6c434d468b8362 0x242432b8691874a 0x48c3a686fd0cea) (w 0x11842ef846a8ceb 0x5c421788150a42 0xb7616e8573074a 0x11aa081c1030299))))))) (q (q (q (q (q (q (w 0x70c31e414d852e 0x5b60b68470852f 0xb7633a809305b9 0x3a230c595001d) (w 0x6841d245219112 0x37c0be810c8b2b 0x15cc1d2868b02fe 0x177e065810d8c92)) (q (w 0x43616e810d0ce9 0x18bc01e80670bf9 0xce41a1810b0192 0xdcc3ad877b0c4a) (w 0x7b409386830e06 0x1b740ee817d03d6 0x24c38084db0df2 0x6f43d1866709d6))) (q (q (w 0x4342b185730e6a 0x19d42b986f10bbe 0x1a4432440c985ba 0x4362b983770196) (w 0x322275c56d0d15 0x32616e8675021a 0x18a2086c24d0615 0x324379805d124a)) (q (w 0x7b42af8212849b 0x158e46b800e85bb 0x9342b6c3250c91 0x672126c0c90de6) (w 0x177e0bf8065032e 0x192a21bc835086d 0x17f6007831711ca 0x53417781d30961)))) (q (q (q (w 0x22bc3d087df0efe 0x83410485a502fe 0x16e02d81c5039a 0x93433a83250bfa) (w 0xc7c326414d801e 0x169447287048b4b 0x19d40a6805b001e 0x16e007824d0192)) (q (w 0x16a03ac0751199 0x16e007817f0b9e 0x22cc067414d878a 0x3ec016825d07c6) (w 0x16bc1fe82df08d2 0x11740a6842f03fe 0x934064817d0fe2 0x7ac0f186750ad2))) (q (q (w 0x7fe0f4873f03d2 0x15a40ff87b30299 0x21c38241ff8cea 0xff60b2820e84bb) (w 0x5940a6842f1289 0x19d412681ff0e7e 0x5963a1800e829b 0x106a0ffc4430e45)) (q (w 0x202126c487048e 0x2a40384081818a 0x11a60f4889e8837 0x19d21dbc17f076e) (w 0x121e21d871f062a 0xedc007853f04c1 0x986243870f12da 0x121e2ff83230d5d))))) (q (q (q (q (w 0x6ac26b87dd061d 0x121c29f86428b4b 0xcbc376448792da 0x25443ee876d0356) (w 0xbb427d87e9061e 0x1fda2d7c09b0876 0x18408345cf80ca 0x2cc2f2863d0776)) (q (w 0xda426283a10c22 0x174c2eb89210cba 0xafc2e7800f01b6 0x10f43b686490672) (w 0x100422485ff05da 0x24a432d41078c9e 0x225c2d7806d020e 0x1692083c48704c2))) (q (q (w 0x18fc037860903d6 0x592083c53f020e 0x41e083896d10b2 0x149c40c88bd04f1) (w 0x7e060807f003e 0x181c41c80c70089 0xd6c14782990c5e 0x135c177850f093a)) (q (w 0x175c17c82fd084e 0x1d7c2e981dd043a 0x199c0e1834103b2 0x112427280db003e) (w 0x1c0449087030a06 0xd84277805d1252 0x7e32489210e06 0x1bc2022c55b0259)))) (q (q (q (w 0x7e20286f5003e 0x2fe02c80bf1271 0x9840838315003d 0x4b607e88970876) (w 0x18c4293815d04f1 0x1c4c49c807f0892 0x139415f892900ba 0xcc20b2c7150c96)) (q (w 0x24a438942798892 0x19a40ae82790663 0x59406380c10c62 0x4b432589210e2a) (w 0x7c15f840509ca 0x225c21d810701fa 0xc54383412d84c2 0x225c07e801f025a))) (q (q (w 0x17fc08382610876 0x3a00fc96d03f6 0x191a00fc01f076e 0x112427085e30ec6) (w 0x1e0419c852681fb 0x18cc03f815d0586 0x19ac3c680bf00b2 0x1c9428186f30d66)) (q (w 0xc12083c4fb0ab6 0x7740d3806704aa 0x181c34383730b96 0x64c02782f909ae) (w 0xee410e84c9098e 0x18442bf85e50776 0x21842e1861d0c2e 0x13bc08381c301fa)))))) (q (q (q (q (q (w 0x7fc224855b0e4a 0x14fc27d8705014e 0x139435980db0802 0x1bcc38b83b7001e) (w 0x225c4b682610bfe 0x1932053c01f0876 0xedc00780a70e86 0x24ec21d801f12da)) (q (w 0x29e09b846a803f 0x41e13d8195045d 0x3a096c7db0989 0xbbc20641658ce2) (w 0x9560128862845f 0x9ea02fc05f001d 0x256a130c2d50592 0x18ac31b427986ba))) (q (q (w 0x18e031800e8593 0x30a16ac3410cd1 0x1de443040c382de 0x19221ddc6bb076f) (w 0x98413544058f5e 0x8fa206c22907b6 0x1443c1860b057a 0x13b4237844907d6)) (q (w 0x422028c5030762 0x14419f839d0a6a 0xec427686bb06ca 0x11bc224850307d6) (w 0x426115828c80a3 0x3a11fc3490ed9 0xb4c27841cf839e 0x9c61388992851b)))) (q (q (q (w 0x203a0e2c1c5001d 0x1de4262439d87d6 0x2072028c4e100a2 0x9c221dc49d065e) (w 0x8c435a42718692 0x121e28988cc88d7 0x3a278c06b1295 0x133c17c4535902e)) (q (w 0xf9620a83e48a7f 0x4a622681290771 0xc420fbc38f03ed 0xc1e0368663060e) (w 0x92a188c603001d 0x1de42ab424b84ea 0x15a40ea45a58d76 0x1c140ed864c83ab))) (q (q (w 0x3a2d7c101074a 0x734007419d833a 0x67e0cf800e839b 0x3a032c065001d) (w 0x5fc00740e581ca 0x170e3ea800e82ff 0x3a2e7c7f7001d 0x228400745fd9172)) (q (w 0x15f62be800e8bff 0x3a301c843001d 0x614462460790da 0x18ae435800e830b) (w 0x3a317c7c3001d 0x19f400746338efe 0x190e371800e8c6f 0x3a0c0c181001d))))) (q (q (q (q (w 0x1674007464791ca 0x19c63d0800e8b3b 0x3a33ec865001d 0x37c00740f181e2) (w 0x3b6076800e81bf 0x3a1c4c389001d 0x19ec00744b98972 0x66e0cd800e8cf7)) (q (w 0x3a21bc437001d 0x106400746618cc2 0x3e2ef800e8833 0xf4033802300f9) (w 0x18c417b851f0512 0x18740b9810b0ec6 0x1d6c09381350c4a 0x1f4c34281dd02fa))) (q (q (w 0x136c36f870b0342 0x6f41ae87a30cd2 0x1c54281822d0e6a 0x159c2b982cf06f2) (w 0xe9404987130196 0x1c3c06483270c96 0x1c143e6825e80fb 0x107407d88a482e7)) (q (w 0x11bc18187868343 0xa3c2d8422d8776 0x1d942ab425f865e 0xbb43df42898682) (w 0xc0e02e8826859f 0xde620680051145 0xd1c176819904f5 0x153a0ccc441069a)))) (q (q (q (w 0x151a103c547040e 0xc2a206c513070a 0x10841e0425b84b6 0x22d2112c22508ae) (w 0xff21e0c1710abe 0xc843e643fd8abe 0x1904144871288af 0xb0449089290e2a)) (q (w 0x1f3406386690c62 0x19c405680bb0182 0x10840e9826a8acf 0x18a415983c48bbf) (w 0x5cc11882f909a6 0x1c1e342b38ce2 0xafc3c1807f088e 0x11bc2b384e30e0a))) (q (q (w 0x15c41f4870f0a06 0x1c2438a86f10e26 0x24a427d84fd0dc2 0x1c4400f89210bd6) (w 0xce417c84d30566 0xace33883030462 0x1c4217cc3b70ed1 0xd044834303907a)) (q (w 0x1643788669057e 0x1c5418187050f5e 0xfac22484e10ab6 0x15bc387801f0e12) (w 0x261438384fb0e22 0x261438843b78e22 0x1a0e27d87108acf 0xafc48382770eb9)))))))))) (q (q (q (q (w 0x1c5423787af0de2 0x11241f586830ab6 0xec427086ad0e1e 0x1c241db85670e0e) (w 0x1c441818705003e 0x50a13bc7110662 0xfdc23782c502ba 0x1c4c49487108287)) (q (w 0x159e4908710876f 0xa2416282c10245 0x30406386690c62 0x1c541db80ad0e22) (w 0x1c1404d85670c82 0x26e388819b0606 0x26e04d80bb0d09 0x6020cdc339001d))) (q (q (w 0x606388809b00be 0x1ddc35d867d0c81 0xc0c382851f0c16 0x60438985030336) (w 0x1c4400f87090e2a 0x138433887068337 0x156c2b7870f0336 0x1c4c0e281bd0d06)) (q (w 0xaca0c0c7110302 0x1c24339870700ba 0x1c4413b86b1003e 0x66c471870e8337) (w 0x1c142ab86110bca 0x248438a81810606 0x60638883310e22 0x19a438883330e1d)))) (q (q (q (w 0x164159419b8302 0xe9a160c1810cd2 0x16438381b90c82 0x1ac418187050582) (w 0x1244022871509da 0x26c0c086690336 0x1c4400f870904ee 0xf14022c7110662)) (q (w 0x2ec29781f302c6 0x39c20a86948137 0x1ac20b1c173008a 0x1f7a0c0c42f035e) (w 0x201c04d819b8d3e 0x5b4467409b8abe 0x26c32a85930a26 0x1bc402d8181100e))) (q (w 0x1f42af820908ae 0x40a03ec0450e1e 0x58c03e809b8f66 0x1f6387855f03da) (w 0x58c03e8943069d 0x1f6387855f03da 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222655533957126),(1,96768366002317),(5,96768366002325),(7,1802292),(11,130868802688602808906743815),(12,1843241),(14,17047003262),(15,2040039),(30,389300641935232441916208542080267184160785),(34,117658012811350),(37,7637744768020833730696),(38,130869245478019521155612691),(40,172884213875445638384442215364310881337410),(42,92919471251609),(43,262470492037476332793191841836),(45,66527970263092),(47,10268876852),(49,10537312308),(50,1220660),(52,10738720921),(58,623989487689456338363210735767),(59,136899466231880),(62,1148535562992222294),(64,140203840512157),(67,16979533911),(68,136354475868247),(69,139654620700759),(73,2072801),(76,124826276857168574034927678),(77,1153054011194589372),(78,703178657696796512912113115156),(79,5760439563852157033776580529463316),(81,548888),(82,140750106132625),(83,1135037413527748797),(85,12685000861),(88,386578382959305066761281567924922548912145),(90,711654512695975969),(95,10537345169),(97,1153024870042542225),(100,123703179214920),(104,1153061709319807191),(105,1148557009375518910),(106,1148542163887702188),(107,1153045214095073425),(111,97868146090036),(114,11342749748),(115,140203907678439),(117,3121511),(118,15369494580),(120,1044961022799585332),(122,32038674249289998237229062),(124,109961364119639),(126,126035128889807458127020068),(131,119860593139860),(132,1044961571750092936),(133,3547423),(134,77077507516138492660433096),(141,1008926177124515936),(143,876630),(145,16711024712),(146,12483674284),(148,7464808182514804135206361469042733),(149,628946386297930151885490462885),(150,13171547294508356771932),(158,13577312602188096593959),(159,108203214755541699464142895),(160,108203214755541699262930991),(161,314470925933356883127793164305),(162,10537345174),(163,77078282337941882249027756),(164,106389051208812818512216095),(165,1144046262788145329),(166,1144053401694109768),(167,38388006967746293205008422),(168,1080995317645164711),(169,1148557009375445212),(170,16040312975),(171,1711436585126035516),(173,2576168112700828905866535981408297),(178,118210117664820),(181,12483698833),(185,117658012614742),(186,1085498367919530129),(187,1153061707037786271),(190,1564844),(191,1466420),(194,1135011021691519029),(202,14832746653),(203,1802405),(204,15101255881),(205,67708074110159691688689817),(206,97867541938228),(207,103365100077108),(208,76775645023140105405448361),(212,127558852411561),(219,130870721258093759498174490),(221,123709756727446),(223,1711436585125765173),(226,12617719860),(227,8486470663288422391958),(228,127558449758374),(229,77380144848943670346965168),(230,12684992564),(231,12684861492),(232,16980090932),(233,132505782591689),(234,139104395952301),(235,108203030288100962368938063),(236,314474553264218049226603929629),(237,14899929241),(242,12819202207),(243,17114325164),(247,87421443293320),(251,9445881516149850865823),(252,9445881522749269835967),(253,1376296),(254,140752589234333),(255,138555176222816),(259,1148555359906676897),(261,1085493419378811016),(268,13208413748962578186278),(269,17114800369),(271,107599010100150317097787465),(272,178125984563269),(274,1085493419445952713),(278,59485528986915326377045499185126367292),(279,14698127508),(282,32702415033070910310111986987623380248706257633324),(286,1062975419631083684),(287,16980336850),(292,9408965495159881523390),(293,1148544363515273416),(294,1153061707843297487),(297,7727890247903465320234632484626505),(298,127557309112473),(301,584376917737195185381775278217),(302,1139533865389334624),(303,9150589484786903531640),(304,123709689569481),(308,1031445274437165220),(310,15053020595190753755202),(312,1153060608935755995),(313,1022574140041488767624826994738),(316,14430027871),(317,14631420108),(319,37783433336941040001228877),(324,314474552489441279634735104029),(325,126035128835749417312296977),(326,9335137998563494568081),(330,633901773896658357116427010258),(331,5756068766864311230488),(333,138554371768461),(335,108203214755541699263078479),(336,9408884439714182652111),(337,2150170653798176453410861072367660),(341,1040455223410835663),(344,77380144848951916751347888),(345,1031441972680884310),(348,14430052509),(349,9445818459157327061168),(355,2271892346101135253292025345753104),(356,8855337954478413062225),(359,140202162643145),(360,9150598490336890331256),(362,7895909093815544946774),(363,1085495067304075400),(365,569519219118942952499858407560),(366,140203907219616),(369,9298167931629485654164),(379,14020097521899533074492),(380,38388006967746293205024828),(381,120960709066900),(387,1035949974515679385),(392,3610635377484837824569632715669556),(405,11946786966),(406,129661795582611912733114394),(408,136903559970902),(410,1761373),(411,136350717378613),(418,262472305979671133941301526556),(425,9298167939327006572697),(431,5192925804921273141655916256821422),(434,14093884496543895789647),(435,105014703210632),(443,1153054010859249824),(444,1044961022732632265),(447,15101255839),(449,140202699579596),(451,120410952949910),(452,138548733771828),(454,126458267238553),(457,1008889887535661109),(458,309519165776233357734404456468),(459,13208440776058035019846),(460,1153045213423935648),(462,13134644792563942072388),(463,107598678099293235598630948),(465,1085494519158907081),(466,1843368),(467,314474553264290111771061764137),(474,15436906723),(477,38388006967746293205286972),(478,1085495068914688169),(479,17114218662),(480,140203907317929),(481,1085493419445690537),(482,11275280437),(488,15369691289),(491,1153045214363574432),(492,8855513643798457016494),(493,125909182669001),(494,1035951624051941576),(495,1148550411634614491),(498,8892402627247341117606),(499,77077544414117043620905126),(502,140754602934422),(505,8855473066865884733464),(509,623994323909338243922367398084),(510,1148550408882847919),(514,1121489226148937752),(517,77380587633869978047480015),(518,1153061708313092311),(521,1085495618804056136),(524,1148535563328094260),(525,1004420375453565079),(527,13245334269153927553118),(531,106389641527148872808505361),(539,16912449588),(540,8855446083207178076304),(541,623991301299596260677185503388),(542,1761445),(543,76171182140357687318487176),(544,1802455),(545,16711950460),(546,14093884494344268242975),(551,14020088513050473570349),(554,1139543212245459092),(557,77077913376038260135559344),(560,140753662902324),(561,14093884498193632993367),(562,1135039063399366860),(563,1148548761762906278),(564,15503605935),(565,15369732311),(568,77380144830927622167199917),(574,109961364316247),(575,136352864329753),(578,1148541615004565708),(579,77078319289972425367978132),(581,631421964071223004235155488940),(582,12483698857),(583,1144045712428351662),(588,2292179711696774801765023678332960),(590,1135030266232430748),(591,140203907686577),(595,14430011529),(597,14093884498194169970750),(601,981902929958609095),(603,1139536614236209353),(604,10268778548),(605,123709890969806),(606,108207052178212438181470291),(607,1720444882952634419),(608,124826276857169123925016614),(610,14020097521898996146268),(613,126035018231867610875183154),(620,114362699792520),(629,103915191214105),(632,118208171548820),(634,32039854985043498058162242),(639,16980263118),(643,170159960956085300133604519592278347857964),(644,1144037465621373086),(645,9335137994714801275044),(647,14161526950),(648,1117024659184681001),(650,140204713058509),(651,108206203191132585085149222),(656,140203907596340),(657,140204713058493),(658,14094114953),(659,14765203593),(660,14429659273),(663,140203907088436),(664,86321931649160),(665,14093884491596093415511),(666,12617924660),(669,17114833118),(671,16845930644),(672,1117010915222290462),(673,76775054691292153923223700),(680,17114833145),(683,14020097521897922011165),(684,15369732253),(689,1286196),(690,136353804779545),(693,15369691284),(694,900803496478777416),(699,47522051017481406482645614444041912337),(700,14352044320389790793794),(701,1842030525603495980),(702,97868145918004),(703,3547445),(704,124826092412252981700476978),(705,1117016417478754424),(706,3547409),(707,126035018123768025208995866),(708,136349642825769),(709,3547421),(710,3383583),(711,118211594076231),(712,1148557009375322301),(714,16175079583),(715,118210252030105),(716,136354877857879),(717,1819512527466643500),(718,120960708714548),(719,12685000756),(720,17114833103),(721,1148557009375166637),(722,314474553079777631738687561757),(723,108202919607636519910301769),(724,140204713058535),(726,15503556758),(727,999851899606081560),(728,1117012568181407864),(729,14020088513050473963580),(730,1153061709319733421),(731,3481969),(732,13134545706772720951337),(733,77380587633869427754893516),(734,1044945625811288209),(735,136902686973977),(736,3383639),(737,86321931550772),(738,3449175),(739,103670075013913113367658534),(740,1008928926440464542),(741,14093884498192089202719),(742,140199679328406),(743,11007066164),(744,88517128732696),(745,126035128867289459990429732),(749,3514721),(750,15101141149),(751,8892362087702929637512),(753,3416421),(754,3449189),(755,3481957),(756,9408924972660920287408),(757,16711983305),(758,127556839325832),(759,3449191),(760,3481959),(762,623989487800159347741639778452),(765,13614134027244725207072),(766,17113989172),(767,118210654576692),(768,1153061709319626942),(769,1540148),(770,123158725075031),(771,97867273543732),(772,14429864095),(774,140204511600855),(775,1044961022799585417),(780,314473646385435442613838397520),(781,16980353230),(788,117661166936161),(789,97866468106292),(790,123705326993544),(791,12617678900),(793,14094508084),(795,108314513014836),(797,1044961021792952457),(800,1144031963700273247),(801,16979796020),(802,7748766872050815147554488925798470),(803,14430052404),(815,15101173908),(816,84122774085684),(817,122060220809369),(818,140752589668509),(824,15369183284),(825,107599010140683813456879657),(826,16107044936),(829,11007107124),(831,41875347376097628528194824467591168136),(832,13490135133),(838,1876020),(841,2576175539736601690325922993635408),(843,10671562888),(844,2150128559605231334346751075393563),(845,1384500),(846,314470321470415540720478142508),(847,8265145769249180598430),(848,9371954918371362455710),(849,9372026980363983503529),(850,38387564200851427920691238),(858,14765711556),(859,14765596829),(861,14093884498193834369118),(880,16712081637),(883,1148557009375502556),(902,76171182117838041390874820),(927,16980091054),(929,11274723353),(931,140203907596460),(933,14429708441),(941,14093884498194169839678),(942,2353039321721917269672125079879748),(945,3416445),(946,14056855885013754445856),(947,1071984270166614182),(948,14093884498193834369086),(950,1802450),(951,118211661512857),(953,127008962584740),(954,140202162249881),(955,3383679),(963,108203214782563847118823494),(964,140204712886460),(965,141295700902008),(966,88520954478620),(969,8596867351469420511256),(970,8707894651363880632489),(972,1040449725517078678),(973,139102650998985),(977,16175079581),(980,1085491219885859022),(982,12987512183940916576288),(983,16711753897),(984,1148555359906676908),(986,11946606655),(988,1153061704151851161),(989,17114218646),(992,139102315061396),(995,8855464059666629992472),(997,140204712902846),(999,3383655),(1000,14161330326),(1003,703187724824897537175839735820),(1007,14765596825),(1008,112713432014996),(1011,15369650324),(1012,14899929238),(1016,16174760113),(1017,13577871053491706593360),(1020,9335097462319832735945),(1022,137454121795771),(1023,118209446723737),(1024,140753662902429),(1025,140203907670193),(1026,9445818464106941382829),(1027,77380661380308926490812592),(1030,631425591254555267487008948396),(1036,900799097895395409),(1038,1035949974515990728),(1040,1153061709319880894),(1041,14093623317),(1042,127558718603428),(1047,1148555360645005502),(1049,14430011540),(1051,9445818464106941358256),(1052,113260906135695),(1053,981897982155882520),(1054,2040033),(1058,14093884496544566927454),(1059,16980517024),(1060,13208765042928458195045),(1061,2576175540341064627155384631164976),(1062,17114833056),(1065,13171538285660035973180),(1066,59155351767262780600931854200850915426),(1070,14430027926),(1073,127557309112456),(1079,1085493417432424617),(1080,1139547060065779832),(1086,703177750965524787600768081940),(1090,110511657296025),(1096,7727890247903576009709022910128169),(1097,1085493418036633764),(1102,107598678076772488547999780),(1103,127006345150639),(1105,125908846977172),(1112,108203214782563847118823462),(1118,8855337954475728314409),(1120,103370499912668569754288150),(1124,17114521759),(1125,108203546837467422882717769),(1126,9298167939327006572692),(1129,129757741654185),(1132,1139547059999326328),(1133,9150670547930928717944),(1136,881448370804924729788666912789),(1137,2040049),(1140,968389382498754719),(1143,14093884498194169970782),(1144,9445881521099398168751),(1147,136352864411673),(1151,125908175888532),(1152,16712081609),(1153,10738671752),(1155,2576175539736601708340871393149008),(1156,15101141145),(1159,9150666049822886010953),(1162,15100747912),(1163,16980336836),(1166,14765555865),(1167,14765596820),(1168,2089209),(1169,9445881521099398504670),(1172,2072825),(1173,14094508185),(1174,703177750449056501326776868884),(1175,93092785762510957579747364),(1177,11946786982),(1180,87971199090833),(1183,1035946125889699990),(1188,17114800360),(1192,118211594543254),(1193,14094540948),(1195,115759001155155279460712518),(1197,14899929286),(1201,1153061706366836926),(1203,125908511432852),(1208,14093884498194371297374),(1209,1085493418707771593),(1210,8560329696078257004680),(1211,8228180212511533465736),(1212,8486502191235264528584),(1213,125908847091913),(1215,10268885128),(1216,13490135190),(1217,14430052505),(1218,16711983273),(1219,8892375602350102446216),(1220,1008889887535661097),(1221,140204444623017),(1222,14094316844858177626215),(1224,8486529178192438960152),(1226,92919471218836),(1232,127558718603484),(1234,1117015860943970329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f432581b30d61 0x40c27583c08207 0x40e03e864b0e1e 0x192c24187430b3d) (w 0x2a43a1841882c7 0x20bc2a684d1034e 0x7b4107821302c6 0x192c4c584f9093e)) (q (w 0x1f408187110abe 0x4e4009407d8e1e 0xc12081c0ef078e 0x1d5434783730b8e) (w 0x3cc24e80870e72 0x6942cc80670182 0xacc4c0807f1212 0x1ec433a869702fa))) (q (q (w 0xb9c26b84cf04a2 0x108421283e905da 0xabc119826b081e 0x17408188a3055a) (w 0x8a4269802504ca 0x9ac132840f049e 0x4e601282ed0452 0x1f7c0b1c28f06b5)) (q (w 0x5b6177813904c2 0x5b40c0c0590a61 0xa9413d416d804a 0x1e5413382910373) (w 0xbbc26982290852 0x6e2104c139004a 0x6e626982670ff2 0x125a13bc61b1239)))) (q (q (q (w 0xa4623783610bf6 0x40c14887b10ea9 0x18e433b80b902ba 0x1afc390874d0e72) (w 0x134c17683c5008a 0x24741ac82f30672 0xaa416682a7099e 0x1094210840f04ee)) (q (w 0x8a40b681b907d2 0x4e413082b5004a 0x2e6338820905de 0x24aa081c42109f9) (w 0x1447f40b98172 0xb2c13d82ef0273 0x8a41338263051e 0x3447f416d8842))) (q (q (w 0xef419b41b985de 0x82627984210172 0x4e213bc973096d 0x82c21082918c76) (w 0xa241b485408417 0x1c8433b8755016e 0x13dc20686590ea6 0xad43f4849b094a)) (q (w 0x342ef826b0792 0x108405c8229000a 0xcaa002c19912ce 0x224c21085370256) (w 0x1d0c43785cc8257 0x89426a812b003a 0x9dc197835b1126 0x40c32c82290332))))) (q (q (q (q (w 0x91413b80050612 0x16104816d0172 0x40e13783a3049d 0x4ae127820b0939) (w 0x9ea104c00502da 0x40c10482430372 0x1152081c00502da 0x4aa081c103001a)) (q (w 0x8a408187730a16 0x2682002c00502da 0x8a400282f509a6 0x40e2ac80058842) (w 0x40c1a582910bbd 0x162108229000a 0x1407884d30c65 0xbbc13d40058842))) (q (q (w 0x40e26d851a81e3 0x1ada095c55f11e1 0x134c09c416d832a 0x10a419b868c8273) (w 0x4e609c860f0172 0x9ac0dcc429066d 0x8a439083db04c2 0x82634681390172)) (q (w 0xa3c17280e90b79 0x4e4002822904d6 0x10a4104839b093a 0x1a3405c808d066e) (w 0x10a421f88d2811b 0x4e405c8005066e 0x23433b83570d1a 0x1c4418c8658811b)))) (q (q (q (w 0x824046897b0417 0x6e4133408d8172 0x8a44bd88d90482 0x23434681390172) (w 0x1c4418c82088273 0x4e605c86590272 0x6e6286854503f1 0x11120fcc33d0659)) (q (w 0x5407a420986d2 0xdbc1ba826c802b 0x8960a0823481eb 0x11bc261898d0979) (w 0x90e20f8396846b 0x24c32683690d49 0x17c431087690cb6 0x99e23784ed1162))) (q (q (w 0x992136c3210c91 0xc2c153822b094e 0x186c19086490966 0x192c17683550692) (w 0x21c3258441010e 0x24a432c80930c9a 0x20ec1a6876c84ef 0x6ee17681bb12a2)) (q (w 0x18f401085770c4d 0x18940fe83670216 0x194c051875b074a 0x49c0f5863f03ba) (w 0x7b432e84e702fa 0x6da147c2770cb6 0x87c02b869902f6 0x194429e83b108f2)))))) (q (q (q (q (q (w 0x184415587770bca 0x147c41d86170c16 0x197c17e8339068e 0x1a6c00580090386) (w 0x194c051848d06ce 0x7ac31f81e303ba 0x1384281817d024e 0x196c0f6865d09ce)) (q (w 0x192420182ed04ee 0x18f41d2864f0332 0xd741ba836f0cca 0x6ec03381a3051e) (w 0x7b432e81eb0c7e 0x37e0bf80de82f7 0xe9406f81fd052d 0x1d8c18d80c90b66))) (q (q (w 0x5ec32585cb0c3a 0x7ac31f817d03ba 0x7b432e864f0a06 0x26420bdc2770cb6) (w 0xd9a0d4c3e90352 0x145c32841b7804e 0x3cc0d180fb061e 0x6a41908649036e)) (q (w 0x123418b864b05da 0x187c2f7864f03c6 0x5ec32683690eb6 0x196c0ee81eb0c7e) (w 0x7b432e84e704ee 0x1924323864a8353 0x6a41908317066e 0x13ec32c817b0c9a)))) (q (q (q (w 0x6a618b865882f7 0xee432883af0341 0xe9406f818f073e 0x3243e384490b66) (w 0x19240d4864d0ae6 0x138428186590636 0x37e32e865b0c9e 0xe9c465840503f5)) (q (w 0x7c2b786510cae 0x178c3b185ef01be 0xdcc2e5861d0c3e 0x193c32d865d09de) (w 0x7ec15f840481bf 0xda422483a70c32 0x193432b83e909da 0x15c42b784fd0ca2))) (q (q (w 0xf4a0c7c503003e 0x6dc07981a30b1e 0x16c30f83c50bde 0x15d41b484910eb6) (w 0xbb432481990c9a 0x19644c884e70c96 0x7a40be80df031e 0x9dc32d817b03ba)) (q (w 0x7b432e81eb0c7e 0x68632786510762 0x3cc2f188550749 0x1da422482670c3a) (w 0x19342b986570866 0xec40d082510642 0x196427086511322 0x5ec0ee8205031e))))) (q (q (q (q (w 0x18fc13b865b0c9e 0x6860f6865d03d6 0xc32f84650275 0xe9407d80e10016) (w 0xe190864d0ae6 0x10541f284a104c5 0x8ac12285750346 0xc32481990f32)) (q (w 0xbb40c786590342 0x80c10280df0c96 0x7a40ee864f02f6 0x18fc0f6865d02fa) (w 0xe13b865b03d6 0x37e32c800504d9 0x1a8c19b417b803e 0xe920bdc01f02f6))) (q (q (w 0xf0c1d2418f8d46 0xecc0bd864d031e 0xe94211835e82f7 0x63e2b987f108b2) (w 0x68c118800b1065 0x11f432582ed127e 0x111c19c81028017 0x38c005823d04d2)) (q (w 0x18743b183a5091a 0x19640c786570ed2 0x5ec3288503107a 0x9dc32d800301da) (w 0x7740f481e302fa 0x1fca005c1ed0cba 0x1924313823d058a 0xfcc2ba83210186)))) (q (q (q (w 0x1d6c31085b709e6 0x13b432d864d06d2 0x194432e865708de 0x30c4c286588187) (w 0xaf428340c381c6 0x186428d81bf02b6 0xfdc27684e30a06 0x111c077813a8207)) (q (w 0x189c0b580350206 0x195c06181fb0286 0x18f409386530146 0x1d6c30e876303b2) (w 0x13b432d864d06d2 0x37a01ac65d0ca2 0x18f405580350dc2 0x2c326836903b2))) (q (q (w 0x3b40bd865109da 0x78c0f481dd0006 0x18fc0f6865d02fa 0xe13b865b03d6) (w 0x5f4188889f0e11 0x15f438983390b3e 0x5fc321800f0c5e 0x114338870709ba)) (q (w 0x114190805b00be 0xcbc2d7400b82e6 0x18b42e181d106b6 0x17c03985250c6e) (w 0x16742ff829305da 0x1a6c0fd40358016 0x99201ac0350157 0x4640fd40c383a6))))))) (q (q (q (q (q (q (w 0xbb42e185f481bf 0x3b628c839b0b3a 0x3b2077c8190591 0xd400584b900be) (w 0x74402f8164806b 0x2e00580350712 0x1fa01ac98503f5 0x4e439740ed800e)) (q (w 0x46618b800a8207 0x247c38b83390621 0x1c6438f80890172 0x167c234800b0232) (w 0xe2426d84f302fe 0x16a08cc1c503a2 0x2c08c84910636 0x49e18a800a8233))) (q (q (w 0x19ec27d820d01d9 0x127416d40ed838a 0x247c11582e30c56 0x74400582ff0dfe) (w 0x7142cf8469039e 0x49c076811902fe 0x2e08c80ed0e42 0x1e400586610c59)) (q (w 0x2e02f800b0196 0x1c9203cc3690511 0x1a22076c5710ab6 0xe3208cc9850e96) (w 0x19fa093c983003e 0x1fc17780c102c6 0x1f7c495822b004a 0x7c18a870100ba)))) (q (q (q (w 0x13cc09380450886 0xa54296413b83fe 0x4ee494813a8287 0x1ebc18a89850de9) (w 0x1520adc13b0892 0x1d8c2ab866d0182 0x4641b486bb0c3a 0x2c0ad8045130a)) (q (w 0x15609d844909e6 0x4ec224883d0e2d 0x147c411819282b7 0x26140ad416589c6) (w 0xafc38b405580aa 0xfa42b886f50926 0xe7427e84fb130a 0x56e09d82fd043a))) (q (q (w 0x1e3433585710429 0x124c24a82bf02b2 0x56c02c866707ea 0x146c0de81c30672) (w 0x182c2f085f70a3a 0x566005813b09c6 0x56e03985d11329 0x46417688490615)) (q (w 0x1740ad8361008a 0x1aec1ae87cf09e6 0x1ebc02a81590eee 0x46609d850308de) (w 0xdcc0adc1db0089 0x1ddc35d835d0232 0x13cc3d7805502b2 0x156237813b0a06))))) (q (q (q (q (w 0x1a1a08cc01f060d 0xdcc2e8883d00d2 0xd7408c804500d3 0x4ec27980730d76) (w 0x1cc034411980aa 0x70c082816480d3 0x19c0a287d10cd6 0x132426380f3060a)) (q (w 0x1bcc11b85a707aa 0x2c09d87170172 0x11bc2768069074a 0x1714312857f07ee) (w 0x178c339861f0bde 0x18743b1805503f6 0x2c09d85030232 0x1144c1838c80d3))) (q (q (w 0x1a6279801f00d2 0x19b4082c0c11109 0x22f442541198172 0x46433380bf01de) (w 0x18741d387630aae 0x1142318361062a 0x7ec1fb8069024e 0x2c276846f00aa)) (q (w 0x156248813b09e6 0x13cc09383150089 0x1bdc41e871900d3 0x56a05fc055003e) (w 0x24e2077c35d06c2 0x18d426480c7125e 0x15fc2f284270772 0x3f430b86110bae)))) (q (q (q (w 0x19bc0e185570682 0x7ec22480db020a 0x2fc05c84310e4e 0x20f41f4871901de) (w 0x138c279801f09fa 0x15602a813b0016 0x1a602a806900ed 0x238c03bc83d0e3d)) (q (w 0x1d4202ac05500d2 0x1a6490805511c6 0x15427d831501d9 0x3f605c8703017f) (w 0x55a08cc92100aa 0x19e4093c1c30682 0x13ec38180ed020a 0x4643988449017e))) (q (q (w 0x248409d800b0c26 0x1cc205fc06900aa 0x2c09d867301fa 0x1cec03480bf0bce) (w 0x7ec490801f00aa 0x3b418a870280d3 0x248402a84fb0f5e 0x10ec1ad405580d2)) (q (w 0x1db403f89530182 0x4ec28c805d1256 0x11429482ed107a 0x15600f84f300aa) (w 0x167a034c11503f5 0x13441e2820f08d2 0x46a05fc8030a92 0x200c41b85e912c6)))))) (q (q (q (q (q (w 0x11ec0f685490a26 0x7b405f40ed8abe 0x7c390855f08f6 0x12ca05fc0ed082e) (w 0x3b6176879b047e 0x6fc22782250ed1 0x17dc3b187cf0eee 0x124c19f833b0bf2)) (q (w 0x138c22483b1120e 0x11bc27682bf0a06 0x7c38440fd87ea 0xfd42038738822b) (w 0x4ee3d781fa8233 0x97a0acc42f03f5 0x7c40e415b854e 0x5ae1f581d682cb))) (q (q (w 0xff2083c061020d 0x7c4095417b83e2 0x63e0cc83dc8257 0x24ca0d0c4ed074d) (w 0x85c27a41b782fe 0x6fe2b4840a8377 0x8b20e7c4ed0c89 0x138418841d789da)) (q (w 0x7a621681fa83c7 0x7ea0b3c16703f5 0x3840fd416982d2 0x57e0af81fa81c3) (w 0x7ea0b7c16f03f5 0x108c0fd417182e2 0x7f620881fa83e3 0x7ea101c42903f5)))) (q (q (q (w 0x10740fd4205882e 0x5860b081fa841b 0x7ea014c02903f5 0xb40fd402b8056) (w 0x8e01181fa805b 0x7ea010c02103f5 0x3dc0fd40e581ca 0x3ee07d81fa81ef)) (q (w 0x7ea071c0e303f5 0x9c0fd40e981d2 0x43e08781fa804f 0x7ea089c11303f5) (w 0x45c0fd41118222 0x3fe08080fe822f 0xf8a080c1010869 0x7a427e41fb81f6))) (q (q (w 0x26e0f6809a83d3 0x8560f580fb0355 0x664176837d0219 0x85e0b88212821b) (w 0x1a40d280e102f9 0x89623b878680d3 0x8b600f80550ca1 0x5860b481610249)) (q (w 0x5a631185f3039d 0x45a0a4c2b70291 0xe541f4873901f6 0x138c26481890772) (w 0x3ec1df42378892 0x8fe0118914847b 0x1db212fc0870cb5 0x3a408942638a1e))))) (q (q (q (q (w 0x9a607d826284cf 0x24fa0a2c06d0289 0x442136c06d0ede 0x8c4bf427781c2) (w 0xd3441d428f80da 0xbb413482ab068e 0x6bc14780030c9a 0x24fa134c321064e)) (q (w 0x8bc08d429185da 0x18e03187e10237 0x18a117c2cf02d9 0x1c1437982cf0362) (w 0x14c2031c31f064e 0xa4e0d78059005a 0x5fc0cb80970c0d 0x1934149867b038a))) (q (q (w 0x128c206409780c6 0xe2c33141978952 0x46c326870505da 0xbb44a9864d00b2) (w 0x1814326870500b2 0x1c8202cc063012e 0x16602c80639242 0x1eea04bc0550e41)) (q (w 0x133c268851300ea 0x25e0d7809680eb 0x2a08dc0ff0349 0x43c0844097812e) (w 0x24ac26b850f047a 0x153a087c1ed005a 0x474135826507b2 0xa6434f803705ca)))) (q (q (q (w 0x4c0638075093a 0x17403f87df0456 0xb408781ed0d2e 0x4e02a872104ba) (w 0x2fc01bc1590211 0x1c14044802d0026 0x4e02a809700b2 0x7f41d980e91049)) (q (w 0x25c147801280b3 0x83412285ec8027 0x24841c98720812f 0x7160b18264821f) (w 0xc9c379810f0c8d 0x4c32689210e42 0x1c1418f8062821f 0x4e009864d021e))) (q (q (w 0x18e0c481870729 0x135c12986330de5 0xce40f184c5120e 0x11bc2768065001e) (w 0xfac27080130e4a 0xc04265400f8892 0x13b435d82430c3a 0x43e1d884e10a06)) (q (w 0x3e346800f0e2d 0x3c0c4c9290e45 0x3c471871e801f 0x1c1432386f2801f) (w 0xa4e390831f064e 0x7c149400f801e 0x1c82007c00f0e32 0x3e00781b10b7e)))))))) (q (q (q (q (q (q (q (w 0x1f3c3bb82350b01 0x964249423589da 0xfbc2f085f7073a 0x8cc13c42598892) (w 0x1f3c3bb83970d76 0x15bc38f846f04b2 0x1c5c49484fb0e46 0xc7438280130e4a)) (q (w 0xc9c390801f0e32 0x1843f342798de6 0x1104137827506b6 0xc7438282ed02ca) (w 0x146437983270e42 0x142403781c68527 0xd6a0e3c2ed003e 0x20cc35a832f00c2))) (q (q (w 0x146414981c70462 0xc7438282790026 0x62437983270e42 0x3c37983270e42) (w 0x1742788542801f 0x1b417681db12a2 0x626007864d0026 0x181400581af0059)) (q (w 0x15439081890e0a 0x1a20e3c00f0c9a 0x59c0af81250306 0x1a610680fb022e) (w 0x43c1dd818d00c5 0x43c01b871e821f 0x1c8c00580690e32 0x1a1c1b9871704ba)))) (q (q (q (w 0x71c00987250d2e 0x62438286050172 0x3c32680550e42 0x2c02a8721035e) (w 0x582007c00f0c9a 0x43e3ff81170306 0x626032843d0b9d 0x129a0c6c9770615)) (q (w 0x81408b40098012 0x8c13b411781f6 0x135426b80d502ce 0x9220e3c23d01f6) (w 0x13541f383e1041a 0x474090848909a2 0x7b40e3823d01f6 0x23bc0a082a2823b))) (q (q (w 0xec434e853d0f0e 0xee2090c50309da 0x214c271845301ba 0x37627181c108a6) (w 0xc4a0a0c2a50395 0x7060a082d30562 0x8c06f81590719 0x1fc40928131035e)) (q (w 0x1eec26881830256 0x4c605f800b00da 0x6cc07b41c78726 0x71c0e6859f036e) (w 0x26a098c1310c9a 0x9aa05fc131017e 0x89c0ac8131804e 0x36606c8110836f))))) (q (q (q (q (w 0x3fa0e3c3851199 0x1344095854908f6 0x7b42cb806d0f76 0x4ae0c2817a81ff) (w 0x25e20a0c1410615 0x20140a3417b86fa 0x5ea0a3c47b08b6 0xbb44ad854d055e)) (q (w 0x117c258417b86fa 0x60c08d41cb85b2 0x46e10981710fe2 0xeac1d4834704c1) (w 0x7341c08484839b 0x4cc06f41cd8732 0xca4139412f825e 0x89e049865a8267))) (q (q (w 0x38c22c825b01bd 0x9ec1c282f10e8e 0x5640b888070576 0x11c413d42318abe) (w 0x201c0f981f702ee 0xa6c25a41778abe 0x33c16f802b008e 0x201c0bb8231007e)) (q (w 0xfe2af815902e2 0x7d40118161022d 0x81407d8767034a 0xa843d4404788f6) (w 0xdf449184cd028e 0x18320a3c3df0aba 0x19220b0c23d09a2 0x4720bbc657080e)))) (q (q (q (w 0x4760f680fb0b2e 0x193a05fc55f017d 0x3b418541f58016 0x3b6176879b0706) (w 0x122a099c1790265 0x7de0b3815f03da 0xc94190838d0c91 0x8c408680128463)) (q (w 0x80c07480de8027 0x3cc2334231804e 0x1f3c3c3821908da 0x193c22481270c16) (w 0x13a431e81f70462 0x196c328816d0006 0x8cc0ed83f30cae 0x3b416782ed0616))) (q (q (w 0x4c0cc800f064a 0x15b2009c0130c8e 0x2408840ed8642 0x122406a816701c2) (w 0x7b411e846709aa 0x4e00980fb05da 0x2fc06ac1db01d9 0x33c16e40bf8026)) (q (w 0xb7c0e9819701c3 0x8bc115802704d6 0x4c05f81591192 0x8140a340bf83b6) (w 0x5ee0f6817a828f 0x51e0cc81470aba 0x6bc009c013017e 0x2fc32380d4817f)))))) (q (q (q (q (q (w 0x4c0ed8988817f 0x6400940bf817e 0x3440a14013817e 0x143428a83550aaa) (w 0x47413640bf85da 0xa448140d183da 0x1932014c0ad016a 0x4c1be832101a2)) (q (w 0x18417d40b584a2 0x6c405a40d5832a 0x11e023838c816b 0x17e176805f12a5) (w 0x2d60d780b50155 0x9ec176806512a5 0x4c05a838b070a 0x196c3cd8648816b))) (q (q (w 0x1f1c12283fa823b 0xb416b414387e6 0xc240e2419582b2 0x1c020cbc9810fbe) (w 0x9ec08e80bf1306 0x2d4009838b070a 0x88c0168196817f 0x9ec1be810701a2)) (q (w 0x1464009838b070a 0x80c0b1826a81a3 0x21f40dd416392f6 0xe741dc81490322) (w 0x18542c585e50bb6 0xec409386170c22 0x19440b1864f0892 0x9c0e18341012e)))) (q (q (q (w 0x9f41be80d50c7a 0x194c33a851909be 0x1924111838f0c7e 0x9ec05a80bf01a2) (w 0x356009838b070a 0x88c06a83e90285 0xe1413d80d10c92 0x146405a80130716)) (q (w 0x65402340bf817e 0x4c1c5838504f6 0xac11780e0808f 0x11c324815905ae) (w 0xe3c1be80bf02e2 0x4c1c5838504f6 0xa2015c1af016a 0x8bc31e4047820e))) (q (q (w 0x11c31f86490166 0xe141c7802b035e 0xae05a80130716 0xac02f86470c91) (w 0x4c1c5838504f6 0x2ac0d8802b816a 0x1bca015c02b0366 0x4c1be80b51306)) (q (w 0xdf401583930056 0xac37986470026 0x4e009837d016a 0x81407d8023021d) (w 0x11e07180de8057 0x5202fc0f70e7d 0x40c37f40ab827a 0x2d639c811907d6))))) (q (q (q (q (w 0x7940928183034d 0x34608084fc817f 0x152206ac0fd0c9d 0x69c0d584d102a2) (w 0x3ec260873881c3 0x4a405540e381e6 0xec426081690412 0x1ddc1b484ed08de)) (q (w 0x9c03440ab87d6 0x45c003811281fb 0x52c133400781f6 0x3ec0fd83e1048e) (w 0xdda081c1fd0766 0x15cc1bb40c5818a 0x56c01384d8820f 0xd5447b84b30616))) (q (q (w 0x1c8432c82ed0692 0x3f447b410f8882 0x52404285788227 0x88446485ab0d1e) (w 0x1f5c048839d050e 0x18542c585e50bb6 0x1d5409386170c22 0x4e439780510892)) (q (w 0xbfc39c88f704a2 0x2dc3758741066a 0x1d4c08981c300a6 0x1c8432c8677021e) (w 0x1843e0410f8e9a 0x1d5208cc10f05da 0x4e43978051045e 0xcd417f88f70646)))) (q (q (q (w 0x1ce43a686eb0e82 0x43c08c87530226 0x83a087c7210cb2 0x7ac02fc1ab00be) (w 0x70446c411380de 0x17c0be81d508ba 0x17e176856902e2 0xbec46c852b0519)) (q (w 0x3dc088800d0022 0x3601081710e7e 0x83c0be81a304ed 0x5c402f8021001a) (w 0x15a408980cf0ad2 0x6da006c84702e2 0x23a41c385b111b6 0xb1a02fc2ed00de))) (q (q (w 0xd9404282830162 0x1ddc0f08091012a 0x182c14481d90b16 0x140c27683690c2e) (w 0xfa067c1c30aae 0x33c3aa82dd0256 0x23dc191805f0d1e 0xcd439c800d0ea6)) (q (w 0x5c424886eb0e82 0x14c39080b7021e 0x1a006c6590cee 0x34003c20502e2) (w 0x904061400d821e 0x5b4013822b04ea 0x43c00688f7007f 0x362c487210cb2))))))) (q (q (q (q (q (q (w 0x2bc3b4809f1089 0xdfc081868f0e72 0x185c305858b0eee 0xcd43aa85030a3e) (w 0x1964029874d09c6 0x3404987530386 0x160c126810c80bf 0x19dc02f85610eda)) (q (w 0xeb202fc00d05da 0x35c1eb858305a2 0x11cc058409f819a 0x2de161849308ea) (w 0x12c0c9883901b1 0x5bc01082370086 0x1d0405b8639019a 0x179437f84e30dd6))) (q (q (w 0xbc30985b70c22 0xdfc34780af012a 0x162c32c80530afe 0x1d3422481570c2e) (w 0x3404987530386 0x5840bd4021866a 0x243c01087550ac2 0x19dc37f805f0e5e)) (q (w 0xd442204021801a 0x862c48021001a 0x82017c0630469 0x1d52010c00d0332) (w 0x2406f4043828e 0x722004c1f101d2 0x482025c20501f6 0x1cbc025873907de)))) (q (q (q (w 0xcc37587410012 0x15cc04f86390062 0x1ddc3e786ff02e2 0x21404180950c16) (w 0x185c2c580af0122 0x138c0e185030a3e 0x196402980930ea6 0x19dc2ca868f066a)) (q (w 0xc600680210f46 0x4dc024815502e9 0x84c0f5817d026a 0x15cc17080cd014a) (w 0x3401880428067 0x3600681990042 0x9c06f8011130d 0x1624006401182b2))) (q (q (w 0x1b44a884fe801b 0x7ba010c00d05da 0xd4a018c06b0046 0x10e02c82ed0496) (w 0x17403f8487040d 0xe84236835d0046 0x18542db85db0926 0x243c22481270c26)) (q (w 0x1e43aa80430e5e 0xbb4018868f0052 0xafc33b800d066a 0x1d3439087530dfe) (w 0x1d2c00640298042 0x10e05980788063 0x1d4c02180310d1d 0x19dc39086ff057e))))) (q (q (q (q (w 0x1261e8800c8063 0x174c2eb87ad03b5 0x12439780db0892 0xcd43ba868f0166) (w 0x1d4c15f8677001a 0x1d5437f84090e42 0x1d3401080290062 0x11a010c00d1306)) (q (w 0x8fc00640298406 0x32010c0210032 0x23640ea4031871a 0x5e43da84be808f) (w 0x1ec35085268093 0x1240c9804f09e2 0x185c305857f0eee 0x254439087550aae))) (q (q (w 0x76c1ae806d05da 0x3fa024c1c3001a 0x11c3a980490abe 0x254439784e501b6) (w 0xac33b82ed07a2 0x1b401885ad0042 0x32c083402b801a 0x260c010800d0056)) (q (w 0x360068145001a 0x592010c06f0521 0xae220849d0d42 0x195c32e80d50cb5) (w 0xc8c05186530ca2 0x3400f8929006a 0xc4490800c8063 0xfd41ff87268063)))) (q (q (q (w 0x15ac030802a808f 0xe6c00f829100de 0x7c06889211252 0x32015c00d0062) (w 0xd437a40319252 0x1c0c018870100a2 0x1be436e833505fe 0x1bf4006801f0dee)) (q (w 0x6b400689210056 0x241a015c02b0c92 0x131423784ed04a6 0x1c6439287170892) (w 0xd400f8047107a 0x248403b81ff09c6 0x3419a802b0062 0xc441e86f28063))) (q (q (w 0x11aa018c02b001a 0xc201ac37b0976 0x643264047835a 0x154018802b008e) (w 0xfac349402b801a 0x11e028864e8063 0x126006813b0055 0x11a025c1ad0459)) (q (w 0x1974494865b0bd6 0xbfc08f82510146 0x94433a804b035a 0xd744ab86ba808f) (w 0x13b4187830d0466 0x4b4339404b88de 0x19342f582270c9e 0x11c0d686510cba)))))) (q (q (q (q (q (w 0x3400f83350cea 0x2484024802b04a2 0x7e0068055001a 0x3600f88e30019) (w 0x269200fc6590aca 0x3438887530126 0x1464046402b8cb2 0xa14140875c808f)) (q (w 0x8ec1b882428093 0x77413140518a06 0x70c0a782f901e6 0xce43a086eb068a) (w 0x124006871100a2 0x11bc22483eb0762 0x1c4432c831909c6 0x132a024c755001a))) (q (q (w 0x14cc1dd861d030e 0xec4024836b0652 0x1c4404580470e5e 0x1d5428184e3001a) (w 0x11c07e8738808f 0x16243a6801f0056 0x1ce42c480fc808f 0x9fc0dd4049803e)) (q (w 0x1cbc1d88031073a 0x14643a0808d016a 0xdc412883cb0a06 0x18443bb85e50d76) (w 0x138c00687110c16 0x1314046872e8063 0x7c28c803100a3 0x1d54023802b0092)))) (q (q (q (w 0x1d8c02840318e9a 0x7c01885330c3a 0x11c00687110092 0x1d343aa802b0a32) (w 0xc61c080e08057 0xfb2023c00d0415 0x2f403880310ac2 0x11c3908561039a)) (q (w 0x1241e5801f001a 0x4200fc02b03da 0x7c023872102e2 0x1964006871108fe) (w 0x1cfc10840118b12 0x1ee405d81f302be 0x3bc438401f8aaa 0x224388402b86ba))) (q (q (w 0x1a3a018c39b001a 0xd841b18755003e 0x8042e487ca803f 0x11e28687890b76) (w 0x38c0ee850f1255 0x12609c872f0132 0x19dc31c8681084d 0x1242ea80c1018e)) (q (w 0x7e0168903003e 0x14ec2d0869f008d 0x240c00f87550f16 0x1a5c0348739016a) (w 0x1d34388839b005a 0x1d4c01881390022 0xba42c3401f801a 0x78429c80570d32))))) (q (q (q (q (w 0x16343bb8445007a 0x16dc24b85d509de 0x175c2ec844d0896 0x23641d08499053a) (w 0xb140ae87df0672 0x30406386770c72 0x1a5c481868f015a 0x1cbc20087410dd6)) (q (w 0x1c44012802b0272 0x4400687530e9a 0x9c405d83908057 0x1e2c426853b0b42) (w 0x4e400f802b0eaa 0x1d4c1cd80110062 0xe6c044401f801a 0x56408b81088057))) (q (q (w 0x5c4388802b005a 0x30a015c00d0022 0x8ac17382ef1182 0xf627785c11256) (w 0x174127853f037d 0x111c48b88db04ca 0x17842dc889d043a 0x36c2728711007a)) (q (w 0x4400680050e5e 0xf600880250e72 0x1f7c46c82cb12e9 0xf401282510826) (w 0x4438883610062 0x148c04d403d801a 0xac01e87550b52 0x7e3a9801f0ad2)))) (q (q (q (w 0xd0409382c50ec9 0x30406386770c72 0xd8c4818011015a 0x1a5c397868f0892) (w 0x3438880110272 0x1d34018802d0057 0x218a01ec011003e 0xb433b8043056a)) (q (w 0x6043aa81590022 0xc401686970d1e 0x4bc25640478022 0x157c0b8847b101a) (w 0xb400681390212 0xc4023801102b2 0xf600f8519007a 0x1d3401880250055))) (q (q (w 0x19da015c01f0022 0x3044004047820a 0x152c240819a8093 0x3408d80750a92) (w 0x146095801103da 0xcb2012c0250d2d 0xa7c090869905d2 0x7840ef87cf0eee)) (q (w 0x76413f860b0c2a 0xd8c1a080430aae 0x11c28183b101ba 0x1cbc3a086eb07e2) (w 0x44012868f0272 0x3438887550116 0x10c15a825480a7 0x11c00880250d1e))))))))) (q (q (q (q (q (q (q (w 0x1d5402987390826 0x11e008803104a2 0x44012804900a1 0x104c07340258abe) (w 0xc41288047004a 0x7c28c803d0056 0x19c4c0401f8736 0x7e00f80310022)) (q (w 0x54c2a3848111b1 0x492012c5530a1a 0x1b9c2da83b50ffa 0x208446c80f10906) (w 0x154c28680d30c02 0x164446c402b8a2a 0xac0f381b90b46 0x15840e64025804a))) (q (q (w 0x7c11f87208057 0x7c39080190022 0x1bc4191864a8023 0x3c006801f81f2) (w 0xc402a80108063 0xf602a865c8063 0x42023c0550cb5 0x24a402340498b7e)) (q (w 0x11e01880110092 0x192a024c4430021 0x15432b4051808a 0x11e024804680a7) (w 0x4ec0068073003d 0x7e008800d0e0a 0x7c024c319001d 0x154324401f835a)))) (q (q (q (w 0x4409d803080b3 0xd84490803c80bb 0x13f40d0879280bf 0x8b41288921007a) (w 0x144008805f00aa 0x3400f800f008e 0x7c029803100ba 0x7e008883d0022)) (q (w 0x6b4018c01103d2 0x1924002864e807b 0x14e4808058808f 0x14a02ac019001d) (w 0x14400f8011062a 0xc402a800d007a 0x46190800e801b 0x3200fc06f0429))) (q (q (w 0x4400640318362 0xf3400a83ce807b 0x1460498712802b 0xc6c32582690ca1) (w 0x1da2029c031001a 0x1f3c3bb81cf013a 0x147c30b860b0b16 0xce4119863d0386)) (q (w 0x15ac3b6895b00c2 0x140c17684df006a 0xd600680130cba 0x193c1d8802f04b1) (w 0x140c23784df006a 0x18fc009865d044e 0x5dc32b818f06fe 0xf402983cb04a2))))) (q (q (q (q (w 0xc4006831b0c96 0xec411a8258805f 0x13c0c5856b0c9e 0x11bc1138503005e) (w 0x192c009865d00a6 0x5dc01e84df0636 0xc432b800d04a2 0xd603e8714805f)) (q (w 0xba01ec5730189 0x14e0188651000e 0xc400682270021 0x3d434e897080ab) (w 0xbdc28f8451067a 0x70c281800d09be 0xbac10f812080b3 0x184402687cf0bca))) (q (q (w 0xfe402c86170c16 0x5202ec3b1001a 0xa2c2f782eb0d3a 0x189430e861f009a) (w 0x3427483f900ba 0x2c2026c57b0762 0x87c0d2869d0266 0x17940798015044a)) (q (w 0x18442c580170f9e 0x8e41d886170c16 0x89200ac01b0072 0xcf430f80570bde) (w 0xbdc28f805908a2 0x1340008239002a 0xfe426f859b0af6 0x70c281800d09d2)))) (q (q (q (w 0x23c12b80408003 0x28428f8787027e 0x42c2c287630bde 0x12ac312861d0c3e) (w 0x137c23c81e10076 0x140c00684e907f2 0xdec0a040158386 0x49200bc27b014e)) (q (w 0x13c0e58001036a 0x5c137865f091e 0x614004864f002a 0x85c1078627015a) (w 0xcc31f80670c7a 0xbb401e818f0ae6 0xc00880210522 0x9440b880550a32))) (q (q (w 0xf2c32980a3005e 0x192c009865d00a6 0x372000c031001a 0x2432740158762) (w 0x5c402a8503002a 0x197402983f9005e 0xc4006864b0026 0x6bc006831b0002)) (q (w 0x1443824001801a 0x1bc400987028013 0x5e192800e802b 0xc400dc1990c91) (w 0xb5c25940218002 0x1bc42e8387004e 0x4018864902b2 0x2382017c0310cae)))))) (q (q (q (q (q (w 0x12bc1d880cf088e 0x1c23686511322 0xad43bb85e511de 0x10c059860b0c22) (w 0x28c26f85570682 0x5c40ac84e70ca6 0x1934017863f06d2 0x34009865d0042)) (q (w 0x43248005008e 0x18f2002c0310cae 0x43248005007e 0xc432580310cae) (w 0x1e000801a800b 0x400680130299 0xc432580050cb6 0x12c08e827a800b))) (q (q (w 0x193c1d8838711d2 0x3dc05f81670052 0x6ac32883f3004e 0x1bc001801f09ae) (w 0x197400086490c12 0x34018864b0026 0x192a00dc0050922 0x632003c031000e)) (q (w 0x110448b861b0966 0x19442d2865b023a 0xda4176822b012e 0x1c3268005004e) (w 0x197400d863f0c7a 0x1924006864b0026 0x1922002c0010062 0xc4002864b0572)))) (q (q (q (w 0xd341bc40058002 0x21c1d982290e1a 0x1924106800d000a 0xfcc3e380010062) (w 0xc400080c90922 0x3f43244007801a 0x75a00dc0310002 0x7e22482f701d6)) (q (w 0x152c1c0807101c1 0x124400185b30a02 0x3242b0802b017a 0x1412f82ff0036) (w 0x40188649001a 0x861a1892c8007 0xdb4282808503f1 0x64401081bb05d2))) (q (q (w 0x17940b5839d0772 0x184430a858b0f9e 0x174400186170c16 0x204015863d015a) (w 0x194c26f801f0cba 0xec400384910c92 0x324224801b0ca2 0x1412f80010c9a)) (q (w 0x18f2001c00d0062 0x432481c30bba 0x34018800504be 0xe018864d0006) (w 0x8a41ed82610261 0x1934001864f0406 0xc5c01880010c92 0x340d78005001a))))) (q (q (q (q (w 0x411f800e8003 0x1600683170007 0xa003c02d00d1 0xa3c001c00d0c52) (w 0x1e00080070002 0x6e00080231205 0x5200fc317001d 0x40b9800d0642)) (q (w 0x10e41324015800a 0x168424e4021849e 0x1f7c00d80c70042 0x124400a81810456) (w 0x1c5411f80350046 0x560038001000a 0x19042d280370e1d 0xb40c086970cd2))) (q (q (w 0x14dc00081730006 0x1c0028709002a 0x178c2db80aa8043 0x175c2ea85d90bb6) (w 0xb143ef83390742 0x31c34286410c62 0x2b4004814d0d2e 0x2e4016801b0e0e)) (q (w 0x84389800304a2 0x14dc002870b0e12 0x3426f8001002a 0x260c0004003800e) (w 0x1c000838d0006 0x600681af0006 0x434640038016 0x4005864a800b)))) (q (q (q (w 0x26000819c800f 0x192005c001033d 0x40bf400d8002 0x6e00081d0802b) (w 0x17f2010c0010b3d 0x423040238002 0xa60008602804f 0x14ba015c0010a41)) (q (w 0x429a402d8002 0xc60008646805f 0x19ea019c00103c5 0x421b40358002) (w 0xe6000805a806f 0x39201dc0010ac5 0x40c4403d8002 0x600081f4807f))) (q (q (w 0x22020c1150e21 0x2a021c00d007a 0x54021400b807a 0x2e006800a807b) (w 0x2624001803101d9 0x1a021c003007a 0x23da00bc043002e 0x196438887210062)) (q (w 0x48a00bc003002e 0x13cc022864b0646 0x10e01f8705002e 0x224401d82d50989) (w 0x13b4021844908de 0x104383870509c2 0x13cc01e803f0662 0x6a200bc005002e))))))) (q (q (q (q (w 0x6cc01e403f8006 0x5c024803e8083 0xfc18a8122807f 0x6c0174043802e) (w 0x2a00dc015006e 0x8b40d083bb037a 0x12400283610002 0x10c00b801b007e)) (q (w 0x6401e4001801e 0xc32c40018002 0x197400e80348017 0x86c37e400f8002) (w 0xc01c8658802f 0xe0018656806b 0xd427e80170856 0x24043aa4017801e))) (q (q (w 0x1d4438180170082 0xc403840358002 0x8c015802d0152 0xd400b80730cea) (w 0xe409186fe802f 0x340044017802e 0x26000801d002a 0x5a00ec5510049)) (q (w 0x86c00540118022 0x71a008c0090022 0xbb401d802b001a 0x106c013401d803a) (w 0x74011802b0abe 0x2400880730082 0x4044a485108023 0x1cc017802108d2)))) (q (q (w 0x443a880150006 0xf4000801704a2 0x601e8019000a 0x3c009801f000d) (w 0x6cc01e80190016 0x11a439c4003807a 0x341a080210066 0x1cbc01d86770052)) (q (w 0x6c00a80030e42 0xf400c80050002 0x91242 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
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
  intro h28 h44 h64 h66 h91 h96 h106 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u96 Z1635 96),Z2660,Z3835⟩,⟨Z619,(R u37 Z1907 37),Z2840,Z3967⟩,⟨Z989,(R u44 Z2172 44),Z3105,Z4112⟩,⟨(R u121 Z1268 121),Z2416,Z3341,(R u121 Z1268 121)⟩⟩,⟨⟨(R u66 Z179 66),(R (R Z1734 u2 2) u42 42),Z2685,Z3884⟩,⟨Z745,(R u37 Z1961 37),Z2893,Z4006⟩,⟨(R u85 Z1066 85),(R u44 Z2240 44),(R Z3182 u64 64),Z4138⟩,⟨(R u91 Z1378 91),(R Z2459 u64 64),Z3564,(R u91 Z1378 91)⟩⟩,⟨⟨Z374,Z1796,(R u101 (R u85 Z2742 85) 101),Z3920⟩,⟨(R u96 Z815 96),Z2029,(R u57 Z2923 57),Z4032⟩,⟨(R u21 Z1140 21),Z2345,(R Z3235 u64 64),Z4156⟩,⟨Z1518,(R Z2588 u122 122),Z3716,Z1518⟩⟩,⟨⟨(R u106 (R u66 Z503 66) 106),Z1860,Z2796,Z3941⟩,⟨(R u66 Z921 66),Z2057,(R u57 Z2951 57),Z4085⟩,⟨Z1215,Z2388,(R u96 Z3300 96),Z1215⟩,⟨Z1573,(R Z2642 u123 123),Z3775,Z1573⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u96 Z1646 96),Z2666,Z3868⟩,⟨(R (R Z666 u69 69) u73 73),(R u37 Z1913 37),Z2850,Z3973⟩,⟨(R u28 Z1000 28),Z2214,(R u57 Z3117 57),Z4126⟩,⟨(R u28 Z1290 28),Z2424,Z3454,(R u28 Z1290 28)⟩⟩,⟨⟨Z184,(R u106 Z1752 106),Z2689,Z3896⟩,⟨Z757,(R u101 Z1987 101),Z2905,Z4015⟩,⟨(R u21 Z1077 21),(R u37 Z2281 37),Z3200,Z4142⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z2484 u108 108),Z3620,(R (R (R u91 Z1391 91) u92 92) u123 123)⟩⟩,⟨⟨Z403,(R (R Z1813 u67 67) u97 97),Z2764,Z3928⟩,⟨Z821,Z2042,(R u57 Z2927 57),Z4040⟩,⟨(R u85 Z1157 85),(R u106 Z2361 106),(R Z3259 u123 123),Z4160⟩,⟨(R u96 Z1530 96),(R Z2593 u122 122),Z3722,(R u96 Z1530 96)⟩⟩,⟨⟨(R u91 Z544 91),(R Z1869 u108 108),Z2803,Z3951⟩,⟨(R u66 Z925 66),(R u57 Z2076 57),(R u57 Z3001 57),Z4095⟩,⟨Z1221,Z2392,(R u96 Z3305 96),Z1221⟩,⟨(R u96 (R u91 Z1584 91) 96),Z2647,Z3783,(R u96 (R u91 Z1584 91) 96)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u96 (R Z1655 u92 92) 96),Z2677,Z3876⟩,⟨Z694,(R u101 Z1934 101),Z2859,Z3980⟩,⟨(R Z1036 u92 92),(R (R Z2221 u108 108) u123 123),(R u121 Z3138 121),Z4130⟩,⟨(R u28 Z1302 28),Z2430,Z3501,(R u28 Z1302 28)⟩⟩,⟨⟨Z261,(R u106 (R u66 Z1758 66) 106),Z2693,Z3908⟩,⟨Z779,(R u101 Z1998 101),Z2909,Z4024⟩,⟨(R u85 Z1107 85),(R u101 Z2307 101),(R Z3207 u122 122),Z4147⟩,⟨(R u28 Z1410 28),(R u57 Z2490 57),Z3645,(R u28 Z1410 28)⟩⟩,⟨⟨Z465,Z1818,Z2770,Z3933⟩,⟨(R u21 (R u1 Z836 1) 21),Z2046,(R u121 Z2941 121),Z4044⟩,⟨(R u85 Z1168 85),(R u106 Z2368 106),Z3291,Z4164⟩,⟨(R u96 Z1539 96),Z2617,Z3742,(R u96 Z1539 96)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u101 Z1891 101),Z2812,Z3955⟩,⟨(R u66 Z929 66),(R u121 Z2102 121),(R u57 Z3013 57),Z4104⟩,⟨(R u96 Z1226 96),Z2399,(R u96 Z3309 96),(R u96 Z1226 96)⟩,⟨(R u96 Z1588 96),Z2651,Z3789,(R u96 Z1588 96)⟩⟩⟩,⟨⟨⟨Z141,(R u37 (R u1 Z1672 1) 37),Z2681,Z3880⟩,⟨Z723,(R u101 Z1940 101),(R Z2885 u64 64),Z3997⟩,⟨(R Z1041 u92 92),(R u44 Z2230 44),Z3158,Z4134⟩,⟨(R (R Z1336 u92 92) u122 122),Z2434,Z3521,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z305,Z1775,(R u37 (R u21 Z2716 21) 37),Z3915⟩,⟨Z792,Z2020,(R u57 Z2915 57),Z4028⟩,⟨(R u85 Z1112 85),Z2329,Z3226,Z4151⟩,⟨(R u85 Z1482 85),Z2563,Z3668,(R u85 Z1482 85)⟩⟩,⟨⟨(R u106 Z498 106),(R u44 Z1829 44),Z2792,Z3937⟩,⟨Z883,Z2051,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4048⟩,⟨Z1182,(R u106 Z2374 106),Z3296,Z1182⟩,⟨Z1544,Z2626,Z3761,Z1544⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R u101 Z1901 101),Z2824,Z3960⟩,⟨Z969,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4108⟩,⟨Z1235,Z2411,Z3325,Z1235⟩,⟨(R u91 Z1597 91),Z2655,Z3827,(R u91 Z1597 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R u96 Z1636 96),Z2661,Z3854⟩,⟨Z621,(R u37 Z1909 37),Z2841,Z3969⟩,⟨Z990,(R u44 Z2175 44),(R u57 Z3106 57),Z4113⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2418,Z3349,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u66 Z181 66),(R u106 Z1749 106),Z2686,Z3885⟩,⟨Z747,(R u37 Z1969 37),Z2895,Z4009⟩,⟨(R u85 Z1068 85),(R u44 Z2241 44),Z3183,Z4139⟩,⟨(R u91 Z1384 91),Z2464,Z3568,(R u91 Z1384 91)⟩⟩,⟨⟨Z400,Z1797,(R u101 (R u85 Z2745 85) 101),Z3922⟩,⟨(R u96 Z817 96),Z2030,(R u57 Z2924 57),Z4033⟩,⟨(R u21 Z1142 21),Z2349,(R Z3236 u64 64),Z4157⟩,⟨Z1519,(R Z2589 u122 122),Z3718,Z1519⟩⟩,⟨⟨(R u106 Z504 106),(R Z1865 u108 108),Z2797,Z3943⟩,⟨Z922,Z2060,(R u57 Z2953 57),Z4087⟩,⟨(R u96 Z1216 96),Z2389,Z3302,(R u96 Z1216 96)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z2644 u123 123),Z3776,(R u96 (R u91 Z1580 91) 96)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u96 Z1647 96),Z2674,Z3873⟩,⟨(R (R Z669 u69 69) u73 73),Z1931,Z2855,Z3975⟩,⟨Z1012,(R (R Z2217 u108 108) u123 123),(R u57 Z3118 57),Z4127⟩,⟨(R u28 Z1291 28),Z2425,Z3458,(R u28 Z1291 28)⟩⟩,⟨⟨Z186,(R u106 (R u66 Z1753 66) 106),Z2690,Z3897⟩,⟨Z774,(R u101 Z1988 101),Z2906,Z4017⟩,⟨(R u85 Z1103 85),(R u37 Z2284 37),Z3204,Z4143⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z2486 u108 108),Z3632,(R (R (R u91 Z1392 91) u92 92) u123 123)⟩⟩,⟨⟨Z405,(R (R Z1814 u67 67) u97 97),Z2765,Z3930⟩,⟨(R u96 Z822 96),Z2043,(R u57 Z2929 57),Z4041⟩,⟨(R u85 Z1159 85),(R u106 Z2362 106),(R Z3260 u123 123),Z4161⟩,⟨Z1533,Z2594,Z3733,Z1533⟩⟩,⟨⟨Z545,(R Z1870 u108 108),Z2804,Z3952⟩,⟨(R u66 Z926 66),(R u57 Z2083 57),(R u57 Z3002 57),Z4097⟩,⟨(R u96 Z1222 96),Z2394,(R u96 Z3306 96),(R u96 Z1222 96)⟩,⟨(R u96 (R u91 Z1585 91) 96),Z2648,Z3784,(R u96 (R u91 Z1585 91) 96)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R u96 (R Z1657 u92 92) 96),Z2678,Z3877⟩,⟨Z695,(R u101 Z1936 101),(R Z2880 u64 64),Z3981⟩,⟨(R Z1037 u92 92),(R Z2222 u123 123),(R u121 Z3143 121),Z4131⟩,⟨Z1313,Z2431,Z3508,Z1313⟩⟩,⟨⟨Z262,Z1765,Z2694,Z3909⟩,⟨Z781,(R u101 Z2000 101),Z2910,Z4025⟩,⟨(R u85 Z1109 85),(R u101 Z2311 101),(R Z3209 u122 122),Z4148⟩,⟨(R u28 Z1414 28),(R u121 Z2516 121),Z3661,(R u28 Z1414 28)⟩⟩,⟨⟨Z471,Z1819,Z2771,Z3934⟩,⟨(R u21 (R u1 Z842 1) 21),Z2047,(R u121 Z2942 121),Z4045⟩,⟨(R u85 Z1170 85),Z2369,Z3292,Z4165⟩,⟨(R u96 Z1540 96),Z2618,Z3756,(R u96 Z1540 96)⟩⟩,⟨⟨Z565,(R u101 Z1892 101),Z2814,Z3956⟩,⟨Z936,(R u106 Z2150 106),Z3052,Z4105⟩,⟨Z1227,Z2401,(R u96 Z3310 96),Z1227⟩,⟨(R u96 Z1589 96),Z2652,Z3791,(R u96 Z1589 96)⟩⟩⟩,⟨⟨⟨Z148,(R u37 (R u1 Z1678 1) 37),Z2682,Z3881⟩,⟨Z724,(R u101 Z1941 101),Z2888,Z3999⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 Z2231 44),(R Z3179 u64 64),Z4135⟩,⟨(R (R Z1337 u92 92) u122 122),Z2435,Z3524,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z308,Z1782,(R u37 (R u21 Z2719 21) 37),Z3917⟩,⟨(R u96 Z809 96),Z2024,(R u57 Z2919 57),Z4029⟩,⟨Z1128,Z2332,(R Z3232 u64 64),Z4153⟩,⟨Z1496,Z2565,Z3670,Z1496⟩⟩,⟨⟨(R u66 Z499 66),Z1848,Z2793,Z3938⟩,⟨Z898,Z2052,(R u57 Z2947 57),Z4049⟩,⟨Z1189,Z2379,(R u96 Z3297 96),Z1189⟩,⟨Z1551,Z2627,Z3762,Z1551⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2837,Z3961⟩,⟨(R u91 Z971 91),(R (R u106 Z2168 106) u122 122),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4109⟩,⟨(R u57 Z1242 57),Z2413,Z3328,(R u57 Z1242 57)⟩,⟨(R u91 Z1598 91),Z2656,Z3829,(R u91 Z1598 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u96 Z1641 96),Z2663,Z3861⟩,⟨Z622,(R u37 Z1910 37),Z2842,Z3971⟩,⟨(R u28 Z991 28),Z2196,(R u57 Z3111 57),Z4124⟩,⟨Z1288,Z2420,Z3399,Z1288⟩⟩,⟨⟨(R u66 Z182 66),Z1750,Z2687,Z3886⟩,⟨Z749,(R u101 Z1985 101),Z2899,Z4011⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u44 Z2242 44),(R Z3184 u64 64),Z4140⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2469,Z3570,(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨Z401,Z1799,(R u101 (R u85 Z2746 85) 101),Z3923⟩,⟨(R u96 Z819 96),Z2031,(R u57 Z2925 57),Z4036⟩,⟨(R u21 Z1144 21),(R Z2351 u42 42),Z3247,Z4158⟩,⟨(R u96 Z1527 96),(R Z2591 u122 122),Z3719,(R u96 Z1527 96)⟩⟩,⟨⟨(R u106 (R u66 Z505 66) 106),(R Z1866 u108 108),Z2800,Z3944⟩,⟨(R u66 Z923 66),Z2061,(R u57 Z2955 57),Z4089⟩,⟨(R u96 Z1217 96),Z2390,(R u96 Z3303 96),(R u96 Z1217 96)⟩,⟨(R u96 Z1582 96),(R Z2645 u123 123),Z3778,(R u96 Z1582 96)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u96 Z1648 96),Z2675,Z3874⟩,⟨Z671,(R u101 Z1932 101),Z2856,Z3977⟩,⟨Z1016,(R (R Z2219 u108 108) u123 123),(R u121 Z3132 121),Z4128⟩,⟨Z1294,Z2426,Z3460,Z1294⟩⟩,⟨⟨Z187,(R u66 Z1754 66),Z2691,Z3900⟩,⟨Z777,(R u101 Z1995 101),Z2907,Z4020⟩,⟨(R u85 Z1104 85),Z2299,(R Z3205 u122 122),Z4144⟩,⟨(R u28 Z1408 28),(R Z2487 u108 108),Z3635,(R u28 Z1408 28)⟩⟩,⟨⟨Z429,(R (R Z1815 u67 67) u97 97),Z2766,Z3931⟩,⟨(R u96 Z823 96),Z2044,(R u121 Z2939 121),Z4042⟩,⟨(R u85 Z1166 85),(R u106 Z2366 106),(R Z3262 u123 123),Z4162⟩,⟨(R u96 Z1537 96),Z2615,Z3735,(R u96 Z1537 96)⟩⟩,⟨⟨(R u91 Z548 91),(R u37 (R Z1888 u5 5) 37),Z2806,Z3953⟩,⟨Z927,(R u121 (R u106 Z2093 106) 121),(R u57 Z3010 57),Z4099⟩,⟨(R u96 Z1223 96),Z2395,Z3307,(R u96 Z1223 96)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z2649,Z3786,(R u96 (R u91 Z1586 91) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 (R Z1658 u92 92) 96),Z2679,Z3878⟩,⟨Z697,(R u101 Z1937 101),(R Z2881 u64 64),Z3983⟩,⟨(R Z1039 u92 92),(R u44 Z2228 44),(R u121 Z3144 121),Z4132⟩,⟨Z1319,Z2432,Z3510,Z1319⟩⟩,⟨⟨Z287,Z1771,Z2696,Z3911⟩,⟨Z786,Z2011,Z2911,Z4026⟩,⟨(R u85 Z1110 85),(R u101 Z2320 101),(R Z3210 u122 122),Z4149⟩,⟨Z1447,(R (R Z2537 u81 81) u97 97),Z3663,Z1447⟩⟩,⟨⟨(R u66 Z496 66),(R u44 Z1820 44),Z2790,Z3935⟩,⟨(R u21 (R u1 Z847 1) 21),Z2048,(R u121 Z2943 121),Z4046⟩,⟨(R u85 Z1171 85),(R u106 Z2372 106),(R u96 Z3294 96),Z4166⟩,⟨(R u96 Z1541 96),Z2619,Z3758,(R u96 Z1541 96)⟩⟩,⟨⟨Z592,(R u101 Z1895 101),Z2815,Z3957⟩,⟨(R Z957 u27 27),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u44 (R u28 Z3072 28) 44),Z4106⟩,⟨(R u96 Z1228 96),Z2402,Z3311,(R u96 Z1228 96)⟩,⟨(R u91 Z1592 91),Z2653,Z3792,(R u91 Z1592 91)⟩⟩⟩,⟨⟨⟨Z160,Z1712,Z2683,Z3882⟩,⟨Z734,Z1958,Z2889,Z4001⟩,⟨(R u85 Z1060 85),(R u44 Z2232 44),(R Z3180 u64 64),Z4136⟩,⟨(R (R Z1338 u92 92) u122 122),Z2437,Z3525,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z309,Z1785,(R u37 (R u21 Z2720 21) 37),Z3918⟩,⟨(R u96 Z813 96),Z2025,(R u57 Z2921 57),Z4030⟩,⟨(R u21 Z1130 21),Z2339,(R Z3233 u64 64),Z4154⟩,⟨Z1500,Z2567,Z3672,Z1500⟩⟩,⟨⟨(R u106 (R u66 Z500 66) 106),Z1851,Z2794,Z3939⟩,⟨Z901,Z2054,(R u57 Z2948 57),Z4079⟩,⟨Z1201,Z2382,Z3298,Z1201⟩,⟨Z1553,Z2630,Z3763,Z1553⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z1905,Z2838,Z3963⟩,⟨(R u91 Z980 91),(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4110⟩,⟨(R u57 Z1245 57),Z2414,Z3331,(R u57 Z1245 57)⟩,⟨Z1599,Z2658,Z3830,Z1599⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u96 Z1642 96),Z2664,Z3866⟩,⟨(R (R Z665 u69 69) u73 73),(R u37 Z1912 37),Z2849,Z3972⟩,⟨(R u28 Z994 28),Z2211,(R u57 Z3112 57),Z4125⟩,⟨(R u28 Z1289 28),Z2421,Z3410,(R u28 Z1289 28)⟩⟩,⟨⟨(R u66 Z183 66),(R u66 Z1751 66),Z2688,Z3895⟩,⟨Z751,(R u101 Z1986 101),Z2901,Z4013⟩,⟨Z1076,(R u44 Z2243 44),Z3187,Z4141⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z2482 u108 108),Z3596,(R (R (R u91 Z1390 91) u92 92) u123 123)⟩⟩,⟨⟨Z402,Z1808,Z2753,Z3926⟩,⟨(R u96 Z820 96),Z2034,(R u57 Z2926 57),Z4038⟩,⟨(R u85 Z1156 85),(R u106 Z2356 106),(R Z3258 u123 123),Z4159⟩,⟨(R u96 Z1529 96),(R Z2592 u122 122),Z3721,(R u96 Z1529 96)⟩⟩,⟨⟨Z512,(R Z1868 u108 108),Z2802,Z3949⟩,⟨Z924,Z2064,(R u57 Z3000 57),Z4092⟩,⟨(R u96 Z1219 96),Z2391,Z3304,(R u96 Z1219 96)⟩,⟨(R u96 Z1583 96),(R Z2646 u123 123),Z3780,(R u96 Z1583 96)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u96 (R Z1654 u92 92) 96),Z2676,Z3875⟩,⟨Z680,(R u101 Z1933 101),Z2858,Z3978⟩,⟨Z1019,(R (R Z2220 u108 108) u123 123),(R u121 Z3137 121),Z4129⟩,⟨(R u28 Z1299 28),Z2427,Z3467,(R u28 Z1299 28)⟩⟩,⟨⟨Z247,(R u106 (R u66 Z1756 66) 106),Z2692,Z3906⟩,⟨Z778,(R u101 Z1996 101),Z2908,Z4022⟩,⟨(R u85 Z1106 85),(R u101 Z2304 101),(R Z3206 u122 122),Z4145⟩,⟨(R u28 Z1409 28),Z2488,Z3644,(R u28 Z1409 28)⟩⟩,⟨⟨Z459,(R (R Z1817 u67 67) u97 97),Z2768,Z3932⟩,⟨Z825,Z2045,(R u121 Z2940 121),Z4043⟩,⟨(R u85 Z1167 85),(R u106 Z2367 106),(R Z3263 u123 123),Z4163⟩,⟨(R u96 Z1538 96),Z2616,Z3739,(R u96 Z1538 96)⟩⟩,⟨⟨(R u91 Z557 91),(R u101 Z1889 101),Z2811,Z3954⟩,⟨(R u66 Z928 66),(R u121 (R u106 Z2096 106) 121),(R u57 Z3011 57),Z4101⟩,⟨(R u96 Z1225 96),Z2398,(R u96 Z3308 96),(R u96 Z1225 96)⟩,⟨(R u96 Z1587 96),Z2650,Z3787,(R u96 Z1587 96)⟩⟩⟩,⟨⟨⟨Z113,(R u37 (R u1 Z1666 1) 37),Z2680,Z3879⟩,⟨Z713,(R u101 Z1939 101),(R Z2884 u64 64),Z3993⟩,⟨(R Z1040 u92 92),(R u44 Z2229 44),Z3155,Z4133⟩,⟨Z1331,Z2433,Z3515,Z1331⟩⟩,⟨⟨(R Z297 u69 69),Z1773,(R u37 (R u21 Z2710 21) 37),Z3914⟩,⟨Z790,Z2019,(R u57 Z2914 57),Z4027⟩,⟨(R u85 Z1111 85),Z2325,Z3211,Z4150⟩,⟨Z1470,Z2562,Z3665,Z1470⟩⟩,⟨⟨Z497,(R u44 Z1827 44),Z2791,Z3936⟩,⟨(R u21 (R u1 Z849 1) 21),Z2049,(R u121 Z2944 121),Z4047⟩,⟨Z1180,(R u106 Z2373 106),Z3295,Z4167⟩,⟨(R u96 Z1542 96),Z2620,Z3759,(R u96 Z1542 96)⟩⟩,⟨⟨Z596,(R u101 Z1896 101),Z2823,Z3958⟩,⟨(R u91 Z967 91),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4107⟩,⟨Z1231,Z2409,Z3321,Z1231⟩,⟨Z1595,Z2654,Z3826,Z1595⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z1724,Z2684,Z3883⟩,⟨Z740,(R u37 Z1959 37),Z2892,Z4003⟩,⟨(R u85 Z1064 85),(R u44 Z2233 44),(R Z3181 u64 64),Z4137⟩,⟨(R (R Z1340 u92 92) u122 122),(R u44 Z2446 44),Z3563,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1787,(R u101 (R u85 Z2736 85) 101),Z3919⟩,⟨Z814,Z2028,(R u57 Z2922 57),Z4031⟩,⟨(R u21 Z1133 21),Z2343,(R Z3234 u64 64),Z4155⟩,⟨Z1507,Z2577,Z3689,Z1507⟩⟩,⟨⟨(R u106 Z501 106),Z1854,Z2795,Z3940⟩,⟨Z920,Z2056,(R u57 Z2950 57),Z4083⟩,⟨(R u96 Z1213 96),Z2385,(R u96 Z3299 96),(R u96 Z1213 96)⟩,⟨Z1569,(R Z2641 u123 123),Z3764,Z1569⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R u37 Z1906 37),Z2839,Z3964⟩,⟨(R (R Z985 u67 67) u81 81),Z2170,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4111⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2415,Z3339,(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u96 Z1634 96),Z2659,Z3833,(R u96 Z1634 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
