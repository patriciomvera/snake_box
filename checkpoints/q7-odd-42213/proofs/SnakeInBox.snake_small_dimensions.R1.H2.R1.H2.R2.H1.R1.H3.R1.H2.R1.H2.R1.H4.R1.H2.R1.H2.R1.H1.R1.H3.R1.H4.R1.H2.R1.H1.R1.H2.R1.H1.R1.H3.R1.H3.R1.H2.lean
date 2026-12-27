import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2677233 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913031292) (lf 57349) (lf 57349)) (lf 1925307) (lf 121510330671253) (lf 1139548160517701820)) (node (lf 95118293049477) (lf 1548349) (lf 139103322218709) (lf 3318163)) (node (lf 963857191810515078) (lf 125908377247941) (lf 128108474179749) (lf 10604445726)) (node (lf 106113677910169) (lf 6241787981) (lf 16040911023) (lf 14362632278))) (node (node (node (lf 2483200005) (lf 123159664394326) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488437388) (lf 1108007568553951382) (lf 3293443)) (node (lf 7674638256168252850312) (lf 103915996946589) (lf 6510338139) (lf 3424615)) (node (lf 102815008792731) (lf 127007486189767) (lf 9076870068535266394310) (lf 16912679036)) (node (lf 319523) (lf 7449747535) (lf 1007733) (lf 1597608))) (node (node (node (lf 11208302727) (lf 138553901154406) (lf 11208302727) (lf 11208302727)) (lf 106114751766697) (lf 14967087323) (lf 3326251)) (node (lf 46731190509573) (lf 106115691421857) (lf 122609976598687) (lf 3187075)) (node (lf 33537319477269) (lf 57729259986953) (lf 15638241481) (lf 138548935098396)) (node (lf 6641602578041397330052) (lf 53331750395977) (lf 1859795) (lf 15033860192))) (node (node (lf 84122371432581) (lf 99517749035156) (lf 53332555767885) (lf 3244363)) (node (lf 117110136283269) (lf 1614019) (lf 1153045214564941984) (lf 86871082516496)) (node (lf 105014166282395) (lf 1044945627757707400) (lf 68726792233005) (lf 138549069316126)) (node (lf 128104984289445) (lf 1728595) (lf 1007707) (lf 16913006716)))) (node (node (node (node (lf 1106053) (lf 125357748158536) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 990909030104334484) (lf 210014909087806)) (node (lf 25840603766799) (lf 106115557187765) (lf 139103322218653) (lf 3473761)) (node (lf 88520954912905) (lf 8412634141899923931268) (lf 1044961022799544484) (lf 1474712)) (node (lf 88521223381137) (lf 7315628109) (lf 16040960177) (lf 15302156388))) (node (node (node (lf 11074084997) (lf 138552827412566) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 53332287348821) (lf 3416479)) (node (lf 1812111379) (lf 9298023808194401632412) (lf 6510338079) (lf 3342703)) (node (lf 120407194820755) (lf 127007083520135) (lf 9076870068535266164902) (lf 11275567132)) (node (lf 1368227) (lf 14027448519) (lf 1007699) (lf 15033761888))) (node (node (lf 13355835527) (lf 12953460905) (lf 14967070931) (lf 3178813)) (node (lf 99516071190675) (lf 141300197728417) (lf 53332690051153) (lf 3416479)) (node (lf 121508719763613) (lf 99135754527523827993837576) (lf 1049465172316979368) (lf 12080889886)) (node (lf 6912598055) (lf 14027448521) (lf 1024117) (lf 1925300))) (node (node (lf 110511187370117) (lf 516135) (lf 53332555702301) (lf 3391829)) (node (lf 5838659603) (lf 1613893) (lf 1859683) (lf 12080775184)) (node (lf 8191210140627843104918) (lf 1695949) (lf 15906676941) (lf 1474723)) (node (lf 1044931881915957412) (lf 6107619411) (lf 16846119099) (lf 14228676692)))) (node (node (node (node (lf 1204359) (lf 138551887888456) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 12617996333166656897046) (lf 17249050817)) (node (lf 96217938911367) (lf 139100906021045) (lf 139103053652125) (lf 3228003)) (node (lf 84122707067016) (lf 47834058006599) (lf 61029942616135) (lf 13423018056)) (node (lf 106113677861009) (lf 14832738501) (lf 15906513073) (lf 1925155))) (node (node (node (lf 13221666949) (lf 15772418144) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 6510288983) (lf 3227925)) (node (lf 14161191059) (lf 516143) (lf 6376054815) (lf 3252619)) (node (lf 981871590655615122) (lf 127008023044231) (lf 7047274569) (lf 13087506460)) (node (lf 1315075282931302404) (lf 14966972615) (lf 13651140117477859147826) (lf 1925288))) (node (node (lf 7305658333200028598407) (lf 483379) (lf 16846119067) (lf 3342663)) (node (lf 86321931657349) (lf 9445602264933595480224) (lf 12986944728738332016672) (lf 3359103)) (node (lf 8117414157133615890572) (lf 110514274869385) (lf 1007723) (lf 109961766567966)) (node (lf 127004935774343) (lf 14027432137) (lf 8389566549) (lf 13423345736))) (node (node (lf 110512261177481) (lf 4228177943) (lf 68725718556701) (lf 3408215)) (node (lf 87421443301523) (lf 55531042086981) (lf 1876069) (lf 109960827043856)) (node (lf 1318945) (lf 1695939) (lf 139104127590573) (lf 1597475)) (node (lf 1044931881915941000) (lf 14698602707) (lf 14020088513050675216444) (lf 15033983072)))) (node (node (node (node (lf 1597587) (lf 126458065109076) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 122609976533143) (lf 3162371)) (node (lf 927837191354310790) (lf 139101174472885) (lf 9298167940976811278492) (lf 3391845)) (node (lf 17044376608787) (lf 98530627489893313900199942) (lf 13208364209916567371814) (lf 15302066276)) (node (lf 7084274890716363292816) (lf 14832738445) (lf 1071986469257216176) (lf 16912769148))) (node (node (node (lf 4764803079) (lf 15772450916) (lf 4764803079) (lf 4764803079)) (lf 106114751783081) (lf 5973385289) (lf 3309861)) (node (lf 12013756563) (lf 106115691307167) (lf 123710025162959) (lf 3449251)) (node (lf 1286173) (lf 1646665) (lf 128108608659625) (lf 123155772080156)) (node (lf 125906229469349) (lf 8781650092566125265038) (lf 2023603) (lf 1597620))) (node (node (lf 110510650499207) (lf 12550824083) (lf 68725987057755) (lf 3457353)) (node (lf 117108257235077) (lf 565315) (lf 123709890896033) (lf 3506559)) (node (lf 86441664369572614550798350) (lf 114912455598217) (lf 2056427) (lf 125354929586206)) (node (lf 97318121824421) (lf 15101206729) (lf 2056315) (lf 15302393956))) (node (node (lf 24740957921293) (lf 12819341499) (lf 139103053766869) (lf 3539287)) (node (lf 118207768879239) (lf 112713432342661) (lf 107598382910851810972958756) (lf 126453501706256)) (node (lf 53328528777233) (lf 1925339) (lf 7449927727) (lf 13423108168)) (node (lf 1433763) (lf 102762089264516544363790356) (lf 139104127525053) (lf 15436636262))))) (node (node (node (node (node (lf 155655) (lf 116561655005256) (lf 155655) (lf 155655)) (lf 1053944579064430754) (lf 120960574963908) (lf 1153060608667254972)) (node (lf 918828891648401540) (lf 68723570860061) (lf 123709890928797) (lf 3375457)) (node (lf 88520954929301) (lf 125907840311429) (lf 130307497435301) (lf 1245219)) (node (lf 123705863954585) (lf 7315529805) (lf 16040714415) (lf 15033172003))) (node (node (node (lf 4630683653) (lf 125358687682646) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 1108003719927611542) (lf 3326211)) (node (lf 7674638256168252833928) (lf 139100905971885) (lf 6510338135) (lf 3178861)) (node (lf 120407194837147) (lf 113812943986823) (lf 9076870068535266394278) (lf 86871887822876)) (node (lf 417827) (lf 6375989319) (lf 958563) (lf 13423149128))) (node (node (node (lf 13355786375) (lf 16912449643) (lf 13355786375) (lf 13355786375)) (lf 11879686313) (lf 14832853203) (lf 3522871)) (node (lf 1243008891726479364) (lf 141300197744829) (lf 1008928926708908190) (lf 3219847)) (node (lf 85837127663781805736280076) (lf 57729796874309) (lf 15638241449) (lf 10603487262)) (node (lf 8412490009117514285188) (lf 53331750395921) (lf 1859763) (lf 15302295652))) (node (node (lf 92918464454789) (lf 846776247694688404) (lf 68725987057749) (lf 3293515)) (node (lf 7822122132367603810436) (lf 1630403) (lf 9445746397716005126304) (lf 9663963152)) (node (lf 122606218076303) (lf 1044949476249747592) (lf 13429720636300764741676) (lf 1376291)) (node (lf 128104447385737) (lf 5839167571) (lf 1007675) (lf 13422362691)))) (node (node (node (node (lf 1204357) (lf 126457259802696) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 120960574849172) (lf 210014908956734)) (node (lf 43432789811215) (lf 106115557187741) (lf 139103053717709) (lf 3490145)) (node (lf 720660063086346376) (lf 8412670170696942895236) (lf 1062975421309026468) (lf 1573016)) (node (lf 106113677893785) (lf 14027432133) (lf 17248936145) (lf 15435874339))) (node (node (node (lf 13221568645) (lf 125359358771296) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 48934106603593) (lf 3547567)) (node (lf 10134659219) (lf 9298010295745849426076) (lf 6376087639) (lf 3482023)) (node (lf 120409073901723) (lf 127008023109831) (lf 9076870067985174806694) (lf 12080873500)) (node (lf 1466531) (lf 14966989007) (lf 1007667) (lf 15302197348))) (node (node (lf 11208417415) (lf 11879653521) (lf 16846151899) (lf 3547567)) (node (lf 117108257235091) (lf 869299194305052832) (lf 12986944728738600517712) (lf 3441021)) (node (lf 6936696433977169445004) (lf 99135754527527676485877768) (lf 893035) (lf 12886196254)) (node (lf 6912532487) (lf 15101206735) (lf 958565) (lf 16912908412))) (node (node (lf 110512261111941) (lf 516119) (lf 68725987057693) (lf 3490133)) (node (lf 2080563207) (lf 46734412161093) (lf 6913040483) (lf 12886081552)) (node (lf 8191210140627843104910) (lf 1679555) (lf 15906676909) (lf 1572899)) (node (lf 8560081976655523119240) (lf 14430150867) (lf 2072701) (lf 14362001475)))) (node (node (node (node (lf 1335431) (lf 117661971955796) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 12617969311018801217558) (lf 141304224555201)) (node (lf 113810124955783) (lf 139100906021021) (lf 9298167940976811344076) (lf 3309923)) (node (lf 87971199107208) (lf 56630687899719) (lf 61029942616103) (lf 14228324436)) (node (lf 123705863905425) (lf 15906480325) (lf 17248886961) (lf 1335403))) (node (node (node (lf 13221798021) (lf 138553498501216) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 5973401673) (lf 3522845)) (node (lf 10403111059) (lf 516127) (lf 6375989279) (lf 3375481)) (node (lf 981886983952629915) (lf 7896134315035445444742) (lf 7047258185) (lf 109961632350236)) (node (lf 99517413531813) (lf 16040714439) (lf 2056439) (lf 16912810108))) (node (node (lf 1122313) (lf 417811) (lf 9224371956933029675162) (lf 3375433)) (node (lf 99516339658901) (lf 1153027620231053472) (lf 12986944727638820388896) (lf 3383707)) (node (lf 1302559) (lf 128107132035271) (lf 1941739) (lf 116558836432926)) (node (lf 127005338427527) (lf 114912724066449) (lf 7852564565) (lf 14228652116))) (node (node (lf 110512261243017) (lf 1396149972701069334) (lf 123709890978005) (lf 3424599)) (node (lf 118207768879251) (lf 55531042021381) (lf 59930430971973) (lf 116557896908816)) (node (lf 18144022470673) (lf 1794255) (lf 9298226494919463764140) (lf 1335363)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 14020088509751603462204) (lf 15301640259)))) (node (node (node (node (lf 873787397950718084) (lf 14227955796) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992653) (lf 135804653068439) (lf 3187075)) (node (lf 114908697059465) (lf 106115557073053) (lf 9298154428528259072156) (lf 3457381)) (node (lf 32437673631771) (lf 98531217785703672605851654) (lf 13208337187768711561254) (lf 15436284006)) (node (lf 8265006124671624773776) (lf 15906480269) (lf 1153052362329948336) (lf 1474728))) (node (node (node (lf 4764917767) (lf 138553766936676) (lf 4764917767) (lf 4764917767)) (lf 97318524493969) (lf 6510288969) (lf 3162411)) (node (lf 7748434236364146507923) (lf 105565935583406) (lf 123710025162911) (lf 3473785)) (node (lf 18143888236565) (lf 48933166964805) (lf 15638257865) (lf 125354795368476)) (node (lf 125905424130181) (lf 1712209) (lf 2056419) (lf 13423247432))) (node (node (lf 92919001325703) (lf 103915996881045) (lf 53332555816989) (lf 3490121)) (node (lf 117110136316053) (lf 581699) (lf 141302345474209) (lf 3539327)) (node (lf 86441664369572614550765582) (lf 1044949476249747652) (lf 1941613) (lf 126454441230366)) (node (lf 92919941079177) (lf 14027399313) (lf 1024123) (lf 15436611686))) (node (node (lf 42333143965709) (lf 12685107355) (lf 121510733455517) (lf 3391835)) (node (lf 118208171532435) (lf 125908377215173) (lf 107598678058756990325784612) (lf 15771762704)) (node (lf 88521357631641) (lf 1053962173398220994) (lf 7449731119) (lf 14227767331)) (node (lf 1532079) (lf 102762974726248130400632852) (lf 1153060609606910172) (lf 1925187))))) (node (node (node (node (node (lf 286727) (lf 117661166649416) (lf 286727) (lf 286727)) (lf 1417261) (lf 120960574963860) (lf 7449862207)) (node (lf 918828892453732493) (lf 68723570745373) (lf 139103322218701) (lf 3408225)) (node (lf 84122774184073) (lf 125908377182341) (lf 1062977070778040516) (lf 1335448)) (node (lf 106113677910161) (lf 6241755205) (lf 1076488969238724782) (lf 15033720928))) (node (node (node (lf 78582687194285503361908741) (lf 126458199326806) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228243495) (lf 1108007568553853078) (lf 3350935)) (node (lf 1204243) (lf 139100905971869) (lf 53332690001951) (lf 3211631)) (node (lf 102814874558611) (lf 127008023060679) (lf 8781695141208057757862) (lf 10469269532)) (node (lf 811043) (lf 7449731143) (lf 958547) (lf 14228455508))) (node (node (node (lf 10134610055) (lf 16913358972) (lf 10134610055) (lf 10134610055)) (lf 12953460909) (lf 16846135515) (lf 3359035)) (node (lf 1243039678521843730) (lf 106115557105825) (lf 1004422578034032798) (lf 3375485)) (node (lf 85837127663781805736230924) (lf 99135754527527676485877828) (lf 128108474212521) (lf 10940039198)) (node (lf 8412526040113556504708) (lf 53331750363153) (lf 1728691) (lf 15436513382))) (node (node (lf 110510650499205) (lf 103366241058964) (lf 53332555767837) (lf 3342667)) (node (lf 7822230220957683957892) (lf 1728707) (lf 1153045214564843680) (lf 10939924496)) (node (lf 7010483411371519295630) (lf 1044949476249731208) (lf 13429788191944845393964) (lf 1376419)) (node (lf 128104984289417) (lf 6107603027) (lf 16980599003) (lf 13423370312)))) (node (node (node (node (lf 1335429) (lf 13422649416) (lf 1335429) (lf 1335429)) (lf 7315234829) (lf 1761367) (lf 210014103650366)) (node (lf 87420906365063) (lf 139101174472891) (lf 121510330736797) (lf 3514795)) (node (lf 720660063086346376) (lf 8412670172895966150788) (lf 1062977070777794724) (lf 1245251)) (node (lf 123705863938201) (lf 14832771277) (lf 17248936113) (lf 15436374118))) (node (node (node (lf 13221601413) (lf 126458870415456) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 5973401685) (lf 3383707)) (node (lf 10403094675) (lf 1564735) (lf 6376087583) (lf 3359091)) (node (lf 120409073868947) (lf 118211393151111) (lf 1908841) (lf 12886179868)) (node (lf 1859747) (lf 16040730831) (lf 811091) (lf 15436415078))) (node (node (lf 13355901063) (lf 12953460881) (lf 14967070875) (lf 3211591)) (node (lf 99516339626131) (lf 1153027620231151792) (lf 12986944728738600517664) (lf 3506557)) (node (lf 8117288054694580748428) (lf 99135754527527676485861384) (lf 909419) (lf 10603749406)) (node (lf 96218610196615) (lf 14027448465) (lf 958549) (lf 1572931))) (node (node (lf 92919001391241) (lf 319511) (lf 68725718556749) (lf 3539285)) (node (lf 5838725143) (lf 55531042054213) (lf 106993846205060452603936802) (lf 9664225296)) (node (lf 8191210140627843072142) (lf 1794253) (lf 16980484301) (lf 1573027)) (node (lf 1044928033423917192) (lf 14698586323) (lf 14020088513050675347548) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 123159530176596) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 12617996333166656798742) (lf 17248821441)) (node (lf 783713206245908614) (lf 106115557138605) (lf 8265136760400524181660) (lf 3342691)) (node (lf 87971199090824) (lf 47833655336967) (lf 61029808365639) (lf 14362542166)) (node (lf 123708011454617) (lf 13758931085) (lf 1153052362330144976) (lf 1925283))) (node (node (node (lf 7231862348606289805445) (lf 126459138850916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 53332287332425) (lf 3522847)) (node (lf 12013723795) (lf 4228243487) (lf 123710025195735) (lf 3408249)) (node (lf 981886983818403986) (lf 8486430125394151096454) (lf 15638257893) (lf 116558702215196)) (node (lf 125905692598437) (lf 13893165199) (lf 2023651) (lf 1573044))) (node (node (lf 84122371432583) (lf 12550840499) (lf 1810525) (lf 3408201)) (node (lf 117108525703317) (lf 1153027620096835744) (lf 123710025212065) (lf 3408255)) (node (lf 34636831121435) (lf 114912455614601) (lf 1958123) (lf 117658348077086)) (node (lf 783718705347707014) (lf 15101206733) (lf 16577781975) (lf 14362869846))) (node (node (lf 7379454313395251101828) (lf 4228358203) (lf 139103322218715) (lf 3473751)) (node (lf 87421443301511) (lf 117111747322053) (lf 107598678076773038304280644) (lf 123154966773776)) (node (lf 53328528793629) (lf 1925327) (lf 1957999) (lf 1597603)) (node (lf 1433773) (lf 1744981) (lf 141304224653501) (lf 15302418532)))) (node (node (node (node (lf 1089541) (lf 15772319828) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 1108007568553951430) (lf 3227907)) (node (lf 7674638247921714299016) (lf 139101174472877) (lf 9298167940976408625308) (lf 3506533)) (node (lf 50029859676187) (lf 98531217821735768159698950) (lf 13208364209916567142438) (lf 1245291)) (node (lf 1335331) (lf 1695823) (lf 1153052362061512880) (lf 1573032))) (node (node (node (lf 9597689991) (lf 15435915366) (lf 9597689991) (lf 9597689991)) (lf 11879702697) (lf 1794139) (lf 3244331)) (node (lf 1220629) (lf 105015844126878) (lf 123710025097375) (lf 3506553)) (node (lf 33537319477275) (lf 57729259987013) (lf 15638257833) (lf 126454307012636)) (node (lf 125906229502117) (lf 53331750412361) (lf 2056403) (lf 14228553812))) (node (node (lf 110511187370119) (lf 103366241173668) (lf 68725718605909) (lf 3162443)) (node (lf 99516339626117) (lf 680003) (lf 1153045214564942032) (lf 10201726992)) (node (lf 88521357615255) (lf 936859236700815496) (lf 68726792429645) (lf 10604077086)) (node (lf 128104447402149) (lf 15101206673) (lf 8389615707) (lf 1572971))) (node (node (lf 86321394720901) (lf 12819325083) (lf 139103053766813) (lf 3440987)) (node (lf 118208171532423) (lf 117111478853765) (lf 107598678076773038304034852) (lf 138548129792016)) (node (lf 106113677910173) (lf 1679437) (lf 13503516619794991923246) (lf 14228414548)) (node (lf 1925295) (lf 102762974708232082422267924) (lf 1153060609606910140) (lf 1925315))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123158724870216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 117112082825364) (lf 210014909087838)) (node (lf 918828892453707908) (lf 1423171021246398492) (lf 123709890863261) (lf 3440993)) (node (lf 88520954929289) (lf 7822338331541218279556) (lf 1062977070778040484) (lf 1376408)) (node (lf 123708011454623) (lf 7315497029) (lf 16040960209) (lf 15301640227))) (node (node (node (lf 10000343173) (lf 15772336214) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 9076798001593970114710) (lf 3375365)) (node (lf 1543675923) (lf 139100905906333) (lf 6510338127) (lf 3309935)) (node (lf 102815008776339) (lf 118210990497927) (lf 9076843046387410583718) (lf 10940022812)) (node (lf 1351843) (lf 7449862223) (lf 1007715) (lf 14362673238))) (node (node (lf 11208351879) (lf 106114751733905) (lf 14832853147) (lf 3391803)) (node (lf 86321931657363) (lf 141300197728433) (lf 1843297) (lf 3391869)) (node (lf 103914654638235) (lf 99135164195684672269221896) (lf 15638012073) (lf 11275583518)) (node (lf 1368103) (lf 123709085573321) (lf 1126035161941164210) (lf 1474667))) (node (node (lf 92919001325701) (lf 516147) (lf 68725987057741) (lf 3375445)) (node (lf 1237015) (lf 1859779) (lf 1153045214430625952) (lf 11275468816)) (node (lf 8191075032088930599054) (lf 12175328519692063703106) (lf 16980484325) (lf 1474595)) (node (lf 792726454291169416) (lf 5704933395) (lf 16980598971) (lf 14227767363)))) (node (node (node (node (lf 1597573) (lf 15772221512) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 12617996333166656897094) (lf 17249050849)) (node (lf 96217938927759) (lf 103916399665309) (lf 139103053717661) (lf 3539297)) (node (lf 87971199107220) (lf 1630279) (lf 1892455) (lf 1597592)) (node (lf 123708011454621) (lf 15906513101) (lf 16040730801) (lf 876579))) (node (node (node (lf 11074183301) (lf 15033262176) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 53332287348809) (lf 3178773)) (node (lf 12013707411) (lf 516155) (lf 6376054863) (lf 3391859)) (node (lf 837756402579759250) (lf 127007486173319) (lf 7047274597) (lf 10469531676)) (node (lf 1351717) (lf 14027448463) (lf 679987) (lf 1376363))) (node (node (lf 13356032135) (lf 1466419) (lf 14698569883) (lf 3227975)) (node (lf 117110136283283) (lf 1153027620231151776) (lf 12986944728738600452128) (lf 3539325)) (node (lf 8117414157133615939732) (lf 114912455614661) (lf 876643) (lf 13087522846)) (node (lf 127005338443943) (lf 123709085556937) (lf 8389566565) (lf 1597632))) (node (node (lf 110511187435657) (lf 4228276247) (lf 51132995575837) (lf 3359063)) (node (lf 5838659591) (lf 46734143692805) (lf 15504023779) (lf 13087408144)) (node (lf 8191210140077751713934) (lf 1925325) (lf 16980484269) (lf 548899)) (node (lf 1044931881915957384) (lf 14295916691) (lf 14020088513050675347516) (lf 15033172035)))) (node (node (node (node (lf 1335443) (lf 125358553464916) (lf 1335443) (lf 1335443)) (lf 11611185293) (lf 135804653068487) (lf 141304157438144)) (node (lf 927837190414786694) (lf 106115557138589) (lf 9298167940976811344028) (lf 3375461)) (node (lf 1269787) (lf 56630687883271) (lf 13208364209916567371846) (lf 15033630816)) (node (lf 123708011454609) (lf 15906611405) (lf 1153052362330144944) (lf 16912449571))) (node (node (node (lf 1105927) (lf 15301697636) (lf 1105927) (lf 1105927)) (lf 8781505959783715618958) (lf 6510288981) (lf 3178789)) (node (lf 14161207443) (lf 106115691405471) (lf 123710025195679) (lf 3424633)) (node (lf 981886983952621714) (lf 8486466157489704943750) (lf 128108608659657) (lf 117658213859356)) (node (lf 99517145063557) (lf 16040845519) (lf 2023635) (lf 1474627))) (node (node (lf 92918464454791) (lf 12148170899) (lf 53332555817045) (lf 3424585)) (node (lf 99516071190661) (lf 1597507) (lf 141302345474257) (lf 3441023)) (node (lf 86441664369572614550798358) (lf 128107132035269) (lf 1925347) (lf 123155906297886)) (node (lf 1035923583015338118) (lf 14027432081) (lf 206715971502168) (lf 15033958496))) (node (node (lf 1155085) (lf 94905178124558541550665754) (lf 123709890977949) (lf 3490135)) (node (lf 118208171548823) (lf 125907840344261) (lf 107598678076773038304280612) (lf 125353990062096)) (node (lf 53328528793617) (lf 1794243) (lf 7449927759) (lf 13422362659)) (node (lf 1532077) (lf 102762974726248130400632900) (lf 141304224522429) (lf 15435874371)))) (node (node (node (node (lf 1409359877) (lf 138552693194836) (lf 1409359877) (lf 1409359877)) (lf 15906218125) (lf 999917328870719638) (lf 3252619)) (node (lf 7674638256168252850316) (lf 139101174472861) (lf 1826911) (lf 3359079)) (node (lf 87421711769747) (lf 118211393167559) (lf 131407277777063) (lf 1925272)) (node (lf 303139) (lf 6376005711) (lf 1153051262549885104) (lf 1376323))) (node (node (node (lf 10134560903) (lf 15772467302) (lf 10134560903) (lf 10134560903)) (lf 12953460911) (lf 104576584825608357357961242) (lf 3309867)) (node (lf 46731190509587) (lf 106115691421873) (lf 122610245099679) (lf 3539321)) (node (lf 33537051025429) (lf 57729796874311) (lf 128108608430249) (lf 15771861020)) (node (lf 125906229436549) (lf 53331750412305) (lf 2056371) (lf 14362771542))) (node (node (lf 110512261111943) (lf 103366241173652) (lf 51133398294557) (lf 3195211)) (node (lf 117110136348821) (lf 811075) (lf 1013431976714698912) (lf 85771570872336)) (node (lf 88521357615247) (lf 8560226109437932765320) (lf 68726792429613) (lf 15771877406)) (node (lf 97318121808009) (lf 8265082710607389065360) (lf 8389615675) (lf 1925312))) (node (node (lf 112710479126669) (lf 16845889723) (lf 123709890928845) (lf 3490139)) (node (lf 711652314142883974) (lf 125907571875973) (lf 125909316706469) (lf 10470227996)) (node (lf 88521357598865) (lf 5436448837) (lf 16040911055) (lf 14362001443)) (node (lf 1532067) (lf 102762974726248130400518164) (lf 1153060609606779068) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211e21d84371005 0x2126189842f081d 0x212e3ea84310fad 0x213640984311029) (w 0x213421b842d1041 0x3740db8264909b 0x21462ed860a909f 0xf8c20848538566)) (q (w 0x17b42d483f690ab 0x21662d4860a90af 0x1a6242dc53f06bd 0xa5c12f485d8d92) (w 0x2186369866e90bf 0x1b1a431c4a910a5 0x219e34288658d92 0x21ae26688698bda))) (q (q (w 0x148a436c55d08ce 0xc22437c5b90b86 0x100c20285670062 0x21c61f685e50bf6) (w 0x21ce25e84b706f5 0x101243ac5af0821 0x1b4243bc5fb0b7a 0x21ee36288798da6)) (q (w 0x176c25885f10c16 0x3c407a801a90fb 0x2206076841290ff 0x107e20f85b70849) (w 0x101a212c4b9063e 0x2216070888385fa 0x221e31686d10c19 0x22263e585670f85)))) (q (q (q (w 0x222e40f8567102d 0x223615b82b90405 0x145a447c1810225 0x1b4c359451789d6) (w 0x36c20248918da2 0x19bc36986669127 0x225e361865e912b 0x22660ca81810ead)) (q (w 0x1b4c341489b8226 0xff244fc6d1113b 0x1734216840f112a 0x1ab42d848a187c6) (w 0x1b4430546ad8c5a 0x226c3eb48a38c5a 0x6540c1874a9137 0x14244dc1131136))) (q (q (w 0x16b427d48a5864e 0x22a63648668914f 0x227433748ab8d0a 0x149a456c40f113b) (w 0x1a3434548af864a 0x22c619284228d17 0x1082459c5db0c0d 0x16a430348b58976)) (q (w 0x22e617a8402916f 0x182245dc26b0c15 0x20e410148bd8bb6 0x22fe0d381b30372) (w 0x1c8a460c327083d 0x36c39a48c38316 0x90410148c58e56 0x232617a840a918f))))) (q (q (q (q (w 0x59a465c24905a9 0xf6427348cd82f6 0x23462ad8600919f 0x234e3d280db0f35) (w 0x235640180db0f75 0x44246bc5670c05 0x168430548d981b6 0x237614c860291b7)) (q (w 0xd9c31f86810cc5 0x95c12f48df83e6 0xb32471c0cf11c3 0xc9c00d48e58492) (w 0x23a60d9826491cf 0xffa475c2990bfd 0x3921fcc3f90b4a 0x189432043ff815a))) (q (q (w 0xfac202464183e6 0x23be02781ec91db 0x80a478c2a50bfd 0x227c42948f38bce) (w 0x1ef2267c4cf11eb 0x231646280d301aa 0x23de1b0838b06c5 0x180a47cc20f0405)) (q (w 0x23f624888fb8ada 0x19aa47fc44d0985 0x118c390466b8d1a 0x1f040ca87b49203) (w 0x239e17188e69207 0x241640a81950fa5 0x241e41081950fa9 0x6e4484c24903e1)))) (q (q (q (w 0x6340c587d69217 0x69c0d481ec921b 0x24462ad8602921f 0x1ad2489c6b90d6d) (w 0x12d446049159152 0x24661098202922f 0x1a7a48dc4bb083d 0x1784305469f8da6)) (q (w 0x247e2d5860a923b 0x1372490c5e508a5 0x18fc0f94923890a 0x24960e881ee8c7f) (w 0xecc2c249278a7e 0x24ae30a859c9253 0xec4220839106f5 0x175a496c4e509ce))) (q (q (w 0x6cc0f8492f922a 0x92416949318482 0x15bc121859e9267 0x24de42c8410926b) (w 0x1a0c316866f0da2 0x7ba49cc43109a2 0x404101804b0472 0x24c448780b504aa)) (q (w 0x62c06981149277 0x1d143a7801a927b 0x3dc07c80f30e9f 0x1fb443f8754927f) (w 0x1d4a49fc93f0f02 0x21fe3f4877d10fe 0x7ba49cc4a31271 0x250e2a389418492)))))) (q (q (q (q (q (w 0x25160c5829f05a9 0x17c24a3c6b90d95 0x176c2f749498bb6 0x253622a85f09297) (w 0x1b4631686d110c5 0x253e11682290595 0x14224a8c0d10229 0x128c207495385f6)) (q (w 0xd9c44b86a492ab 0x1ae433948978afa 0x195a4abc6d70ce7 0xd2c32bc6870d72) (w 0x1ac430e495989a2 0xa44151820292b7 0x1c4ad866092bb 0x21a4265495b86ce))) (q (q (w 0x18a436385f090d3 0x219e43385f092bf 0x19bc4aa496189a6 0x18c0f8462d8c5a) (w 0x48c23e845280c7 0x259612a820292c7 0xa4e14982a70405 0x188a153c89f0c15)) (q (w 0x95c05d46238c4a 0xfdc2d684f48c4b 0x1a6631486690d32 0x132a4b3c1a903a9) (w 0x218c25486d90d16 0x19de346867692d3 0x182a4b5c0cd11c1 0x17b24b6c2ad0bb2)))) (q (q (q (w 0x22b4266496f8bb6 0x1f6417687d0915b 0x219e43384cc92e3 0x15cc2ce82130b29) (w 0x1a3432d49738b2a 0x25de17683f692eb 0x25e62f885a907f5 0x187630f861d000d)) (q (w 0x187e11682290599 0x165c2ce838f0ae5 0x128c254875492f7 0x1eec17687c292fb) (w 0x26061c385ec92ff 0x190a185c0330615 0x73c101462b8c56 0xbcc17788088c87))) (q (q (w 0x260e2ad85ec85e7 0xd9a31ec63d03e5 0xa2410146618cc2 0x13ec0d78264930b) (w 0xa841478202930f 0xfdc2d485f08543 0x1b1e31486690d8e 0x196210ac21504bd)) (q (w 0x1f40a846598d56 0x18a433483f89313 0x15c62b885068c53 0x1a334c46107ed) (w 0xfea30cc61b0c32 0xf8c4aa461b88ca 0x263623284cc9317 0xb2a316c62d0d05))))) (q (q (q (q (w 0x128c456498f830a 0x264e18285089323 0x54243ec2b310f9 0x18b426840818102) (w 0x18b625187a682a3 0x10124cac06d0141 0x8bc04b4997891e 0x266e03981149333)) (q (w 0x1d4a4c2c2951309 0x92c4ca499d81da 0x267e1f58406932b 0x9724d0c6d30d2d) (w 0x84c2fe85bf041e 0x269604780a09347 0x237a4d3c47107f5 0x1b5a08dc11b023a))) (q (q (w 0x12e420e49a98d72 0xfc425a841c9357 0xbb445383fc935b 0x147c2cf49af8ba6) (w 0x22541fd451f8b36 0x21144c249b190aa 0xa6c10149b38532 0x174c1fe428b8516)) (q (w 0x26de3ec8971136b 0x7dc12a81c304b9 0x26ee0c782d49373 0x26f62bb857911bd) (w 0x146a4dfc4711291 0x10408949c18b5a 0x45401482609387 0x12c442949c581ae)))) (q (q (q (w 0x12141e784e6938f 0x26a64d486a09393 0x1ee43e488730e91 0xb54122888c90e7) (w 0xf2c27249cb859e 0x273e24f8852939b 0x27461e584b909c9 0x46a4a8c06912a1)) (q (w 0x12c43b040898112 0x1aac34d411b9052 0x44c013810e8d37 0x274e06982648d57) (w 0x97a4eac22905a5 0x2f42ff89d78b7e 0x27661fb83fd08aa 0x175c2f889470d6d))) (q (q (w 0x1aca35bc5c90bb6 0x175c20a894790c2 0x1ada4edc4330626 0x277e21689dd88e2) (w 0x1042448c8910bad 0xf8c4f0c5d7128e 0x255c42a49e3885a 0x279e448885093cb)) (q (w 0x27a6013802904c9 0x175c48ac91507f5 0x270e02589c293d7 0x27b62e485cd103d) (w 0x756116804b03a9 0x19ba4f7c5670bf9 0x23e2337c4fb1342 0x27944e348f98456))))))) (q (q (q (q (q (q (w 0x149a4d0c0ed0962 0x83c13249e58086 0x23e24f8c29505aa 0xb5412f826504aa) (w 0x1a3435e85d693e7 0x251c2eb465b8cb6 0x27d606d8406928f 0x278a4fbc5cd13c5)) (q (w 0x170c12e49e38962 0x27ee2e1826093f3 0x139a4fec3eb13e9 0xf642ce438f871e) (w 0x188c00349ff8a82 0x280621589a08c47 0x149a501c4b5083d 0x281627785350baa))) (q (q (w 0x982503c08d0141 0x13ac28c4a09837e 0x10b449789a69417 0x982506c5cd07c6) (w 0x240804215842a 0xc4c3ed4a0f8016 0x284e26d81149423 0x104250ac4eb0a35)) (q (w 0x864301495792ae 0x101c17d81c2942f 0x14ec1b14a1984c2 0x22341694a1b87b2) (w 0x26a43064a1d830e 0x1a8635c86a0943f 0x172421683e3134d 0x288624084048d73)))) (q (q (q (w 0x288e14e828d0405 0x14824f3c5c913cd 0xf8c4d84a2589de 0x289e01584069363) (w 0x28a62db80d9022a 0x18d2515c313081d 0xca450d46358c96 0x28b607687609437)) (q (w 0x28be14a824505a9 0x17f2518c5bb0a15 0x97c4f985bf0aa6 0x20ea4f9c299059e) (w 0x402519c81105da 0x11c4cc4a3584ae 0x7560d481d49333 0xcda2c2c5550b09))) (q (q (w 0xb8c19a433785c6 0xcce1718332866b 0xc1a186c2e10619 0xb84184430785c2) (w 0x75e0d481d68613 0x70a2b9c5530ae5 0x69c0e041c3834e 0x7160d381c48383)) (q (w 0xc2a494c5551251 0x69c47c430b85c2 0x217e069885e91f3 0x158a2b2c54b0ac9) (w 0x16e412f45638a96 0xc6616d8318946f 0xc6a18ec2db0639 0x67c0d8431b85b6))))) (q (q (q (q (w 0x15f62a6857c8363 0x249a276c54f09d9 0x10a44c5454f80be 0x262e2e889a6924f) (w 0x24b24d1c2a31345 0x7fc4dc492d85c2 0x26e62e689e2934f 0x21b2438c37710e1)) (q (w 0x15344de486d8b9e 0x1e3108006937b 0x7ca012c6270049 0x191413b41f38c76) (w 0x9de32382768c43 0xd9a313c65d06cd 0x198c1b3463b8cbe 0xd9e33283668c8b))) (q (q (w 0x10fa323c67b087d 0x19f421f465d8cfe 0x197e34884ec887f 0x13b2331c69509d9) (w 0x1abc2d844ed8d26 0x188636986208b63 0x191a13bc6c904ed 0x1b242d846478d92)) (q (w 0x1976346865c8b63 0x7ca319c64b0c65 0x1b0431341f38d82 0x18ee361863a8c4f) (w 0x193a318c6b10c61 0x1ac432f464b8d62 0x1e34080068c9f 0x6a322c6810c89)))) (q (q (q (w 0xdc400d465f8ffa 0xb96172801a86e3 0x6a170c2e10035 0xb5c00d46658ee2) (w 0xb8e171801a85af 0x6a173c2e70035 0xddc00d436b86d6 0x19ee3d0801a86ef)) (q (w 0x6a33ec7f50035 0x1fa400d467f8fca 0x1a363e7801a8d03 0x6a348c8010035) (w 0x1fe400d46938fda 0x1abe387801a8d2b 0x6a358c7f10035 0x1bbc00d46c18f72))) (q (q (w 0x6e398801a8d87 0xdea00cc01906f5 0x3c1bd46c98eea 0x5600a837a801f) (w 0x197a1bdc7950d91 0x674332465f8f2a 0xb5e3b982d68ccb 0x198a173c1ad05cd)) (q (w 0x6942764663834a 0x193e0d2864e89db 0x19f233dc7650cf5 0x1de433f467d8f12) (w 0x1a063be86808cff 0x1a42346c76d0d19 0x1e0434946918f32 0x1a563c686948d27)))))) (q (q (q (q (q (w 0x1ac2357c7050d5d 0x1da436046b18f0a 0x1b0e37286c28d83 0x21c200dc7270035) (w 0x14c44ed46c986da 0xfbc17e82e48da7 0x1b9624084050816 0xf642a082fb06c9)) (q (w 0x85401481c28ddf 0xbfc1b2470f84c2 0xaa2398c54107b2 0x98428382550ad6) (w 0x150c0dc89fb04ca 0x7b410781c48ee3 0x1dd60e8853f0a9e 0x6e43c4c25704c1))) (q (q (w 0x1e862a383628f2b 0x10cc40147b987b2 0x172c40b47cf885a 0x6dc13047e58b9a) (w 0x1d6429987508fd3 0x205c29988028fdb 0x1fd621688548fe3 0x20ea3fcc42d1341)) (q (w 0x13723fec5c90b96 0xfbc17048018796 0x1f0a438c40b1126 0x14cc3e149db8b96) (w 0x14cc40849e38f76 0x2240ad4a399076 0x2260ad808b02ae 0x9720abc2e90811)))) (q (q (q (w 0x269c12a815b805e 0x268c1158203134f 0x28ee4f982d5059e 0x256e1f383e512b5) (w 0x261a51ec1af09f5 0xfe41fb80bd0b5a 0x22a442e89878ba6 0x17fc10988f2947f)) (q (w 0xa6451d42138c06 0xbc10c81c291e7 0x17fc2df825d04be 0x269c12f4a3b8c06) (w 0xab416549a784aa 0x2476250891c9483 0x258a521c5bd0845 0x258e2f284bf07e2))) (q (q (w 0x29161f980fb0175 0x291e066811f04ae 0x2474524c89f0999 0xfda525c4570942) (w 0x12842664a4d88ae 0xfea22bc457149f 0x1a0c454887910b2 0x17fa528c4cd0d0a)) (q (w 0x116c5274a538bce 0x293e10781c288b7 0xc2252ac395010d 0x12a43064a578066) (w 0x38416b4a598566 0x37c2024a5b819e 0x297e24588b894bb 0x3c00a80190d19))))) (q (q (q (q (w 0x1f403280a294c3 0x281e02c8a0680fb 0x67c0d284f70f0d 0x230607e88c094c7) (w 0x17b2143c649050d 0x130420f46498aa2 0xa0c2ef85f094cb 0x299e22084988bbf)) (q (w 0x29a616e82d907ed 0x152c31386a30ac9 0x1754192841c94d7 0x1554118895c94db) (w 0x152c3244a6f8352 0x157417886988c93 0x1a6e34d86ba94e3 0x1aee14c82970e81))) (q (q (w 0x1f32539c4eb09e9 0x29de3ff8a758c22 0x181a53cc56f1119 0x182a53dc5510a9a) (w 0xe2427a4a7d8bc6 0x2a06192852094ff 0x2972541c3db06bd 0xef41a54a5d87d6)) (q (w 0x2a1601982e08697 0x1332543c56f0385 0x1af43458a898952 0x2a361f588b09517) (w 0x26ce14c87991365 0x2a3e1f580df0811 0x2982542c1a71509 0xa0435b4a618fbe)))) (q (q (q (w 0xdfc1c186989523 0x2a562f186089527 0x2a5e20383910931 0x15f254cc01905c5) (w 0x192c33046a98d52 0xb4453c859e9537 0x134432b834c94f3 0x33c10a8a188caf)) (q (w 0x29e254ec88504ae 0x184412683db030a 0x29b61f58a6c94f3 0x107a54fc2b10c7d) (w 0xab41664aa1861e 0x2a9619283629547 0xe441844aa78a76 0x33c554c405080e))) (q (q (w 0x179c2fe4aab8016 0x2abe27985ec955b 0x1d82524ca4910a1 0x15bc2fe4ab18952) (w 0x219a559c20312ba 0x2ade2548ab58bb6 0xc2255cc0151509 0x101c1c88abb801e)) (q (w 0x12843224abd880a 0x168c27c4abf894e 0x29361f28a4c89f3 0x2142443c8870d05) (w 0xba432b4ac190f2 0x11841e184d28caf 0x91411f82028787 0x6ac0d3825c848b)))))))) (q (q (q (q (q (q (q (w 0x2b161e286f29587 0x1b1a393c2970e4d 0x992563ca3f0502 0xc9c54c4ac9852e) (w 0x33c1714a99863e 0x2b361f588849597 0x2b3e47b830d06c1 0x149c290823112cd)) (q (w 0x1641ed836295a3 0x2b4e45583f880b3 0x2b561b1802b06b5 0xfea56bc30d06b5) (w 0x97a455c4cd1156 0xf4c1ae415b82b6 0xb92032c06505f2 0x227c30342f987e6))) (q (q (w 0xa8412f43d3899a 0x2a1c12e489f81be 0x16cc2dc85fd02b6 0x2b6e53487e695b3) (w 0x215a56ec3930611 0x22a42e7855d05e2 0x173c563485790ca 0x17ce2ad85f2958f)) (q (w 0x2b7e34389130bad 0x10641994ae1899a 0x19ea20cc04d0762 0x60c07880f5138a) (w 0x12741b6849695c7 0x12762528746892f 0x1334572c68b0d79 0x2ba617d81c295cf)))) (q (q (q (w 0x2bae15980ed126d 0x13924c6c4371319 0x8cc04b4aed878e 0x27aa577c16902ce) (w 0x1e6a4f5c42d07c6 0x2bc63b287b111e6 0x44c064805d0cf5 0x9fc2fe4af3821e)) (q (w 0x8ac4d182030ace 0x1d943d8829905aa 0x184c578879b04ff 0x35c08a4af18f3a) (w 0x2bce5798af580d2 0x1e9c21684b11361 0x1ca433d847101f2 0x2f446980d30192))) (q (q (w 0x2bd457980e70b92 0x1fe43d249b18f36 0x2dc0798a9d0f4e 0x26c408a805d0cf6) (w 0x1ecc3cd8af515e6 0x2bc63a3876515e2 0x1eca57bc61313e5 0x2a743d28af70ff2)) (q (w 0x3cc3ce87a70f36 0x1a402e867b016e 0x1d1c3b2810f022a 0x2dc4d88746816f) (w 0x26c614c879a816f 0x1ecc3ce8613059e 0x19ea05bcaf1016e 0x2bd457980f101ea))))) (q (q (q (q (w 0x17ea05bc0b70f36 0x6543ce4af18c1e 0x175a05bc0b715ef 0x234c0874af98a62) (w 0x2bf6240840a95f7 0xb3a57fc5670bf5 0x1ec414c88f304fe 0x1e743cd86130eca)) (q (w 0xcc0e1427f95ee 0x2c0e21c85d69603 0x22a435c80f90f4d 0x35c35a87290cf6) (w 0x1e743cd85d7127a 0x10e413f87b30ba2 0x2ac05e80b70f46 0x1e6a582caf70226))) (q (q (w 0x2c1e506872901a6 0xa0414b89df0e51 0x261411f8a1c9613 0x1ec43cd8a2f1617) (w 0x1e7430a8af70eca 0x2c3e3fc8746961b 0x2c4613f87b3161a 0x1ec458889cb161d)) (q (w 0x2bdc13f87b30eca 0x452587c79d0c2a 0x161c2864b1195ee 0xb8c272802f0062) (w 0x149c291804d0832 0x234a589c0ab09de 0x2c4c2ea87a70ff2 0xb540ea8b0d0e8e)))) (q (q (q (w 0x1ecc05b876505a6 0x2bdc3ce861504fe 0x1e9c58788d2961b 0x1e8c29887ad0baa) (w 0x12c4b34b0f816e 0x2c3411f8b0f1626 0x1eb430a8af70eca 0x14b429987ab0a62)) (q (w 0x259e05b87a30f3a 0x1d1c5178b0b1395 0x1d943d889a10f36 0x44a585c7a70c2a) (w 0x259e57b8b1112ce 0x2bdc08a8b0511a5 0x2c1c3d9496792ce 0x2bdc08780bd04fe))) (q (q (w 0x2536140894c960b 0x19ec3cd8b0913d1 0x1ecc582803f01e2 0x2c164b3879d04fe) (w 0x1e8c5828a010e8d 0x280613f87b3016e 0x108c25c80430669 0x3dc45a4b058842)) (q (w 0x1ca411f828a916b 0xb4c14086b708e2 0xab43b287b1059e 0xb92583c43913ce) (w 0x43c35580b1007a 0x2c1a058c8b502da 0x3dc0584b078c2a 0xab43b282b30e8e)))))) (q (q (q (q (q (w 0x147407b8aa08163 0x1eb415982690e8e 0x2bdc30280b10baa 0x189a134c49f12ce) (w 0x158c3a386a3095a 0x82c17582ed1396 0x1adc2f6834d0502 0x138427284550776)) (q (w 0x1ebc3cf87b10c2a 0x1ad443285db0eca 0x10e42eb86bd12ea 0x18241d3849f0ba2) (w 0x1a7c43c8b0704d2 0x1e9c21c85d70d66 0x2bdc05b87a31402 0x17444b380530f3a))) (q (q (w 0x9a613f87b30bb6 0x754286859105a5 0x1d417486ab0052 0x148c1878043068e) (w 0xeec27780530a42 0x1b54140895e83ab 0x15d42c7860905aa 0x156c28643a78bb6)) (q (w 0x2194014802b0bda 0x754021865500ea 0x11541ee83a70a42 0x1e8c27084e50162) (w 0x175427786150bb6 0x5400780748163 0x27920eac3dd07aa 0x15a428643a78082)))) (q (q (q (w 0x1476014802b001e 0x64302c5690b3d 0x147403a867b049a 0x2c425a81d5074e) (w 0x18543d885d513a2 0x1eb43d58b0b09de 0x14b421c85310a66 0x2bdc05b87a304d2)) (q (w 0x1ecc2e889670f3a 0x2b8c3a340b184fe 0x2bdc4e3879b15f6 0x16e413f87b30162) (w 0x97c432894c83ab 0x1e6c46986d51126 0x1e942db85b903aa 0x1ecc2ed85c90162))) (q (q (w 0xcca0eac7a704fe 0x13bc5688419139a 0x14cc3d687ab0c2a 0x9a63d1852d0a62) (w 0x171433d802b13e9 0x271c3a38ae301e2 0x9a42eb86b310f2 0x2bdc3cd8afb007e)) (q (w 0x2c43d289670f3a 0x10cc13f87b30b92 0x75405b87a30f4e 0x3cc015867a816f) (w 0x1e6c57d89fd007e 0x1e944b38af7016e 0x9b428d40b18162 0x1a7c20784150b5a))))) (q (q (q (q (w 0x227420840b790c2 0x156c27a41d5899a 0x106624e87a684d3 0x104228ec0610229) (w 0x195643088791176 0x217a45dc05d05c9 0xfc4f4867b04ae 0x62c49e8297021e)) (q (w 0x1e6c3ce88d381a6 0x10841d8833492bf 0x3d4030867a92cf 0x5fc087811501e2) (w 0x5fc07a8112939b 0x3b40ea49e580aa 0x218443c8aea9403 0x2a8625284cd0d06))) (q (q (w 0x273406b80c90cf5 0x2b7c4c64ad193ca 0x1d1c56886e695c7 0x44a568c17502f2) (w 0x3b43fa4aeb81f2 0x141c14085f295ef 0x28240df85c304ca 0x1e8c29887ac8be7)) (q (w 0x43c0c087469413 0x17ca57dc0c90952 0x3cc20c45f381ae 0x604355441981e2) (w 0x12a457d87470cf6 0xa644a487b295f7 0x27a408849498502 0x3244704b0781ae)))) (q (q (q (w 0x2524583867b11c3 0x2bec4c6868510ca 0x2bee2e68ad108ca 0x1eb457b8a050f4d) (w 0x175c29985310f56 0x1a0c34388611226 0x1d1c1e284a909a6 0x10c0c086e70f46)) (q (w 0x43c02a805d0082 0x2c1e2e684370222 0x14c4584c5d50f59 0x2bcc02187a30846) (w 0xacc3a38181111e 0x175c1f083e30f4e 0x1a1c454891307f6 0x10dc4c68a510d0a))) (q (q (w 0x2bec58380bd0b9a 0x223a579c46515a2 0x18b420f87470086 0x2bec579849f0952) (w 0x18b41f181d495e7 0x21bc3d64afb8f4e 0x9cc0ad81c70a26 0x175c2ba85ab0a5a)) (q (w 0x244c4a48a590c16 0x1a1c315886510f2 0x263434786850d06 0x19ec3a384a90566) (w 0x2bec07c80f301ee 0x10dc2e68af301ce 0x2b443ce87a508ca 0x1ea43cd895f0e52))))))) (q (q (q (q (q (q (w 0xa643ce45138162 0x140c58045ab8f36 0x17142fe89f50432 0x16ac12f82650b7e) (w 0x140e3cd851301b6 0x140e28186110f39 0x16ae01985010385 0x1d1c0b880f5021d)) (q (w 0x2dc34484a509a6 0xc4c1a286530cb2 0x36c05887a9085e 0x224c22a89f505d2) (w 0x19ea05bc79b0a26 0x43c4e28115007e 0x17141f7825f0592 0x13fc0e1465381b6))) (q (q (w 0x13fe13082150b8e 0x149c25286d30f59 0x13402587a70e8e 0x1a2607380f901ea) (w 0x1b9c29883c5016d 0xe9c02a87a70f5a 0x1e8c34481110842 0x1ea42d581c305f6)) (q (w 0x1e6c4fa80db0162 0x140c3d985c90a26 0x1a0c43c89c6816f 0x1d1c21884a5099a) (w 0x44407c80f50f4e 0x2da1d3c30900ba 0x45205bc79b037a 0xb242d5c10f007e)))) (q (q (q (w 0x19ec1d380b704ca 0x36c27f85c304ae 0x1ecc394846b15a2 0x126422284410f52) (w 0x140c46989f50722 0x1e7432988930162 0x9921d3c79b0a26 0xac01981150592)) (q (w 0x1e7432989f5074e 0xe9e3cd851301b6 0x13fe43385a903a9 0x19ec07984190f4e) (w 0x45456880e7007e 0x234c1648729021e 0x172421d86170502 0x11540198a190f46))) (q (q (w 0x224c12f8261042a 0xe9c2db85b913ea 0x36c05887a90eca 0x140c3d9879b0a26) (w 0x14c4584862c874f 0x17242ed86b710ce 0x234c3948ad10876 0xcc50c87a30f3a)) (q (w 0x98410a84550502 0x16e44fa889304be 0x2c43d487650b6e 0x1ecc3cd851301b6) (w 0x234c39444198a06 0x219c0ba86538f3a 0x43a344c5db0952 0x134c316817101ee))))) (q (q (q (q (w 0x273437383c50996 0x1b3434586890e8e 0x36c14085db0be2 0x10ec28187b30b92) (w 0x2c43d4879b0a26 0xc2453380b69293 0x170c28180b10722 0x17144fa8a850066)) (q (w 0x1e74469825704ca 0x144c20c80db04be 0x97c2e288930f36 0x2de3cd851301b6) (w 0x2c43d4846b0ca5 0x10663cd85030f66 0x106419c8949016d 0x18d44368088816f))) (q (q (w 0x13340ea868f0b52 0xab43d384a50862 0x39c07c87470dce 0x5c40c08191059a) (w 0x27c410781110e52 0x70c02e88d3040a 0xbec542879d0f56 0x171412b89f5110a)) (q (w 0x1e7c3b1825f04ca 0x144c1d380db0f5e 0x1ecc05887a90f36 0x2dc3d184190a06) (w 0x1d1c2188688841f 0x44407c80f50f4e 0x221454e867b00ba 0x2c43d480db0eca)))) (q (q (q (w 0x1ecc3cd85130b92 0x2dc3d184190a06 0x2ba2107c20f0502 0x12740ea43a785fa) (w 0x45407380f502e2 0x75224ec05d0222 0x4440b880e70c5a 0x127433d8029138a)) (q (w 0xfac13087a70862 0x83c2e283e107de 0x36c20c80b70f46 0x2c43d4879b0a26) (w 0x98410a81c28163 0x70e46d85d6816f 0x83e34185a11145 0x141a20cc9c11091))) (q (q (w 0x25da24ec56b037a 0x13bc28345038ba6 0x194e1f584228c5b 0x13321d3c3a70815) (w 0x2c43834689854e 0x1ca61048a6a8dcf 0x9823a3c3eb0805 0x120430143a7874e)) (q (w 0x228e1ec859e90db 0xfe2469c9a90c11 0x139221ac43505da 0x9f447c48db87b2) (w 0x16c24a4c2d5059e 0xc4202495f8bb6 0x174453449778806 0x95c54249a988c6)))))) (q (q (q (q (q (w 0xb5a4e0c26504be 0x11c453449c5815a 0x3644e249cd8ba2 0x27c606b82d6938b) (w 0x1edc14c86110bfd 0x28663ff844708a2 0x6dc101812d05ad 0x250c0f88931039e)) (q (w 0x14bc3f187f700e6 0x9242eb852d0a66 0x26a445480b10d6a 0x1dcc3f988930fce) (w 0x111c50c85c90ff6 0x1e52096c7b7089e 0x14b42f982d7015a 0x2c435a86cd0bae))) (q (q (w 0x26a423188a90cd6 0x5d40ea4a678b92 0x2b460768a9d894a 0x299c574c8930fcd) (w 0x113c2238a19025a 0x10dc574412d8f6e 0x111c22787b7025a 0x1e7c48587f2825b)) (q (w 0xd1c296853300a6 0xd1e16c82db068a 0x654223844d09c1 0x4b609687ef0c2a) (w 0x1c32485c3d909b9 0x14cc27a412d825a 0x156c2b387f30b96 0x1f8a50cc2df05b2)))) (q (q (q (w 0xb6c4404a678a66 0x4b43e6488185ba 0x2ba61908520825b 0x4c2579c1b904c9) (w 0x137a57dc18d0306 0x2a02580c4b9078e 0x22545344b078baa 0x22562e6842d1102)) (q (w 0x2c2600c800f05ad 0x22543a64b0b8796 0x1b43cf4b0d8fd6 0xf1437681910216) (w 0xa5c09a4b0f868e 0x1a6c27d4b1184f6 0x9940db879e8d37 0x2c4e4e282d71622))) (q (q (w 0x4cc58ac181021d 0x2e412f885f04f6 0x2e64e28b130166 0x27160c581810261) (w 0x180a589c5d50845 0x9244a24b17853e 0x45405989c49633 0x1cc0884b1b8222)) (q (w 0x2c6e0398b1a963b 0x1cbc21b846515b5 0x1f9c0ca818b0fde 0x22c62ea88b0963f) (w 0x2c2a590cb1b0fc5 0x2b44f84b0b87aa 0x25264a4826493e3 0x2c42590c4391641))))) (q (q (q (q (w 0x299a591caf30f2a 0x604085892f00e6 0x1cbc09980b3139a 0x2c8413d82971622) (w 0x175a4e6cb230fe6 0x2c6c3f185330d36 0xb644e68265035e 0x2e43f38b2105be)) (q (w 0x1a6e4f88b230fe6 0x99412b81b705ad 0x1ffc14c89cd84be 0x2c43db89f10d36) (w 0x1eda34dc7cd025a 0x1a6c2e687e70172 0x101a05cc12d0f9a 0xfac3f5412d85f6))) (q (q (w 0x27c650c87e28d37 0x15b450ccad515ad 0x1c32533c8a307b2 0xec421140b98172) (w 0x6540874ad78842 0xb5411589189623 0x24663fd8773059e 0x2c8616e82db0825)) (q (w 0x108421183b10985 0x5fc036810a9647 0x10141c88406964b 0x2a5e54b8404964f) (w 0x2c2a4afc95f0ce1 0x1342104b0b8ff6 0xcb420f4b29883a 0x54596c0fd1657)))) (q (q (q (w 0x4424484850262 0x2cc62b38506965f 0x52599c04b0845 0x139c22683ab07aa) (w 0x3d40b64b3589c2 0x7ba59bc01115f6 0x99c2d84b3980b6 0x29dc2e485db10a2)) (q (w 0x255433886770db2 0xb7c16e82db0946 0x22843f342678862 0x2cf6254874c9677) (w 0x297a59fc4c10029 0x114409a4b4187d6 0x3544cb44518bce 0x44a5a1c3eb132f))) (q (q (w 0x17420f844d138a 0x4c25a2c7e3064e 0x2d0420f844d167e 0x271259fc011064e) (w 0x36c449810f088e 0x223416549c587d6 0xa040c08931168f 0x175c2f8874d0a5a)) (q (w 0x1b3402d824910c6 0x19ac3cf88790d6a 0x26a423186671152 0x176c3db89c50fce) (w 0x1f3453a87ff0b92 0x3e400887fb0ee6 0x123c59f4b498fd6 0x444e288930c2e))))))))) (q (q (q (q (q (q (q (q (w 0x1f9c3db83eb01f2 0x2d2421d84370fc6 0x1c343f584c70ff6 0x1eda133c0b904ce) (w 0x271607c8011138a 0x6e43fb852f0fe5 0x9240f781f103a2 0x14b43cf87b700b6)) (q (w 0x27c43014b3f8bae 0x1cbc086829f00ba 0x115423280bd0ffe 0x29a41fe8b1f1352) (w 0x2cfc35a88a910ba 0xb744e287e70b9a 0x2d124d4c0f905b2 0x3e400889a90876))) (q (q (w 0x26a613380b90f9a 0x1f344e2c05b111d 0x144e1fa80f50a26 0x1cbc14f89d90f6d) (w 0x119445487cd0ffe 0x220444a867108c6 0xb6416e85130e9a 0x144e3f585cd0862)) (q (w 0x113e22784470809 0x16c0c080db0215 0x3d43cf87cd0f6e 0x113c58d48958fce) (w 0x1bb40c880a093e3 0x1141dd83c50492 0x27c43f18b0f068e 0x1b9c3db805b01b6)))) (q (q (q (w 0x220433a86590f9a 0x144c3f388950e9a 0x2e44d487eb0862 0xa6457940a184ce) (w 0x17242e587ff0fe6 0x286050870c84cf 0x1f3430988eb0f6d 0x114405087ef0902)) (q (w 0x13821a3c0b90022 0x2cda228c1950c26 0x4d400a827d0126 0x1d342288447090a) (w 0x199c24f88611102 0x1fec16d83fd1142 0x1c3400882d905ba 0x2522049c5cd085a))) (q (q (w 0x24c05e87b70532 0x1c343fd8613032a 0xd1c3f787e70f9a 0xb3a049c0a10172) (w 0xa7c301891904fa 0x63424487cd0c26 0x24e05087ef0126 0x1c321a3c6130f99)) (q (w 0x12ec09840938126 0x16f45944131889a 0x183c59a45138b66 0xe3e1c786028cb3) (w 0x54244827b068e 0x12e40988afb026e 0x443fd844d0976 0x2bec59786588263))))) (q (q (q (q (w 0x1f3209bc0110ff6 0x4c409b844708a2 0x2e404987eb0e1a 0x2302049c0a10fde) (w 0x36c59d41318976 0x16c3cf4137817a 0x10cc57587ea868f 0x1faa226c347032a)) (q (w 0x196607380f91642 0x1f9c33ac0db0f6d 0x2f433888a907fa 0x113408981150cb2) (w 0x172416c82dd068e 0x19d408a4347832a 0xd1c3f1805d032a 0x17449e87b6889b))) (q (q (w 0x2c3233ac3470fc6 0x11c408980f901ea 0x11343f386750e5e 0x6541a387e300ba) (w 0xf3c17b835c868f 0x1f341a3870c889b 0x2843f780930ffe 0x9242cf40938172)) (q (w 0x2e614c88ca8143 0x184c0ca827f0f6e 0x1c340ca87cc84ff 0x19d600a8b0a868f) (w 0x1d3444987f90fcd 0x12d425b84490fd6 0x13841ea83cb0cea 0x102a33ac7fb09ce)))) (q (q (q (w 0x1f32440c0db05f6 0xc9c1b148958c2a 0x2ea450c2d700ba 0x3cc064825707e6) (w 0x109448b80149233 0x252629785d6922f 0x1ffa4d4c3ef0809 0x1c3413f81950cea)) (q (w 0x2c2213fc8950f9a 0xe5c1db8675802a 0x11043fd859f0b3a 0x29a62a1879e912b) (w 0x8f40f4822d05a5 0x6e4465898515f7 0x1fec3b986150f3e 0x2ab2584ca69068e))) (q (q (w 0x22542724aad8ace 0x2c2658487cc912b 0x1ffc4bd852d0d6d 0xa0414c8985046a) (w 0x9244658a2f05a6 0x18543cf87fb0ee6 0x11541a38b090f9a 0x1fec33a4b0984fe)) (q (w 0x45403383088ceb 0x1fac06d89fd08fe 0x10e4219870d0fce 0x92444a4b0b8fc6) (w 0xf642a387cd0c2a 0x2c243cf83471616 0x3e4595434784fe 0xb5c585c4b9112b)))))) (q (q (q (q (q (w 0x27f448c8675060a 0x1f9c3f5847308fe 0x19d621c84330e1a 0x1c341f7806905c9) (w 0xd6c0218a5b025a 0xf643b986ef05f6 0x1a439846ef8a82 0x1c343f589191142)) (q (w 0x150437787e7085a 0xd1c33a87e307b2 0x9fe049827f1612 0x3e4193844d122d) (w 0xfbc096434780ba 0x19d62778508889b 0x23aa377c4b51241 0x26c57747318c26))) (q (q (w 0x59c086803d075e 0x175419285289143 0x9fe13f87b6922f 0x1c3a490c3f31161) (w 0x1fc0514a5b80e6 0xbec1ad407f87ae 0x2c2618f83c90a82 0x1962586c5830b2d)) (q (w 0x7bc088852d128e 0x16c1018239039a 0x9944e682550366 0x36c14c825f04ce) (w 0x1dcc3cf87cd0f6e 0x273232cc70d0ff6 0x36c14c811101f2 0x2c43e687b700e6)))) (q (q (q (w 0xeac1ae40b18e1a 0x3e407982d6928f 0x1f8c05887ea961f 0x1fbc32c843b0862) (w 0xfbc31240b184fe 0x16c03382d68cb3 0x1c3446c87b69637 0x196458d48d981ce)) (q (w 0x1e7c04980e711b2 0x196638687b701b6 0x1a0c0ba84a50999 0x3c439788610e9a) (w 0x189442f84311642 0x24641f782570fd6 0x36c13f87ef0126 0x14b433746258e1a))) (q (q (w 0x1fac0f784311642 0xb5c3f98239039a 0x6dc0dc8985161e 0x1dcc130825f035e) (w 0x1fbc16f82d90ff6 0x19be3868b1b04fe 0xb74218895f1641 0x172413f87ef05be)) (q (w 0xcd420e424f849e 0x2c9c24c83730882 0x26140e785c50e9b 0x270456682c503ce) (w 0x2c3c08a893d150a 0x93c3f589fd01f2 0x1fec3b9866f0b72 0x2c43ff85c904fe))))) (q (q (q (q (w 0x19643128b1b01b6 0x1e7c22a87cd0f6e 0x189458d81110e1a 0x1f343db80db0cb2) (w 0x2c622a870d0f3e 0x5c40c08b3d0999 0x22a43e686850e1a 0xb6416e845507ee)) (q (w 0x2c43f384370b9a 0x44a127c27f0fde 0x1dcc4f980d7161e 0x1fac48c8b1b0f9a) (w 0x199c43082db12aa 0xfdc3cf80930f6e 0x173416c82dd08aa 0x1fbc05887e7086e))) (q (q (w 0x29d4127870d04fe 0x223404c8994849f 0x250c16583db039e 0x1b43f187f7167e) (w 0x14cc2978373049a 0x85c3f984930106 0x52c1328af30732 0x62c14b884f01a6)) (q (w 0x1f343db824f092e 0x22a435a85d70f3e 0x1f9c2e6843707ee 0x1fec3b984550162) (w 0x1fbc04982d905ba 0x53a058c70d04fe 0x7b2127c18b01a6 0x1ad459f462583a2)))) (q (q (q (w 0xb5c21b83f71152 0x36c06480d70fce 0x1ffc2e482d905ba 0x1966386827f0fde) (w 0x1fdc124854f1399 0x1fcc299852f0fc6 0x1cbc235865915e6 0x9fc3f78093049e)) (q (w 0x19be38687ff0162 0x6e40f887951635 0x1cc0e7894291b3 0x14cc29787e30fee) (w 0x11ac32c88d90fe6 0x261414b82390e5e 0x1fbc3fd87730cde 0x1c3429687ff04fe))) (q (q (w 0x236232cc79f0f9a 0xf14376879f0496 0x1af45348975068a 0x22043f1843b0bae) (w 0x1c3416c82db01b6 0x9fc3f785c90162 0x118c49783f68cdf 0x172416c82dd086e)) (q (w 0x224a376c27f0fde 0x36c05882610b8a 0x217427d81af0e1a 0x1fcc16c82df0d6a) (w 0x1f9c2e485d70cde 0x19be3ff86590dda 0x19bc218869b1125 0x1fbc32c86ed0fce))))))) (q (q (q (q (q (q (w 0x1ffc058870d04fe 0xb6c09b46598f6e 0x1edc251870d05b2 0x273209bc27f0fde) (w 0x1acc09b8267167e 0x1edc14c895510c2 0xb7416d879f0f9a 0x1fbc21886590e1a)) (q (w 0x36c476413784fe 0x273414c87cc84cf 0x1e7c58d811101f2 0x1edc32c80931232) (w 0xb6e38681370fd6 0x24c152824f0f99 0x1edc32c80b10e1a 0x19be29985d6849f))) (q (q (w 0x119456d88a90d6a 0x10dc2e5824f0e5e 0x1fac3db82670fce 0x1fbc38680b1026e) (w 0x14b42eb469b84fe 0x35c16b8327159e 0x2c6c34d87e305b6 0x2b6c45486b50f3e)) (q (w 0x10dc127872f08ca 0x1edc48c82670fce 0x1fbc04987f30b96 0x1fac058870d04fe) (w 0x23743db4093826e 0x17ac05887cd14ee 0x24e32c80930ace 0x1082058c2fb0e8d)))) (q (q (q (w 0x1704282413787e2 0x9fe0648794849f 0x113216bc3d906c9 0x17408942db8196) (w 0x19662e68b02889b 0x130a34dc60f11ad 0x1cc1b246ed8882 0x1cbe24084028e1b)) (q (w 0x4423b9c0db04c1 0x130a3cfc02b0062 0x32413047cd86da 0x1cc08947e38372) (w 0x1fae52d81108fcf 0xd6c56a83930619 0x32406b86808fdf 0x108419882f88fe7))) (q (q (w 0x97217cc5d5083e 0x231a3fbc1b904aa 0x8f40f747fb8472 0x100418647ff839e) (w 0x175454648c78062 0xabc15888de91b3 0x118c2ed886a91bb 0xcc0e0492f8ba2)) (q (w 0x2556152872c8383 0x257e0f8822903d9 0xf4a4e6c95d04b6 0x180a52dc4630bb6) (w 0x1b1a534c29f0c22 0x6435746c788c6 0x29d638f800f002a 0x1bbe23a83f10ddd))))) (q (q (q (q (w 0x29de1e383cf0029 0x79a546c2790405 0x101a56dc02f004e 0x5dc2684b038196) (w 0x11fc45c4b0f878a 0x2c7e12b86649637 0x16c03387950cc9 0x2cae4fa877a9643)) (q (w 0x67c27d82e905da 0x115435b4b2f834a 0x36c12f82810812 0x1fa607087e8966b) (w 0x67c59bc2ed09f5 0x35c3324b3b834a 0xf642cc4b3d8192 0x22de45b8410967f))) (q (q (w 0x176c53185670f2d 0x99a5a2c55b0b42 0x159c3164b498902 0x14c43c3878b0372) (w 0x9825a5c52d0a66 0x6544654b4d8b8a 0x2d3e3b1876b0532 0x27ec4fc80731399)) (q (w 0x159c5a585070eee 0x27360dc8791033a 0x2d3e5a786130ed5 0x1c0a5a5cb4b0ec5) (w 0x6041674b4f969e 0xb3c4d1888c96a3 0x1e440ce818105aa 0xfac09649a38532)))) (q (q (q (w 0x14bc4e6878696a7 0x3cc33249cd8a5a 0x23645aacacd01f2 0x1dfc381877b0eee) (w 0x236621884370876 0x2cf4101825504bd 0x1cc2a787ff1262 0x14f41248791033a)) (q (w 0x2c3c10785d696af 0x12a45ab87771696 0xb343a186e3055a 0x232c12489a30322) (w 0x1dac38187630532 0x83e5a7878311b2 0x182c2ec8b450bf9 0x268c3a184a90566))) (q (q (w 0x21745a787830532 0x268e35988790d6a 0x2d163b58b4b0e06 0x1ddc3818b570ec5) (w 0x83c3b58299168a 0x83c4e6878a841f 0x2c72107c7630e06 0x10ec3bd877701b6)) (q (w 0x27363b18703086e 0x1dec3c380db15e5 0x1d8c38185cd0b96 0x1dec5aa8776968b) (w 0x10dc21d89cd0efe 0x2d144e6c5d70862 0x1e0c381820f1346 0x83e3b58299169e)))))) (q (q (q (q (q (w 0x99412f81b312c9 0x2a024b2c791033a 0xe1c1a249a389de 0x2a0632a8682870f) (w 0x83e10786110ed5 0xc1a50fca1f0a31 0xf8c2d84b458726 0x2d2e0d281a30ba2)) (q (w 0x2d3e2ed84a30c0d 0x45407980670cc9 0x79a5aac195021e 0x9944c282c5039e) (w 0x199403381b7022a 0x1dac3c8819d01e6 0x1e1a5acc331167a 0x95c4ac87e30a66))) (q (q (w 0x19c3718665078a 0x127c0b8819100a6 0x1e0c210810f0222 0x1b8e3b58b3d16aa) (w 0x14cc56386b50cb1 0x2d6437147e385da 0x17545aa878311b2 0xc943bb830f0ed6)) (q (w 0x1b8e3b18331167a 0x141c2848569060d 0x14e427781b90be6 0x1dec59d84630f0e) (w 0xce410787970b92 0x17ce35a886510ba 0x12643c3829715e5 0x99c5938b2f0882)))) (q (q (q (w 0x1e5c2e485f301b6 0x21743b1876b041e 0x1b8c20e84c70d6a 0x273c3a145f38baa) (w 0x83c3cb88b5083a 0x22d42f98782916b 0x1acc43c86e30baa 0x36c07c8b548be7)) (q (w 0x10ec3bd84230f06 0x17242f985d70cb2 0x1d8c3b5820f0f2e 0x2c822f9c5d50dc6) (w 0x7c40e888b5967a 0x1e1c1248a050372 0x1d8c2f9852d0a66 0x26322f9c6e30ed6))) (q (q (w 0x654392878311ea 0x2bd449e877b02e2 0x1d0c3328069159a 0x3dc07c80f3093e) (w 0x17cc3bb88b1083a 0x175410787970dc6 0xedc00a45f38ed6 0x3e402e841f11ee)) (q (w 0x8c44c2825f167a 0x1e440ce85210a4e 0x17042e2876b0baa 0x148619285f307e2) (w 0x1486290853f0ec5 0x2f413081b90ec5 0x196435a88a91316 0x11c421c87e30f0e))))) (q (q (q (q (w 0x1e5c3b5885f0e4a 0x74459e46e3841e 0x9240dc81e904c2 0x1e1c371852d0ec6) (w 0x14843bb84390fc6 0x217c3bd872508e2 0x17cc2e283e107d6 0x14863b5820f0f2e)) (q (w 0x17ce4c287f70405 0x7a428381cf0ad6 0x1d8c12484ef0372 0x67429685330f0e) (w 0x17ca371c76b0f22 0x9242b581e9039e 0x141c3b58791033a 0x17ce29c84ef0372))) (q (q (w 0x261412e89e9163d 0x7a40f881d1039e 0x1d0e3b58791033a 0x266a290c5210e05) (w 0x1dec381819501b6 0x1dac218842d0f06 0x2d5c3ff898491b3 0x1dac3c8819d00e6)) (q (w 0xfbc59a48f58a7a 0x1dec35c872492b3 0x1e5c05e80db01a6 0x26144b246b9841e) (w 0x1d8c3b58791033a 0x21bc4ac86648e4b 0x1c940e785811672 0x1dec1748743036e)))) (q (q (q (w 0x6940cf8b3b09f6 0x1c0c10787970b92 0x1b8c290877f0866 0x1e1c29e876b0492) (w 0x217435c87630be6 0x1b8c2eb86b51152 0x83c3cb85c90866 0x148638185210efe)) (q (w 0x1c0a2f9c181168d 0x1d8c290877711ea 0x199614487f68a43 0x7c4381805b1169) (w 0x6e433287fb0a86 0x1d8c3b58791033a 0x1e5c2e489cc833b 0x6743c3852f041e))) (q (q (w 0x1ae638185210f16 0x1d8c46c84330eed 0x6743c3852f0bae 0x1e5c2e485210f16) (w 0x3e459e46e3841e 0x1e0c0ca8113022a 0x1dfc381876b0d72 0x2cf45aa47258dc6)) (q (w 0x1b8c3bf872500b6 0x1c0c3b186b90f06 0xf942d846b98ed6 0xc64326863b0bba) (w 0x10344fe877b05da 0x1e3c3b780050346 0xba4531855d0e06 0x67c35a885d09f6)))))))) (q (q (q (q (q (q (q (w 0xe9410787970b92 0x1acc34f851b0a32 0x1e1c29781a50d72 0x684290878b033a) (w 0x83c2ed8796800b 0x2d2c1f08b2a8343 0x143bf81a10b62 0x1ad442e84fb05d2)) (q (w 0x1e1c29787030d72 0x1724290878b033a 0x67c0d1820f0f2e 0x14f40f74005834a) (w 0x143b3419d8492 0x7441948526800b 0x68625184ca833f 0x139a0d1c23b1349))) (q (q (w 0x19c08a41a58756 0x8ee0798920841f 0x146e2b683d50b3d 0x13921c7c485071d) (w 0x23f20c9c19307ba 0xb7c2764521853e 0x193616f864e89db 0x231a16fc2df0cc5)) (q (w 0x36c3f9464f8722 0x148630885208cc7 0x282a35cc52f1429 0x14f43ff46e38a5e) (w 0x1b2623c86c88e07 0x1dd2392c46d10ad 0x36c43847438012 0x1a662e986988ec7)))) (q (q (q (w 0x2a4a3b3c5d114e1 0x1724570476b8ba6 0xe9e10a83a68edf 0x1f8a3bac60f14cd) (w 0x16d429447778872 0xfbc55545258a4a 0x1d0e02f87428a53 0x1daa3b3c46d0ecd)) (q (w 0x17344f5476b8702 0xd840188ace8ef7 0x1e0e00c8ab88eff 0x9d431e89bd0c99) (w 0x2144303820b044e 0x191c36c86490bda 0x19c433b88650b62 0x94c07480a910aa))) (q (q (w 0x141f185d10126 0x89c13a863c8153 0x17b442886070416 0x19dc43286d90c92) (w 0xc5407784130ce2 0x24c31786310c32 0x9d454f4631800a 0x19242f688510416)) (q (w 0x19c433b88650db2 0x82c31e464d800a 0x1b543628a7b0bda 0x9d415885b10d5a) (w 0x197231ec00504de 0x19241b380c3027e 0x182c36a86d910ca 0xc4418982df0c7a))))) (q (q (q (q (w 0x1c311864d081e 0x18c404980ef0c3a 0x1a8c2b1413f800a 0x82c13a82b103e6) (w 0x1b6432485ed10a2 0x2154338867710ca 0xf8c2e880a9027e 0xbac17782ed0856)) (q (w 0xb7c35640a9800a 0xc4c074826f0c46 0x103c2088851062a 0x14049886110f2) (w 0x17c405483fa827f 0xbbc09f86c50cce 0xf8c21585d105da 0x82c32086a88153))) (q (q (w 0xc4418982750562 0x181c53d85ed0be2 0x21e4366840f10a2 0xfdc333866b10c2) (w 0xf8c21585d10152 0x11f447840a9800a 0xe4c301413f8bca 0xcc280830885bf)) (q (w 0x10ae06d89f5164e 0xa4387805b05c9 0x55a280c1a70b8a 0x2184207834507c2) (w 0x55e35e89750d66 0x158e2b782a30c05 0x168c21c89150cb1 0xec447f45a38b5a)))) (q (q (q (w 0x134a318c4230842 0x39231ec5d715ca 0x104a324c0110012 0x384565464d8626) (w 0x4d2387c4050cbb 0x4d60b6816f02f6 0x22a4236898107ed 0x18bc061478790ca)) (q (w 0x147230cc0050c32 0x324087451d81ae 0x65408a478b81e6 0x26140e7874c8f1f) (w 0xb141bc8a0f03ce 0x25dc0888a970302 0x19c004800d022a 0x99414b82990b72))) (q (q (w 0x171444280db036e 0xf1431e474d8fd2 0x1264204479188d6 0xdae1b5837705c2) (w 0x14060d380db0a02 0x172c4118a010eb1 0x1a1c48985d70b4a 0xacc49b4797899a)) (q (w 0x21e43f1c0ed0962 0x279a3ffc8610fe7 0x79a42bc4b10566 0x3c4358486f839a) (w 0x14a245ac0f510e3 0x16ac4cd86b104fe 0x172443e48c781b6 0x27c441989191042)))))) (q (q (q (q (q (w 0x14a422a82810532 0x95c13f876304be 0x1d5c3c280db0022 0x1d8e3a688c70302) (w 0x171449d89430855 0x12c418825f04ca 0x444463818101f2 0x1d8c35880db00b6)) (q (w 0x250c403487d8e9a 0x7bc29688570866 0x21f414c82c51066 0x12c46381810eae) (w 0x16c08880f91042 0x1d343b186b101b6 0x7bc59c85008ec7 0x6e414b82990e9a))) (q (q (w 0xb140ef81148a03 0x1404039852890fb 0x36c43e81b903de 0x80c118897a8a03) (w 0x1fec437820290fb 0x2a5c1b5837900b6 0xa5c0d585c504ae 0x98414a82990512)) (q (w 0x21be3a680db04ca 0x21f21b5c2e506d5 0xdac1f78a9706f2 0x1d3414c82890592) (w 0x7640d981b9034e 0x12c08a893d03ba 0x36c43781db0222 0x27044fe8a3483bb)))) (q (q (q (w 0x60402581dd04be 0x36c0ed81150222 0x16c4a141db90de 0x2c9c20382e10612) (w 0x36c12f85c504ae 0x21bc0dc81a70e9a 0x10c44f041dd83b6 0x11ac21d876e90fb)) (q (w 0x21f439b8829100a 0x250c21583e112fa 0x1ff414b876301f2 0x5c429681b90532) (w 0x44407381150302 0x76c0ee850103c6 0x14a2215c0db10de 0x78c215836b1286))) (q (q (w 0x77414c82970a02 0x21bc0d381b903b6 0x1c8a0edc0db0e9a 0x1b7a0eec6e102f2) (w 0x7760ee817502ee 0x21520d2c1a509c1 0x118c21484cb113a 0xf5424384e286d7)) (q (w 0x8cc10d8a8c8857 0x5a4466814d029e 0x33c3ca8528829b 0x12c027841e89c7) (w 0xfc021841e8a03 0x175419289ac8dbf 0x1946328831a8e9b 0x13323b1c7e70dcd))))) (q (q (q (q (w 0x26f23fec4d10702 0x144ad486f800a 0x188e002862290fb 0x1a30ec0050c39) (w 0x1431f4007800a 0x22600280888c7f 0x7ca320c0050c81 0x1446f41f3800a)) (q (w 0x1600288dc913b 0xb8a463c5371345 0xf1437e48cd81b2 0x16c08948d99022) (w 0x237e311836691bb 0x9744f482570d5d 0x23d614589ba91e3 0xb7a47ec1750e01))) (q (q (w 0x179424a42df8722 0x7a247fc5fd0c06 0x103a48ac1ef0052 0x65427349218866) (w 0x190e0d486429277 0x1b7c45249598a4a 0x107a4adc0f90a02 0x24824b2c2f9066a)) (q (w 0x149a490c4af0622 0x26062ea81d10662 0x21230cc0a70c31 0x10e440949a3843e) (w 0x4523e7c7cf100a 0x2696183802b0062 0x26ee17e80d90815 0x27d24dec0430665)))) (q (q (q (w 0x16ac12f89c10b8a 0x192c18d49cd81b6 0x283439f431b8cc2 0xaf24e7c0bd01a6) (w 0x15642fe49e181ee 0x22fc3d849eb8aa6 0x27c610081fd0a5e 0x273e06d89cf1039)) (q (w 0x2a62ed84a30151 0x280608980ab0229 0x182442884ad10dd 0x2856232863c895b) (w 0x280408980f90cbd 0x298e065865e946b 0x7f442289b313d5 0x299e12487b093d7))) (q (q (w 0xc1a328c6230ca1 0x3440854a718062 0x32406b865e94f7 0x1340248134951b) (w 0x6043af40498022 0xa044df89b2826b 0x184c24a8600937f 0xdbc2ac884513d6)) (q (w 0x20e22acc55306f2 0x32c0884a9385da 0x31c1714a9f81e6 0x6260c4810d01a2) (w 0x7f441c88bf0a0d 0x22fe2ab85530402 0x25da555c3eb0e5d 0x298a55cc48107d6))))))) (q (q (q (q (q (q (w 0x82c27b4a6381b2 0x6dc0f64207840e 0x1bc1b144f780ce 0x10661898418958f) (w 0x972565c0f7083d 0x299c3ef4ae58b72 0x2c7e0278b3294cf 0x1066430869f0831)) (q (w 0x1332590c04f0669 0x21ba595c4630852 0x15451a4b2f88b2 0x6443c5851d0cbe) (w 0x28d614b873e8a3b 0x1d7a599c0d5021d 0x22fc3d84b358952 0x2cf623187769677))) (q (q (w 0x2d1e25385770c0d 0x27aa351c1f30d45 0x1e1a4f5c8450c26 0x273c38f478787c6) (w 0x273c588871e939f 0x102e015840a9697 0x43c089805b1519 0x19c3c74b558e3e)) (q (w 0x3c407a865f16af 0x21e44e3875f1696 0x203c21985d70d66 0x1c7c0ca89cf1336) (w 0x197a4e3c9eb0b92 0x1e2c07c8a8d041e 0x6544e3882716aa 0x1f24373871f0fbe)))) (q (q (q (w 0x14cc59d49c79062 0x155459f49cf8a5a 0x14b44188a670aa6 0x271c4e7880f138e) (w 0x34c08748318f92 0x27ae3088844938f 0x1f7c4fb81db1039 0x1c7c13587b11677)) (q (w 0x2cfe41884a3098e 0x34c5a5c0e7021d 0x26cc40e855913ee 0x1ec43ef81db0302) (w 0x7f43e48b3f13ce 0x128c21884c70e3e 0x2cec3e445599062 0x15643af80ed0f62))) (q (q (w 0x20c4263871f0946 0x2cee0338a7a8ab3 0x89611282270a31 0xb2a59fc0d90221) (w 0x299c0b88179146a 0x118c4f54a359062 0xeec133881d0b36 0x28d426684d108aa)) (q (w 0x1c7c53385530aaa 0x147437d49eb9062 0x175c35e868b13d6 0x76c40e85cd086e) (w 0x209c41884c70f62 0x147638f87df0ab2 0x1cfa4f5c1791319 0x1c7c0b8818b131a))))) (q (q (q (q (w 0x2a4c1a64a359062 0x1bec32f83c504fe 0x14c033806d00b6 0x1bee41884370e3e) (w 0x76c40e8a3516a9 0x278438f8831098e 0x10dc2eb86bd0d16 0x1ec40ed881d0b9a)) (q (w 0x1c7c10081fd0a3a 0x15644138831098e 0x1c7a28ec7c90fbe 0x2c7419a49e194c6) (w 0x62c59949e193c2 0x229e17688a6946b 0x26fc3af81810595 0x20c453381fd0952))) (q (q (w 0x298e38f85cd0a3a 0x2a4e28e8b351061 0x34c085865b0df5 0x203c41884370b9a) (w 0x1ec43ef818b0fce 0x1ec237dc7c90e3e 0x60415e4b3396aa 0x1c7c10081fd1666)) (q (w 0x175c35a886514c6 0x1cfc41884370b9a 0x1bee3e487df0df6 0x1cfe38f837513c1) (w 0x16c024888f0575 0x1754254875f0e7e 0x20741f5841f0842 0x8040fe87b10df6)))) (q (q (q (w 0x209c418871f06f2 0x12628e849f0ab2 0x209c02480f71525 0x203a024c71f0ab2) (w 0x1c7c4e780d3163a 0x1fe409a42018092 0x18445468845021e 0x14bc41f85970a9e)) (q (w 0x15544e788bf101e 0x1242968a670aa6 0x1f7c38f88270f62 0xf7c2cc41358f92) (w 0x1f2215dc06d00e6 0x75a100c7b10402 0x7c441f89f10c92 0x1cc5838b1d03de))) (q (q (w 0x299c2ab81fd0aaa 0x1c7c3d880490a5a 0x203c4e787c886f3 0x12409a820106f2) (w 0xdac422413587ea 0x1d7c1dd8611094a 0x197c07885990b2e 0x20c42a98555036e)) (q (w 0x7bc02581f101ce 0x299c3d8871f0fbe 0x1f2409a80490a5a 0xdbc2aa87b10576) (w 0x1c7c533855306ea 0x1242968831098e 0x20e4299880e8403 0x7c40eb81bb160e)))))) (q (q (q (w 0x1ec432f8067122a 0x80441380f901e6 0x155c0fe8555026a 0x124296871f14ce) (w 0x1f7c0ed87c88093 0x1ec441884c70e3e 0x1862024c049103a 0x29fc1fb41358076)) (q (w 0xe9445941fd85e2 0xaee14c89548403 0x12bc2ed878706cd 0xf641ad436b8956) (w 0x15042cf436f8a76 0xc4446f43758ace 0x184c16a437985de 0x25b4167451d8532))) (q (q (w 0x11bc46f45538bfe 0xd9a2aac0c108be 0x65428e455785d6 0x152c4b788428a3b) (w 0x197e1578a7c8ab3 0x182a028c08d00a1 0x13b237dc5e304ea 0x13b618883130c8a)) (q (w 0x4d22abc55707ed 0x21841fb840f0046 0x27dc35a86b31152 0x10b41f185cd0bae) (w 0x1358126 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32039854985043497655459884),(3,1823994134176776196),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(18,124521868339641412000743429),(36,235),(40,59847953106111429574983815),(44,1044945627757289607),(49,8560081976655388745861),(50,923348437818286213),(62,62871559003799854209179781),(63,7563957791726800871560),(64,66497856833787026402869381),(68,3189150858733424164177580376726053472253952017),(73,67),(80,9445795942808658911401),(84,4612122918174616887369),(88,1031445275377049801),(91,8412530547011919970436),(92,9445872482560035332256),(141,1135024764445753439),(150,1031441426750709908),(152,1013428127148531847),(154,31435539712245216116441109),(155,1108007568822427798),(159,1153060607526084765),(166,318541185977412686956187226029941211709588),(168,240188780625143532341844033568),(171,513182367407178995354247729794216108826694),(173,103366241173637),(196,492749102924242514252317917318),(201,1153045214564393105),(206,1040437628137422984),(207,74357498236005667703169159),(208,12986944727638820446288),(209,62870599741582824055120008),(210,1153045214430617760),(216,160531650748420),(224,887308094182588581),(225,14095005882954902339646),(226,1026919682631049348),(234,240188780772721991280060792854),(235,126455515504774),(237,8265100717857529208985),(238,711654512695975969),(249,1751958533056086060),(254,59157542118927522824365464420080042061),(256,1720443783441145927),(259,107598678058756990325727277),(263,761196308224704645),(265,633901773306272447823716139170),(266,99517749108884),(274,13208337187768711503919),(285,1040449724912705683),(290,1053948428160475298),(295,1062977070777917636),(307,990910129817165977),(308,107603142224867673034735684),(315,126035017979635242799349786),(319,1031423831812808851),(323,1747430194417074204),(325,8633945525139679756445),(329,9335106447525364908189),(336,8633927506343123763357),(339,194071990353982),(349,139100905971740),(363,1044958822098567304),(365,1031441426146336915),(367,1153060606586691772),(368,887298196832829572),(369,896305396087570564),(370,950348591616016516),(371,124804368744580),(377,1026930671908069381),(380,8523395679379461947524),(387,954875284611965060),(388,1026932878649892996),(389,1026937276696404133),(390,1026937276964839556),(396,12027664488512367419398),(397,2150187984958800258232302042628102),(398,12027736550504854511622),(409,963883583378350214),(410,1035941177416278150),(411,1035945575865442438),(419,70730610069669692843434119),(421,812120101421584151194838286344),(435,15053020595190753755202),(437,69294284812927102337895440441861120066),(439,1040455222471213252),(440,932334193106534532),(442,9445872502353056833712),(443,986377388634980484),(444,144294679154210597108698960016868626284550),(445,119860593524899),(451,812121612837113087063264665670),(455,9445872500153832145056),(467,66498779297103047728365716),(481,106389051190801168647585809),(489,36876296218843253006073888),(508,12544200349672429617172),(511,7822230220958086635652),(517,990909025943101573),(524,1022569908321500267456127115302),(527,122060220711062),(530,1013428127551529110),(533,9445746397714998100125),(538,102762421346446116274118676),(543,126941712488478997090025498),(550,905311496300576903),(551,120410818699412),(552,9335065933273747693721),(555,12986944727089064615968),(557,12986944727089064181789),(587,1135030266232471708),(590,1044961022799421613),(598,63473172402018691619650015179443634207),(615,37782510954696409239257119),(625,959376683940782227),(630,2150183035919168982243682177048642),(635,8560104494653659881605),(636,107598714970261185723138084),(639,20771540433842114880613154476613959702),(640,122060220457095),(641,102762421323925919114084425),(649,138003609215111),(651,13208364209916567396422),(653,9445872504003465158832),(654,9335065917328211706009),(655,9445795942258902958247),(656,139101979811997),(658,1071984270166769830),(660,1026937826452086931),(679,1040442026653720711),(681,945863570601529265620656586846),(682,2150165700526935801809428260470790),(683,4549814823795215699291035257717621498978050114),(684,1711506404651393116),(689,1153060607593193645),(690,1639378441399271468),(696,9335097462319832473764),(697,1135037413527748780),(702,1648378493358686254),(706,131407076245678),(721,3837368674277936144404),(725,87971199090823),(728,15385134060406556999730),(751,14020088509750529450013),(761,579414275993122874328551252121),(770,9445777926760882086064),(780,2435096331165020241924),(781,841834289141892124979079913492),(782,1787965337157812228),(783,1153027620096827559),(784,124826092160020613624643610),(785,1842008532686258180),(786,8560329674634894049415),(787,14352044320389790793794),(788,15384998937023700566036),(789,3547447),(790,1062977070912282788),(792,74357203016034095333597334),(793,3547421),(794,3547423),(797,14499618272979467206722),(798,35062686128491324949266464),(799,1819512527466643500),(800,1842030525603495980),(801,8634116660276118233255),(802,14942340130748496445506),(803,126035018123768025208995866),(804,954862087519248519),(805,3252551),(806,103366958002694580072947734),(807,125359158239381),(808,252563344724350999821138575364),(809,1108003720128938134),(810,15237560095721581633618),(811,3995892212767469942516154976436232),(812,206715166040137),(813,180877448249432),(814,7859209291242790887558),(815,25636356155),(816,14610298737421724516418),(817,815235655193903188),(818,1031430430090764457),(820,841834289141892124979080306756),(821,3514709),(823,1693417238344433737),(825,3449175),(826,1044962122512498852),(827,3514711),(829,92368775725188),(830,1026900988382969956),(831,900800198816596040),(832,954843394345042004),(836,36875816589985437895344160),(837,3514721),(838,105562915258500),(840,1134987379439861884),(841,963850593599782998),(842,1035908187637710950),(844,1032474637598514425730978979908),(845,1139536614907412668),(847,3383655),(848,3449191),(849,1643872141999194156),(852,1837529677708247086),(853,87971199107205),(854,15237560107816880586802),(855,83572682702980),(856,1008886589873487968),(859,563007134200692796),(860,1612345298226036774),(861,869298644079050780),(864,98965845491844),(865,657604719426961424),(867,1032479775975951629076266516540),(868,1153060607526346952),(872,227057540538399),(873,4280108547545120710678),(879,122060220211335),(881,1612349146651205670),(882,76472860084835697019748486),(883,168),(886,1008928926910234782),(887,1139534415481462938),(893,210013029638203),(897,127005338443912),(902,8560226109437798326425),(903,66498779337645340180627590),(914,15385147562958430838861),(915,869298644079370268),(916,37480722203628425615786021),(919,1139534415078768836),(920,9335178524913699397813),(929,8523422693281852891271),(931,120960709206212),(934,1040455223679312073),(935,711649014467035166),(945,110511657263254),(947,126035128849273411341033549),(949,126034354072504369630814285),(951,37782769222625340372484128),(952,76170776109298042581254292),(953,959366238378950809),(954,626467785988668791680526762160),(955,6678284360167790911561),(957,468424944620576788),(959,70126110207819738898407560),(961,8634058124478226407589),(963,1032479776197398126353835532365),(964,99516809379987),(965,968373436425642131),(967,1013416029299310728),(968,2535588433981223385904742733684753),(970,1031423831812767891),(971,4624919275725802233863661182189600),(975,108312164221061),(976,936859236700594312),(988,1013420430365892744),(998,1008928925903593630),(999,117661972889689),(1009,1720563080050171935),(1010,15302557813),(1011,905316444572688534),(1012,959366238378991749),(1013,68916188124400893555818644),(1014,1026930676807311390),(1015,71637415128354257066598598),(1016,1026937276695650388),(1017,1860174668498657311),(1018,1540282755446382614),(1019,1031427681311695017),(1020,68725315903519),(1021,8633945523490613698722),(1022,12986944728738331992096),(1023,227055057428511),(1024,1153045214564942031),(1059,116561655111769),(1060,103366958043230825345597513),(1061,123159665180761),(1062,123159665344601),(1063,846776247090651269),(1064,210015110283326),(1065,210015110283295),(1066,12617996333166656921622),(1067,563007133932249119),(1068,210013029818430),(1069,69823140833611887920095368),(1070,3416421),(1071,869294245831483545),(1072,3383639),(1073,210015110307871),(1074,3416445),(1075,2535603292888472296343975930331168),(1076,2535603292888878138225496202870864),(1077,2535603292888878138225496202870816),(1078,9445872506202488479932),(1079,33551491928950896100589612),(1080,67705712652168438530211936),(1081,1013432525396541470),(1082,12617996333166656643094),(1083,9445872506202152935572),(1084,3383679),(1085,3137917),(1086,262468981064678267941168398340),(1087,7822108621017824526366),(1088,8449599694788474871961),(1089,959382182840926341),(1090,959382182841196677),(1091,194071185047614),(1092,130304208502884),(1093,1067469668241670228),(1094,8633945526239057166495),(1095,869282149525799048),(1096,210564262199384),(1097,990909030104211609),(1098,999917328669024391),(1099,274854729019115366590001463342),(1100,869283249036984350),(1101,689133215487361054),(1102,262470492037476332793191841836),(1103,70730019575680607756501149),(1104,549708549720457967030062203028),(1105,9445795942809799827632),(1106,64987179143083960426365063),(1107,881448370657337257603008897060),(1108,3416405),(1109,2352999702804366491168061698342932),(1110,240188780772721991280061104160),(1111,74357498236005668642955430),(1112,1040449725517078678),(1113,210015110414430),(1114,8264857501485405077600),(1115,115465033841591145481297942),(1116,990909030104408265),(1117,63778253305456582278062212),(1118,210015110414398),(1120,999917328266420359),(1121,7121168378863580069916),(1122,84122639433756),(1123,9076870067985376272585),(1124,990909029768831124),(1125,1153027620096778400),(1126,64382642428287602228609158),(1127,1153045214430568608),(1128,1139548159443697773),(1129,197370525368382),(1130,900804048113533000),(1131,1153060608197492924),(1132,9298059812248247607377),(1133,1153045214564786336),(1134,761196308224721031),(1135,262470492037476332790507159556),(1136,103366240968851),(1137,117110606307475),(1138,1153027620231151785),(1139,7933005284632488460420),(1140,846776247359185044),(1141,9445872513898734166197),(1142,120960709206164),(1143,8560185559446818193543),(1144,6936791013417500614790),(1145,5192923326925279062997258722361504),(1146,633896030576466281221154160797),(1147,1044947826982305928),(1148,1053947328648847525),(1149,1153060607593390268),(1150,711652310518079517),(1151,633901773380077451713015414940),(1152,1134990675491397717),(1153,98966852280416),(1154,954851641957023828),(1155,963858841211764822),(1156,1044941227764777096),(1157,1153045214564942025),(1158,88521223381088),(1159,127554691555464),(1160,1153060607593250925),(1161,3449209),(1162,1044931881915957381),(1163,8781695141207319584934),(1164,968373436022988947),(1165,1013428126947205270),(1166,210013231210558),(1167,210013029646387),(1168,1540278906820091977),(1169,9445872500154973159629),(1170,8560329678483520290951),(1171,1540284404713824326),(1172,131407076188334),(1173,8781695137908314874032),(1174,77379886544987041975279776),(1175,37782916796577929780437024),(1176,8560158544446727987336),(1177,1153027620230996128),(1178,9445872504002324045993),(1179,115465033769530252841173014),(1180,3579060207451860369430),(1181,9445746396615688069273),(1182,869294244422164616),(1183,689133764974657566),(1184,1044941227764793480),(1185,905329639316308104),(1186,9445872482559699689625),(1187,8228180212511533465736),(1188,1693417238478757976),(1189,1711436585663037500),(1190,14020520895449146540148),(1191,869298093920936096),(1192,905311496569036933),(1193,8560320698775009566884),(1195,14130629347210840129558),(1196,589330189420618157237992784041),(1197,8191322753158112985223),(1198,9335106447525834768546),(1199,1044931332160127112),(1200,2535603292888472287334577115463712),(1201,1139531116677685405),(1202,549710364806472495737670254724),(1203,609136020496080754009288392838),(1204,4612122918174683955231),(1205,103366241001619),(1207,1711436585663037532),(1208,1026930679088848965),(1209,633901471222454571343560704204),(1210,3514697),(1211,120960574963845),(1212,7708157486397560741648699153154068),(1213,633901471222454571343560442028),(1214,117658348167263),(1215,1026930678283542597),(1216,8560329705974398263431),(1217,14020592917858611003484),(1218,8633945525140149616802),(1219,59157542297214160414181783057531052100),(1220,66497856775238581375606917),(1221,102763306749625409193877524),(1222,12986944728738130296861),(1223,7121298999746992791697),(1224,29319845722928921512034336),(1225,8560320698775009263749),(1226,7674606730971398152334),(1227,1139527817807241369),(1228,113260906021007),(1229,905316444572688532),(1230,954849988260298775),(1231,118211795779732),(1232,562998337772101663),(1233,1067465272343003277),(1234,7822338331541218001049),(1235,1026924081684324520),(1236,120960574455955),(1237,9076811512392852299974),(1238,1108009218089869510),(1239,7221379649562506678158902086107156),(1240,139101174472872),(1241,869298644079460476),(1242,102762421305909871135719444),(1243,841868142865338989790855053332),(1244,468422195706847254),(1245,990909029500002437),(1246,963883583378350217),(1247,940892767501369921841075494941),(1248,887312492832915590),(1249,91819959591047),(1250,7121204408210355830919),(1251,815239504021627030),(1252,9445872500153832251552),(1253,77379886400860856299815071),(1254,959370086870941849),(1256,1153045214095073440),(1257,846776246755106969),(1258,9445602264932722991264),(1259,138001327235220),(1260,56497382744171945496208457852261122116),(1261,15302295669),(1262,4612154441172850802717),(1263,4612154440623094988829),(1265,125357748813929),(1266,87421443252359),(1267,563007134334910526),(1268,103366240837765),(1269,12986944728738130272273),(1270,16913170549),(1271,1153060609606852796),(1273,77380587377131808972079252),(1274,959382182505652377),(1275,468426044132204566),(1276,124807187701924),(1277,124806717800596),(1278,968391031027835033),(1279,9445804948359787126960),(1280,87971199082632),(1281,1013430327111630998),(1282,1040457422433992870),(1283,62871559003799854343397511),(1284,126457260343401),(1285,13208364209916567396390),(1286,4612154440623094734868),(1287,117658348609669),(1288,1035933473250549831),(1289,9482639885309171630216),(1290,287233524764582917936613949469),(1291,9445872497403912102053),(1292,70126110207823587592184006),(1293,1040455222470705287),(1294,633896030576466281221019943071),(1295,33249297426094277888819238),(1296,1139534415078768788),(1297,9335106449725394895010),(1298,9076870068535266418886),(1299,959382179284066437),(1300,1112506216687542405),(1301,103366958029716727928602697),(1302,1134993975838171159),(1303,1153027619627049120),(1304,1130533264211607716),(1305,9298185943824139460677),(1306,959372834039341206),(1307,135802303979668),(1308,1135032463845720169),(1309,77380587534779238151790760),(1310,107600485893721058859302980),(1311,8458230324885248585012813404741700),(1312,869298093987987519),(1313,1130538760830238870),(1314,7932901679850289528979),(1315,968373436358566035),(1316,37782510954696409776373792),(1317,3579078226249960112160),(1318,102762974748767778006278212),(1319,1026918033095172228),(1320,2352999702804366491168060356165652),(1321,1153060607593251003),(1322,887303695062114436),(1323,1026932878649893029),(1324,210014103674911),(1325,37782990583554224618643488),(1326,990910129817165981),(1327,1139527817807634633),(1328,119860593524928),(1330,968387732626989206),(1332,1139540462862344349),(1333,37480722203628425615786028),(1334,1040453574143418569),(1335,1139542110049312935),(1336,954875284611965077),(1337,107598678076773038438522948),(1338,119860593524888),(1339,8634089656273023344775),(1340,5132029055787372173291523786662033),(1341,5903665252851260653701),(1344,13023950806876435439698),(1345,8560194582591139094664),(1346,108312969494662),(1347,9335119979764321132676),(1348,12986944727638819995679),(1349,13909281931324297576479),(1351,8117535783463230546077),(1352,851249056029835352),(1354,210014103388219),(1355,76170591758968490734878868),(1356,579421832775745762476176982148),(1357,12064648055249806393410),(1358,240188176162233725023968010262),(1359,968391028141875336),(1360,3579082729849721454623),(1361,1153027620096835647),(1362,8560329699926614810760),(1363,1040449725382860936),(1364,8412674679794329354372),(1365,1139534415213011140),(1366,1153060608197230779),(1367,940872213290279995358088757317),(1368,1134993975838253151),(1369,633901773896631307477961785506),(1370,309520072249205632218914324512),(1371,309520072249196622818757050399),(1372,1139534415213011077),(1373,70730573144651400432124101),(1374,579424855201015800836289790100),(1375,14942340134597927993410),(1376,227057540513854),(1377,12617949347),(1378,7822068058931142991945),(1379,8560226109437932413073),(1380,869294244891959444),(1381,999917328065093785),(1382,968391031363379333),(1383,70126110207819738898301060),(1384,29319845722928921511714845),(1385,13023815695588877959188),(1386,1044949476249747589),(1387,1108003719927685270),(1388,77380587620352029118341288),(1389,792726454291046533),(1390,1067478469435760772),(1391,194071587782744),(1392,35062686128492424729395232),(1393,287233524764609941183981158429),(1394,135802303979684),(1395,13909281932424078098464),(1396,74357719601440902302261449),(1397,968361891083649159),(1398,9445746397715132653728),(1399,549707643026093256057979797638),(1400,1139548160517742812),(1401,1031427680908943508),(1402,905323041642455173),(1403,1540282755446382623),(1404,1693417238478651465),(1405,77379812613877415105822880),(1406,1139534415078654100),(1407,1153060609606852828),(1408,8302025743298712903840),(1409,959382182505422995),(1410,609136020865038158979241525385),(1411,8781695141208057897161),(1412,1031442526463713481),(1413,1013428127551135879),(1414,9445795942808591663279),(1415,106389051217824415410806801),(1416,1013416029299327124),(1417,1040449725517054102),(1418,869282149525799060),(1419,9445872506202152771741),(1420,9445872482559229927577),(1421,1013427028241260745),(1422,905316444102901908),(1423,1108003719927357575),(1424,1035941177416278183),(1425,74357203029547646484463766),(1426,6235715653377287422097),(1427,117112082899092),(1428,1108007568553951367),(1429,106390084249006641502658592),(1430,999917328669073543),(1431,2535576054278599099717986134999084),(1432,1139538264443338916),(1435,881448370657337264749968695332),(1436,8560081976655523029127),(1437,6235720159176139391109),(1438,6678284360168126455881),(1439,959350843336884357),(1440,1139528917520589001),(1441,1139528917520195737),(1442,1067469673342738564),(1443,1720442134777831503),(1444,9335065929424987136153),(1445,87971199090711),(1446,116010624778388),(1447,1720443784515035223),(1448,9445602264933595340953),(1449,1031442526463664276),(1451,8301904120816382148741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677233,get4 s2677233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde6175831506f1 0x1c7e30786110fad 0x1f0239fc0e90825 0x16ec282475f8c1e) (w 0x155605f85548f63 0x19423e4c5350a09 0x1f22328c02306f2 0x1f1444487c989de)) (q (w 0x12410147df8f86 0x203e024892c8407 0x25ea40ec0491119 0x12414948278092) (w 0xa8602482a08527 0xa2a418c0491309 0x1244b9428b8092 0x20fe02489ca9073))) (q (q (w 0x2872421c04911f1 0x12451148458092 0x22fe024895c911b 0x23ca007c049001d) (w 0x12410948f38092 0x5602480148427 0x29e200cc0490031 0x12455948f98092)) (q (w 0x25560248abc925b 0x227a4aec0491575 0x124122489f8092 0x25b60248a98848b) (w 0x1fea1a3c049068d 0x12453b47fb8092 0x536024814c92e7 0x1e0a2f9c0490be5)))) (q (q (q (w 0x12447a47838092 0x2566024895891eb 0x1a42024c0490c85 0x61c380464381e2) (w 0x1ce24bdc8990e2e 0x1dea4c2c18b032a 0x3c36049cb88c6 0xa1e0f98286939f)) (q (w 0x1a32479cac311e5 0x5434a49e18192 0xd6a4f8c00f0032 0x63c4654a1d8a7e) (w 0x28bc4224a23852e 0xb5a531c6150492 0x273a533c0730a8e 0x29de00c89cf802a))) (q (q (w 0x29e60da856b0a0d 0x69c1304a7d8a86 0x15ac2864a7f8356 0x20c2546c543036a) (w 0x7c2549c1b915f6 0xb2a54cc30700ce 0xb4a559c81d0ff6 0x6044614abb8ff6)) (q (w 0x17cc0da81f09187 0x19d629c8674957b 0x1ee2599c18d1335 0x159c2864b3580e6) (w 0xc542094b558a86 0x2d6e27584fa96b3 0x452077c0ef16b1 0x151c4514b5980da))))) (q (q (q (q (w 0x1ecc4cd88109147 0x2d7e0dc867496bb 0x80a5b0c2e912e2 0x7ac5b1c23d0486) (w 0x5ec3a541eb8a8e 0x1f9c3e84b659186 0x173456f8b2a96cf 0x5c40874b2b885a)) (q (w 0x1af405e868b099a 0x10b42e685d70ef6 0x2dae2a3836096d3 0x2da64fb80e716d1) (w 0x2db63968b65138d 0x28425b7c0e713ed 0xfdc2078a1196c2 0x1ad435988a910c2))) (q (q (w 0xce421685cd07c6 0x2dce08f814c96e3 0x1bfc06680dd0d5d 0x17762ee864696eb) (w 0x19c37b827f0d85 0x1b02323c05b00da 0x534033805b023e 0x14220a6c7690216)) (q (w 0x140c3ac46f78a72 0x1bdc4204b778ea2 0x20440dc831313f6 0x167237bc2e91466) (w 0x1ada5bcc3d90a8e 0x118c59581350282 0xb3209ac4a3085a 0x1fec40e81418c22)))) (q (q (q (w 0x97c13282550366 0x1c0409a87210532 0x1c14384870b15ee 0x218425186e7017a) (w 0x10b42e685d70d66 0x5f43088552826b 0x1c8437f87010d76 0x119457b87090e16)) (q (w 0x4d41fd89cb08aa 0x1acc454886110f2 0xf8c25185d70d6a 0x298a09ac42d0b9a) (w 0x1c5c382870112f6 0x12c409a86e70aa7 0x48455949cb8e16 0x1c22595c14f1567))) (q (q (w 0x2ac36049cb9396 0xe64123808296f7 0x2074595814b0596 0x184c05c40839566) (w 0x218457b85528173 0x10b42e685d70d66 0x154e07689b88297 0x1b9c4e581350295)) (q (w 0x1ab428a831a826b 0xe94074826f06f2 0x103c30382d90076 0x22a4430887907fa) (w 0x1ad4359846d08ba 0x279c2eb877b13ee 0x10b42e683e30bb6 0xa644eb88ea8297)))))) (q (q (q (q (q (w 0x1c2409a870a84df 0x43c45a8756826b 0xc6e44c8a6285b3 0x1c8c1bcc6151445) (w 0x266c18d8b7708e2 0x99457981b705b2 0x1ad4454889907c6 0xc6e21685cd0bae)) (q (w 0x277c3918a630e71 0x226418d8281052e 0x1c9a18dc4a30962 0x69c0fc8265137e) (w 0x175c35a88650636 0x46a18dc42d0b9a 0x6dc16c80b914c6 0x22642068265034e))) (q (q (w 0xb6618d84a30962 0x11b62aa86230aad 0x1acc454886101de 0x30405f85d70d6a) (w 0xb6414c86bb16ba 0x17341f180bd0636 0x12bc2558093085a 0x145625184b11132)) (q (w 0x155602d80f51135 0x32406b801b0e46 0x128c506831b01a6 0x188a18dc5150962) (w 0x3bc17786f70e7e 0x22a4430836707fa 0x1dec35a86b308de 0x1aec5ae899b0bae)))) (q (q (q (w 0x17341f182d90532 0x12bc2558093085a 0x145425184b11132 0x1fec0f842d98636) (w 0x14560dc86650a8a 0x12c43ab85550d61 0xb6406b80c90946 0x46c2aa86908aaf)) (q (w 0x12c444c840d0172 0x35c064831b0946 0x4d4373855705b2 0x15d402485228237) (w 0x53c304853d0242 0x13ac39680050fb6 0x1154238855f09d2 0x25c428184fd09f6))) (q (q (w 0x2bcc0d781b30fb2 0x176c0498265146e 0x3d408541218fa2 0x3c45b9414f80b6) (w 0xc6e107868c85b3 0x1cb422a814f05b2 0x48414089df0d6e 0x12ac24f83e31336)) (q (w 0x1d2c0c1876d095e 0x1e1c42e88a90fae 0x1acc43c85db0d6a 0x12c421685cd0bae) (w 0x283439641218946 0x48609080bd01a6 0x97c0db82570d19 0x2fc23642d984ca))))) (q (q (q (q (w 0x9fc18d40bf8182 0x218407780bf136e 0xf8c35a86b31152 0x1f44049842d0b9a) (w 0xaec2eb80bf9336 0x10b42e6814f05b2 0x1d2c0c184af0956 0x1f8425187d70962)) (q (w 0x3a432641218242 0xbbc5b086230fb6 0x22a4430836707fa 0x1dec35a86b308de) (w 0x10b42e683e30bae 0x2d9c19c84af0956 0x1cb4346803701ea 0x2f406980c901ae))) (q (q (w 0x1f5c3a581830242 0x4d404986e70236 0x2caa074c4b10946 0x1154238872b0102) (w 0x94c2d884ed0a06 0x104c360801d0c46 0x24c2e680e701e2 0x3bc454814f0ed2)) (q (w 0x1caa040c3e3085a 0xfdc0608455029a 0x29430e82ef07fa 0x20408580670d82) (w 0x10b42e683e301de 0x206454814f0126 0xa6c11c86151089 0xa044ef872b0516)))) (q (q (q (w 0x1e1c43086610102 0x175c35a86b306d6 0x24c21685cd0bb6 0x1da425784ab093e) (w 0x1eec25887490f6a 0x240c37387c11336 0x20607484a3026a 0x2d4416a82411039)) (q (w 0xa343fd884481df 0x46e30980ef053a 0x34406385550d81 0x20405e8a0d0e56) (w 0x1ed43a4811b0f96 0x3a43b487c11206 0x4d437384a30962 0x230c4308af68103))) (q (q (w 0x2da42eb84650d66 0x2262074c42d0b9a 0x27da074c0e90aa6 0x3a409a412181da) (w 0x237400d40e98102 0x271c08780c901ae 0x2da44fb846501ce 0x9065a589f6829b)) (q (w 0x94e09a808101d2 0x16c4fb80e70225 0x1a420a6c14d0d62 0x2e44fb80e711ba) (w 0x16c0f3414d829a 0x52c0a642ef839a 0x94c05e80c901ae 0x20409a86e701d2))))))) (q (q (q (q (q (q (w 0x39c0768b6c81d3 0x1f5c5b489f708ca 0x60c090874a829b 0x11945b4414d829a) (w 0x2040a6813484a7 0x1a9c2be414d81d2 0x22cc3228313044e 0x21e422e840f1242)) (q (w 0x1acc5b8878710c2 0x176c4f385d70d6a 0x24c21685cd07c6 0x4d4040899b0fa2) (w 0xc4e074814d0dce 0xb6402d8b6f0215 0x53c49080be85b3 0x2dc43a5886108be))) (q (q (w 0xf8c2eb81210d66 0xb6415d842d0b9a 0x266c3e883130fc2 0x4d404080e9029a) (w 0xce450840bf8dce 0x21845b383fd081e 0x1ad435980e71152 0x17341f185d713ee)) (q (w 0x53405f80bd085a 0x20409a86e701d2 0x62c129872a817f 0x904074c7b51206) (w 0x48605f81350102 0x79c0f785430389 0x22242a18596829b 0x237436042418f86)))) (q (q (q (w 0x1cac07380d1018e 0x3a43e0825313ee 0x20409086e7026a 0x154c3a44253817e) (w 0x52c3e582530236 0x1ed40748121017a 0x4d404080bf0ed2 0x12f453b40818dce)) (q (w 0x183c3f040bf896e 0x2cd43e840e98c2a 0x150c2b387b08237 0x299c3e8412195fe) (w 0x1c840908718826b 0x1ccc3088b188297 0x1342129c7d11022 0xe041a242d98776))) (q (q (w 0xc6e12282d08627 0x1f741b5c18714c5 0x181c3ae84a3105e 0x1acc43088790fc6) (w 0x15342a887930bae 0x2043d7842d0b9a 0x2cca040c0810f8e 0x1b64305438181a6)) (q (w 0x82c14343fd8cee 0x15c222fc227050f 0x23a4041446d836a 0x148a041c297109e) (w 0x151c4af446f8b02 0x8f40e681ee896f 0x13b62c1859a897b 0x141a2a8c60f15fd))))) (q (q (q (q (w 0x274a2a9c5670a86 0x15c41014555854a 0x2cd42a388ee8aaf 0x14fc312457180e6) (w 0x18760ca80b88b63 0x1dfa1b6c36d0989 0x155a312c53f0652 0x8a445f87f713f2)) (q (w 0x15142abc1ed03e2 0x2a2326c1b900e6 0x16c34840a988c6 0x2d1428346a780ce) (w 0x34c15082648d5b 0x6e448785568def 0x141c0188b448aaf 0x16e413080318a12))) (q (q (w 0x17c2d845098b6a 0x9540d982028b63 0xa84393c25f04ca 0xca42c685248e7f) (w 0x1b022c6c1d10a9e 0x121c00c477b81e2 0xa7c3da448788ee 0x280436047878e56)) (q (w 0x6ec18347b192a2 0x6541ec880e8fef 0xb9a427ca67166a 0x155c2a9806700b6) (w 0x22d60dc827f0a86 0x23762b482f70a19 0x1252474c4ef0aa5 0x27e401844958882)))) (q (q (q (w 0x121c4e748ef95e6 0x124237448788ee 0x121453b49218406 0x3d4321495f88ea) (w 0xd941d483368c87 0xbfc286433786c2 0x282a286c5450376 0x5ec59d48d391a6)) (q (w 0x26e611481d6936f 0x29024e3c1f103da 0x5c416549cb8502 0x203c53349cf8502) (w 0x139a407c3d9166a 0x8d441349d387aa 0x277e23886fe93af 0x27de0c5828b05a9))) (q (q (w 0x282e0d381a903d1 0xa74146881d1575 0x84a506c18101de 0x28464a2829f0472) (w 0x288e07880f50d19 0x2962520c1a70aa5 0x255e25180ed12ae 0x44c087805d13c1)) (q (w 0x14924f0caf51446 0x1c40d14a638afe 0xb342b7881c8347 0x15fc2ce4a678bfa) (w 0xc1c14e82de9567 0x141428380330382 0x70627785670a6a 0x27ce0c580d313e5)))))) (q (q (q (q (q (w 0x42a53dc06914f5 0x11945684abb80ba 0x2c66039893095ef 0x6fc595c2df060d) (w 0x1e0c1e4859e9667 0x14142f2824505ee 0x6543d447838a0e 0x1fec0f747a985aa)) (q (w 0x16ec3c14b45921e 0x1e0e2b389ef155a 0x243e3bc8073121d 0x292c4ec83a50ca1) (w 0x29c45488790c1a 0x22ac34286830076 0x128c0ea84cd1322 0x1ea4053c5cd07c6))) (q (q (w 0x91422a82cd055a 0x23cc4d38a3b02e2 0x1eea328c7650f36 0x1e0c28385051666) (w 0x1c1c32884ef0ace 0x14b404983f50eca 0x240a328c9b10102 0xb543a4872b15ee)) (q (w 0xf8c3848a0d128a 0x2dd413747a98492 0x24c053845508ca 0x179c23a88ea91e7) (w 0x15fc2c0820314ea 0xf6428d8b79126a 0x1c442a788f30e2e 0xb3415688cb02e2)))) (q (q (q (w 0x189400d48f38492 0x94c06b80c90212 0x29c22a846504de 0x18960b885eb07ea) (w 0x95435880c904bd 0x1c0c0f882bd036e 0x189440380730a9e 0x23cc28e8a0d13e6)) (q (w 0x1ea446582cd055a 0x924040852d0126 0x6e447446258ca2 0x282c3d4862511d3) (w 0x1944040852d0492 0x1ea648787048c4b 0x1c243dd80731689 0xa7414682990092))) (q (q (w 0x20429686510c4a 0x92455180a68c4b 0x20b43ad846502ea 0x1cf43d6861d141a) (w 0x1e343e289f30532 0x189604986250e36 0x141c28282991665 0x1eac27785670382)) (q (w 0x14120e0c52d1412 0x154c2b381bb1656 0x1194053465189de 0x20ac39d8171055a) (w 0x18744f988cb059a 0x194450587c30e32 0x14b404983f50492 0xe341d683de814f))))) (q (q (q (q (w 0x167c2cb81950322 0x9242b388d705aa 0x14b4053871b106a 0xfd419c85330382) (w 0x1c6459c8332814f 0x165c4ac85670752 0x282c44685810b3a 0xa3414e80490492)) (q (w 0x1f143d6c40d0667 0x14cc0e080a70532 0x14b41fa86250672 0x6ec33a40a78102) (w 0x1245a241c185fe 0x29e30880a68c4b 0xb540ca8957105d 0x28343ae854d0492))) (q (q (w 0x1c741f187af0f26 0x189233ac611014e 0xa343d7862580e6 0x1c744068675053a) (w 0x29c040852d107a 0x18443d686508ceb 0xce429987af106e 0x20f4040852d0cea)) (q (w 0x1c62053c3f5014e 0x194638287110f06 0x1e8c3b287830f55 0x1d443c187588ceb) (w 0x23fc1c6859e8f27 0x20aa3d6c56711ae 0x1e4c3d6873b15ee 0x9244a282d5032a)))) (q (q (q (w 0x20429683e307ea 0x194433a87a9141a 0x14bc30880810a5a 0x165a33ac0a70102) (w 0x1d923d6cb450462 0x1fec3d647af921e 0x1e6c4448073111a 0x17ac3dd87090ed2)) (q (w 0x14b433a8299051a 0x184405380810a5e 0x19d62988080851b 0x1e0a053c0a7051a) (w 0xf641ba428d8a82 0xc6e40e831a86eb 0x9123c1c2491415 0x6e447747ad955a))) (q (q (w 0x20f605387b4906f 0x216a190c32114c5 0x14942c782130c9e 0x1a3419481d10a9e) (w 0x1c0c39380d70192 0x1e743b6870b00e6 0x216e1e48ab28427 0x14bc3ed84f10425)) (q (w 0x14cc3e8883d0a5a 0x1c0a109c0a70102 0x25642ce88ef86aa 0xa441518581047a) (w 0x14b43b68213117e 0x14cc3e8879d107a 0x29c040852f0fb6 0x29bc1ac81ea8427)))))))) (q (q (q (q (q (q (q (w 0x8f43e885970b3e 0x1f6c45f82910a62 0x141c2dd84ef13de 0x159c3ce81b916aa) (w 0x14b43b682130fb2 0x7ae41e80a70102 0x1e743b6864d0e15 0x3242c6868c8427)) (q (w 0x1cc381872701ae 0x14b43ce876d0e16 0x2043ec852f0fb6 0x256447785988b1b) (w 0x17d41518581047a 0x1f6c2c688bf0522 0x14b43b687d90a5e 0x7ac3ce883d0102))) (q (q (w 0x1f4410980a70fa2 0x1f6a0f5c0a7107a 0x14cc29887d911d2 0x1e7441e808103d6) (w 0x1fbc2cf40a7814e 0xa8e2b7820283d7 0x165a2c6c57f15d1 0x160c2ca45f58452)) (q (w 0x17d611885f48b2b 0x1342316c5350c59 0x3444c443bf877e 0xcbe197852681a3) (w 0x268a326c02d14a9 0x1754463479d8736 0x231e09c8b64907b 0xc8246ec54111b9)))) (q (q (q (w 0x183c28d43218a76 0x23a62e4896e8a37 0xdd2477c1ad1481 0x14ec2c643758c1e) (w 0xb7616e887c8b1b 0x1f7a30cc0930c31 0x29fc39f47df8bd6 0x189629f86248e7f)) (q (w 0x1b1a393cac30e4d 0x60407746c78ba2 0x1dd61ba877481df 0x2220fec5d303f9) (w 0xa944b5408982e6 0x97c2e2840490fb 0x23ce15280df091e 0x26d2041c17d0105))) (q (q (w 0x179c15148ff85da 0xa4c151c5ff0c06 0xf242c1859c8527 0x154e0dc855292af) (w 0x5a24b7c05d06c5 0xf6c0d149898246 0x268e45f87268347 0x1e8e3d185330f55)) (q (w 0x29a3d5c32905c5 0x4ac22940a7885a 0x1f0c29787c49363 0x1c64297871a936b) (w 0x1cc38189a293e7 0x22fc52982029477 0x14cc297880a9483 0x202429888349497))))) (q (q (q (q (w 0x26f44ac4a4b9496 0x26f60fd85810e06 0x5400c800f05cd 0x1dee07a877a85cf) (w 0x1672529c48f162d 0x8fc1684a558b02 0x254a149c29f0526 0x712168c4ef0a6e)) (q (w 0x24560f489150432 0x264a531c22b0405 0x10fa537c4ef0376 0x10fe25583e90bc2) (w 0x29d2255c38b0611 0xda41b64aa39392 0x5400c82e086db 0xc06182830106f6))) (q (q (w 0x257400c82e50811 0x10261bd8015001e 0x29da16cc68305b1 0x1cba4aec4790916) (w 0x641bd82e505c2 0x1b241ea8015001e 0x120446784e7034a 0x19043544aad8c1e)) (q (w 0x179c2b7831a8d53 0x2ab218dc5ff0c06 0x2ace38487c11206 0x2232397c3090e5d) (w 0x2ba616982d5045a 0xbec2a0824f0259 0xfb4201412d8ace 0x1ea43b2424f88f2)))) (q (q (q (w 0x2c5e039894295ef 0xc6a595c1cd0299 0x245218dc48f02fa 0x14f402485970ace) (w 0x2cce0d9825c922b 0x2394533881d0b7e 0xaf2533c2990492 0x27ba0fbc1f503ee)) (q (w 0x17941804b458b76 0x2bfa090caff0242 0x11e453a4b4b8bca 0x2d560ca8aac96a3) (w 0x9825aec433100d 0x17142b683a714ae 0x1204510887715fa 0xa8e44682a2874f))) (q (q (w 0x11b45b18b0d0405 0x150c2b385bb0bce 0x924586888c88db 0x295e5aa87088bcf) (w 0x972586c4330e21 0x2d860d381ab0532 0x1b2443b856d0811 0xb8a204c48101b6)) (q (w 0xfb420280cb0ae2 0x2cd44dd84c5038a 0x1fa418448778306 0x224c06d8afd0b8a) (w 0x25dc39743098902 0x11b4090472f8902 0x6e42df825c8243 0x1372236c29911d6)))))) (q (q (q (q (q (w 0xdec17247e9878e 0x2d962b18a4096c7 0x2d725b3c23f1119 0x9c442c4b5d8862) (w 0xa7e14f831a96d3 0xc6e1e0846909a5 0xa9a234c53b10b5 0xa9e16684cd055a)) (q (w 0x216e37f81790db9 0x1da215dc2bb0f0d 0x15d42cc47879586 0x181c113857c9587) (w 0x28ae42c8a2a8afb 0x2db62ce85810545 0x10644248b690da5 0x2db2424c87910c2))) (q (q (w 0x134426683bb08aa 0x2c5c3bc4b698c22 0x36c59247798352 0x1d2c3da86eb1446) (w 0x5e4024853d09ee 0x1cb40fa81fb0fb6 0x36c47989a31092 0x1db43ec87b50b96)) (q (w 0x184405044f78dce 0x1f4417d870c8143 0x21262a185670142 0xbec039854506c9) (w 0x175c3f986b296db 0x104607684110b4a 0x184450647f38862 0x2dbe0ed87490ed2)))) (q (q (q (w 0x268c0bf808f1329 0x1d2c3b686eb01b6 0x1f62047cb6f0f6a 0x276c2e58b7183b6) (w 0xeec1e2808e96e7 0x218434587f309a2 0x2dcc2eb86b30d7a 0x23e3738431098e)) (q (w 0x23c3f98b6f09ed 0x2dcc2eb86b310c2 0x23e21884c70dce 0x1ed443082d90141) (w 0x150c2b388b50fe6 0xb6604786e70862 0x13de45a8b6f0f69 0x23c37384c705b2))) (q (q (w 0x218443c8a2a85b3 0x123c3088a109457 0x2bcc3c387b50e56 0x13dc0ba88c50576) (w 0xb6437384c7014e 0x288c088408f811e 0x1ed403989bb01b6 0x1b0216cc7d10e96)) (q (w 0x6044478a0101ea 0x1eec3a480731376 0x11543f982d903b6 0x1af4430868b099a) (w 0x1b9c21884c70d66 0x76c3e842d9811e 0xc3c0a844f78f76 0x15145b683610776))))) (q (q (q (q (w 0x2dcc27b82fb00e6 0x131c16c85d70b4a 0x54604786e70862 0x1b040ba80f50e91) (w 0x280406d80d9118a 0x13dc039899b0226 0x54416cc171098e 0x128c37380a7011e)) (q (w 0x5463088a66811f 0x19dc35986d90385 0x1c04156841110c2 0x1c14308815111ca) (w 0x1c2c25187090532 0x23e04786e70862 0x216c0d1888d11f1 0x5c43088547053e))) (q (q (w 0xbec1af41a38e0a 0x15142ab429f8a8a 0x16962e585d68aaf 0x24e44da83bb1091) (w 0x143c37382b301da 0x250a3f9c08f0a62 0x159c44680730bea 0x1fcc3ac87930ea2)) (q (w 0x14bc29686e7141a 0x1e4e308808f0a62 0x179c0a583d116a1 0x19442b382fb0142) (w 0x18443c989f30e22 0x1ea4297850f0bd6 0x1b9c04785310a5a 0x1a3412780148297)))) (q (q (q (w 0xbec06c83c907a2 0x1f44096884905b6 0x1b9c0a5870b0fb2 0x4b604785310a5e) (w 0x10c426387e316dd 0x1a0c43088790dce 0x28344be87c516d2 0x103412486111416)) (q (w 0x1c24047852d0862 0x1eac1b0414b8dce 0x29bc03982db05f6 0x1ed4096814a8bcf) (w 0xb440d385e6825b 0xb465b887188297 0x154c385829913f1 0xb4616888b50372))) (q (q (w 0x23c29786e7098e 0x1f6a328c12d0bcf 0x1c423c9c71b03b6 0x243c51d44f789ee) (w 0x1ffc34147a981b6 0x924251870116d2 0x1ea4382870b02a2 0xb44299879309ee)) (q (w 0x14b43738431098e 0x4b6328812d011e 0x2c5a328c3390f51 0x1ea6124861115d2) (w 0x1eae3ed852f0fb1 0x13da3f9c9b5011d 0x23c37384c70a62 0x93c1e48a608fff))))))) (q (q (q (q (q (q (w 0x23bc5b687a914be 0xf6c0ee424f85f6 0x68c30880a114a6 0x14142e0824f0e16) (w 0x14b43e287ff05f6 0x5c43f98567011e 0x179c3c9424f8dce 0x4b437384c7049e)) (q (w 0x1f6429987d0849f 0x1e4e4f1808e8bcf 0x1c243c9833905b1 0xb6609686e7014e) (w 0x1c2c0d188fd0dfd 0x14cc47984f70ca2 0x68e29684c705a2 0x924308833305a9))) (q (q (w 0xb640a584f10f6a 0x1c240b8852d081a 0x1b9c047812d0346 0x14cc39d408f849e) (w 0x1f6c29887d0825b 0x2d9411e8a548347 0x1f1429887ba849f 0x1c6c298871085a3)) (q (w 0x17944ab84c485b3 0xcce475823f030e 0xfb44b783230989 0x36c44981830dca) (w 0x120448588cf07b2 0x76c3e044f78c1e 0x1a328c08f0fae 0x1c5a18bc63f062e)))) (q (q (q (w 0x1946373808f0ca2 0x1ed418483690811 0x10265aa808f0e3e 0x13dc49a83b110ed) (w 0x151c1ec890b166a 0x2d54556876d0812 0x23c38f8481081a 0xdac3f187008813)) (q (w 0x1acc43088790e12 0x1c2c3828b0d0bae 0x13de20487190b96 0x233c485833314ad) (w 0x1c2c15184f70a8e 0x1c7c20489f30e0a 0x1204373808f081a 0x38435742a38ca2))) (q (q (w 0xf241e8800e8667 0x1204090855089ef 0x1042090c60f11de 0x19421fec4b107fa) (w 0x48637382a30242 0x263a151c61308d9 0x23c5594411848e 0x16dc29f819e88db)) (q (w 0x285c520419f8b82 0x183c1d3471f917e 0x1b9c2048650874f 0x176415983fc8813) (w 0x1c2c05c873112f6 0x12040478409161a 0x23e373846d0ca2 0xff60ff81fb16c9))))) (q (q (q (q (w 0x93a204cb610ed9 0x1cc629f860f07b2 0x1204090808f0812 0x23e373846d0ca2) (w 0x2d9412783cb1379 0x2bc42b683090e0a 0x183c24085630a7a 0x224c3828a40849f)) (q (w 0x16cc2dd85bd08de 0xff4024853d049e 0x93e30784810ac6 0x28840cf8a7f0dc9) (w 0x36c3828730833f 0x11b20cfc481033e 0x1944090840d049e 0x1972127c08f0f46))) (q (q (w 0x167411485250652 0xf645b28581074e 0x14b424087650c1e 0x11b4127808f033e) (w 0x1ac2047c1210ca2 0x744197419f80b6 0xfbc1f682e50602 0x13bc5108afd0b6e)) (q (w 0x36c53f853914de 0x1204151870a849f 0x1944373846d049e 0x2cfa047c121011e) (w 0xfac20e412180d2 0xa8e2a386e6849f 0xb82184c57f1449 0x724469432995aa)))) (q (q (q (w 0xa2412241c98562 0xcbe517883f108a 0x4ba1d3c22d13a9 0x574059827b028e) (w 0x11b61ec86c88813 0x1c4a2b1c4751215 0x194605385b7811e 0xcd411b80130405)) (q (w 0x4dc20f85d51642 0x16442c387d506e6 0x5740b0815f0ac6 0x61c0c186510256) (w 0x17fc10e84dd09c2 0x4ae2f284750bf6 0x194409586ef0fa9 0x11d427081870306))) (q (q (w 0x5760ff812e8257 0x4bc20f80110669 0x57e2ff827b0812 0x25d43e889710689) (w 0x278c2e685d70d7a 0x4bc1fe87bb0872 0x4dc20e80b3061e 0xfc4377815f0baa)) (q (w 0x634228812b0776 0xdcc26e84e10aa2 0x1f542b184750bca 0x4be053847508a2) (w 0x138437781470bfd 0x1f520a3c4750bca 0x6640a38161814e 0xf74097812b09c2)))))) (q (q (q (q (q (w 0x1c420a3c47509ba 0x2cc07f43dd8872 0x57c2ea81371652 0xdcc38a83f10dde) (w 0x17942b180a70256 0x11d42708147031e 0x11b43e940b3825e 0x2cc23a84dd08a2)) (q (w 0x4ac23687128257 0x2ce059847509ba 0x180a095c01702b9 0x1efa097c56f053a) (w 0x1a020a3c7bd014e 0x10720aec08f014e 0x12e43f4415f863e 0x11461d9859a8813))) (q (q (w 0x2bb20afc4b902bd 0x25b41b7446d8972 0x6400789f105c2 0x17042954551802a) (w 0xcd2295c5d5083a 0x622b1c3a9002a 0x39408283351406 0x2d540a689150c92)) (q (w 0xe9c0fd81f50172 0x8e41698235128a 0x15be0ca86e70c26 0x15bc24283d51275) (w 0x3cc360456f8c26 0x15bc08785ab0b0f 0x15be0ca86e70172 0xe9c2b78adb041d)))) (q (q (q (w 0x1b9c0ca86130472 0x2ce25a80b28adf 0x184c1c787691119 0x232a1c7c1950172) (w 0x15bc1c7837b111a 0x1b9c0ca86130166 0xe3c0ca89d0871f 0x8e40f3438f8c26)) (q (w 0x25b459a86e68adf 0x2cc4e4800f06f6 0x184c0ca838f08da 0x12ee25d80fe871f) (w 0x1ef2328c38f0d5d 0x1514373465d8b9a 0xd741b1830d0a8b 0x102425c84810dbe))) (q (q (w 0x25b43288973002a 0x3fa204c6130166 0xdec2368425030e 0x2cc1c784090026) (w 0x79c37344098c26 0xa6416281c50ca3 0xd7416f82f7053a 0x27241e7803f0096)) (q (w 0x290a16fc3270c26 0x17ee2fd86c98b66 0xd74372c05f0dcd 0x184c24285fb0726) (w 0x1abc16f8327079e 0x3fa16fc38f0812 0xb7e16f84098012 0x107c21184490985))))) (q (q (q (q (w 0x1efc04088c48893 0x1ba403787ba8987 0xa7614e881c80df 0x264a377c5c5164d) (w 0x1072398c1bf13f6 0x10723c9c5b90b8a 0x6a172c2e305ca 0x118c2358681151e)) (q (w 0x2043ea47a388aa 0x67e033819e8f53 0x1fa6053808f1029 0x79a393c8310e4d) (w 0x6b429347f38492 0x1e042ea83250352 0xd6c58f83288353 0xca619285d50476))) (q (q (w 0x51e3df808f028d 0x1a32293c5670c59 0x18b600b8013001a 0x1b4a189c3850625) (w 0x6ac3b9427184e2 0x10dc30d47ff834e 0x14c43d7461b8b9a 0xe8c44e47af8a5a)) (q (w 0x2bbc1da8166908b 0x15044a943b5883e 0x2bda0d6c1ad034e 0x2126040852d0a62) (w 0x1ada43bc3a90669 0x19fc14084550872 0x185446d82cf09c2 0x214c3c2849f032a)))) (q (q (q (w 0x3dc15e87af10c6 0x1a4c49f81f903fe 0x69c3b9877d1092 0x34382862d0356) (w 0x1d920ffc0170026 0x1b5c48986590ef2 0x1c1431687730efa 0x1d8a3b2c1ab034e)) (q (w 0x1d8e382862d032a 0x1d140c087e70cf5 0x7fc3b1878510c6 0x4c006862d0eca) (w 0x1da438287af002e 0x1adc14087868cf7 0x2c123a2c43908c6 0x262c4df83e115ca))) (q (q (w 0x43c05e80d30036 0x1d143c281950226 0x196435a88a910ca 0x7fc33d867f0872) (w 0x173428781f90eca 0x1df442486930f5e 0x1da40d581a70ee6 0x4c00687050c5a)) (q (w 0x1da20fcc799002e 0x18b40fc81ff96c2 0xf8644888b283f3 0x2a5233dcad30995) (w 0x2a6c18c4745855e 0x1d8e53f87688633 0x1d9625a847309c1 0x1c1431680d31591))))))))) (q (q (q (q (q (q (q (q (w 0x120c52e4773834e 0x11fc239837a8907 0x115448884f48f0f 0x3dc48d47af8b5a) (w 0xb3c42182d48fcf 0x212625c8b289087 0x101a448c4b51651 0x11c43bb48d381b2)) (q (w 0x16c033869291df 0x217445383f68d27 0x2492453c5d31152 0xcac18448f980ae) (w 0x23f625f81368613 0x108c22083b10601 0xbe62ea83eb05f2 0xec61d983b7083d))) (q (q (w 0x26aa1dbc2351251 0x274a487c5d50656 0x1854472491188fe 0x1e462e48790922b) (w 0x83a10bc2170c99 0x5e43c8491b805e 0x149c3fb87c88f23 0x24a625a81368fef)) (q (w 0xdba49ac24903d1 0xbf4469436f864a 0xfbc06784049273 0x24fe54988369277) (w 0x44c4a9c05b0dcd 0x25ee55f863e92e7 0x262e2b485430b3d 0x3a4c7c4a31569)))) (q (q (q (w 0x29da4b6c96d063e 0x264e22083ab071a 0x29da4d5c1f50389 0x3e42c349bf88e6) (w 0x27260c087b48b0f 0x17ea4eac2350405 0x130453b84910ada 0x29da248c963083e)) (q (w 0x2cc4e8895f13a6 0xf2c1ea8a7692c7 0x10ac24384e093a7 0x12d44e9442b93a2) (w 0x2752243c4e109ce 0x9e42cf859d043a 0x274448889be93ab 0x91c03149bf890e))) (q (q (w 0x17441f188aa80c7 0x160441349f188c6 0x18161e886049423 0x1eb611f888d0f59) (w 0x42a50bc43b0f21 0x112c2e34a218986 0x2be05580af0842 0x111417c80b50b8d)) (q (w 0xfac0578405080e 0xc22057c4ef0baa 0x15a43e440b58baa 0x2bc05a8a770602) (w 0x1e6c4c08a6f0d82 0x14b43b482d109de 0x17c5bd841e815f 0xd6c1b0899300d6))))) (q (q (q (q (w 0xbe616d870880bf 0x6ec286859103e1 0xd5453b82f906ee 0xc9c584876907a2) (w 0xbec5a980b100be 0x17c5b6870880bf 0x17e29680af0f36 0x2be55380730e11)) (q (w 0x1c2417cc9bb0b0d 0x29b445880af1326 0x17c4f189b50f36 0x2a443e5405f87d6) (w 0xc06481810e815f 0x1d22184ca170dd1 0x5dc38483559596 0x1ef455c8586888b))) (q (q (w 0x10e420f87090f82 0x1ed2225c1470876 0x132a286c147071e 0x196435e868b0952) (w 0x175451245918776 0x171e29682d113c6 0x1cac24785910f79 0x11541dd863d02ea)) (q (w 0xf242e387bb0896 0x1d241d6850d0f82 0x264c1d4841f01ee 0xfac469444b828e) (w 0x276c32e848f860a 0x264c20f85870896 0x1e6a225c3a9028e 0x112c384450d941a)))) (q (q (q (w 0x59c04d81128897 0x5e43a486e901ee 0xeec31e817102ea 0x111c0a3899308aa) (w 0x29dc23e872b0cba 0x25743de8437071a 0x26e225895f0f82 0x161c19281bb1369)) (q (w 0x17d223ec421083a 0x17544da81d70ace 0x2c5c0f8850108fa 0x14b43cd824900e6) (w 0x264c3da81470c22 0x112c1c68a770886 0x1fdc3cd447d8136 0x164616889e30ace))) (q (q (w 0x25741c6809b08fa 0x186204dc7090896 0x103c42a80230076 0x22a443083fb07ee) (w 0x128c26586850d06 0x964101402387c6 0x1b0454680c70176 0x1e6c4db8769060e)) (q (w 0x8cc1ef89e3011a 0x264c223816902ce 0x4e401187bf01ee 0x25a43a4817b0b92) (w 0x10dc22a87cb0776 0x124c1b984430f82 0x125c38487bd071a 0xf6c1da403b8136)))))) (q (q (q (q (q (w 0x3dc0bd803b1182 0x8c4b487bf0e92 0x17244c984550776 0x111c3e084370f96) (w 0xe3424987090272 0x8e3de809b092e 0xb4c13c8a8d0555 0x1e6c12482d5134a)) (q (w 0x8ce384803b8f6a 0xe344f189d308ee 0x8c26c84d70136 0x274a011c02307b2) (w 0x103e01183b588e6 0x47c0be82b702d5 0x25a436087b50e92 0xebc292895903a2))) (q (q (w 0x29dc24c83ad0752 0xe344c984550776 0x1f04218809b0f96 0x29e402f87bf081e) (w 0x8c3cd8a6f09de 0x47e29689e305a2 0xacc3da84110e91 0x17c43058281055a)) (q (w 0x1a14341886510f2 0xf7c2ed84a30996 0xeec3cd811f06e6 0x1f2c2e4838d08aa) (w 0x103c3e084310136 0x47e011805f0f7e 0x23320a5c14b0e11 0x1cc2038b6b0196)))) (q (q (q (w 0x1d220b5c3ed0ed2 0x2c7407882b792d2 0x7c40b58401150a 0x1ed4384824900e6) (w 0x1d0c3e0843108aa 0x1efc207811f0296 0x1f2c296802300be 0x52e3cd83bb0136)) (q (w 0x5ac58b804f16d5 0x1e6c17d870900e6 0x8c0a589b50f6a 0xf2453b4023823e) (w 0xe3408f80230297 0x1af434581a08047 0x8cc4bf411f8bae 0xc3c35e8975068a))) (q (q (w 0x1efc2ea841d0bae 0x110c3de80810872 0x274c3dd847308ee 0xeec26b84d907b2) (w 0x1f2c2e4838d1326 0xada0b5c0230136 0x8ce09b870901ee 0x264c3e587c10baa)) (q (w 0xe3424983bb08aa 0x8ca15bc16b0136 0x93a119c5d508aa 0xeec1198a770752) (w 0x5ac3e0838d1326 0xadc2ea809b0f96 0x8cc08f87be8467 0x8c2e484550776))))) (q (q (q (q (w 0x26c3e5816b0f82 0x1eec53687bc823f 0x10c421d84370f7e 0x264c0b587c1023e) (w 0x52e1c6814a823f 0xdda0b5c4a9099d 0xd3c20380cb01b2 0x52c1f58769064e)) (q (w 0x107c49c85868297 0x1eec3de83eb0296 0x10ec21b87090f7e 0x161a0a5c9930862) (w 0x1efc127841f1452 0xf1c3dd84330e12 0x264c2398a770752 0x52c3e084d9071a))) (q (q (w 0x10e446d87ba8467 0x135c26c82330f7a 0x52e4c9814b0f82 0x71c3cd8b170f69) (w 0x156c28287c30d72 0x1acc432869f11d2 0x4dc2da85d70d6a 0x5dc31e41378b92)) (q (w 0xf6437487c10467 0x1d242e483bb07b6 0xd4c09b824f81ee 0x1da4187896d069e) (w 0x1f2c1c6899308aa 0x47c3e280230136 0x93c20f41378296 0x8c0a58993026e)))) (q (q (q (w 0x1c2422a809b0f96 0x1340468166826f 0x1d2407b841f10ee 0x1c240b8811f1326) (w 0x29dc2548447026e 0x1a2c265838d079a 0x8c31e85d70d7a 0xeec04d87cb0b92)) (q (w 0xd52026c14b08aa 0x1ba41ef81770752 0x131c31e8709009a 0xe344c984550776) (w 0x8c04d87cb0b92 0x2282026c1370296 0x1f9c07b88770c92 0x1d9c01d87c2811b))) (q (q (w 0xacc304828510de 0x2343a485db0d6e 0x21e409b838d0f6e 0x274c223843d0d66) (w 0x1cac2ef89bf0f7a 0x135c26c89930856 0x1ad4432804d0f82 0x1f140a580230bae)) (q (w 0x26c3e585c9023e 0x1f0201dc70908aa 0x1af434581a1076a 0x1efc04087bd0bae) (w 0x1724011814b0076 0x11541dd809b0f96 0x127c25483548047 0x1a5c56087ca8077))))))) (q (q (q (q (q (q (w 0x8642cb84fb0c22 0x7c42c281af038a 0x1f0c3e284eb097a 0x1e6c089819b0492) (w 0x12fc3a482b307b6 0x276c3608a77096a 0xbd41ac835700be 0x100c06a80cb05d2)) (q (w 0x107c24f83ab080a 0x2c44dd82f91162 0x1e84026c3eb0046 0x6443da408d80e6) (w 0x814201864d0146 0x133443783bb08aa 0x92c036831b09a2 0x2c3c39586e902ea))) (q (q (w 0x2d0c52c865f123a 0x1af43e588790d16 0x10ec2eb89e70d66 0x1edc20b808d0f76) (w 0xacc3e2805f07d6 0x13ea04dc9db0e12 0x100c17484f50e52 0x13343fe83a108aa)) (q (w 0x17c395817509a2 0x1f0c3db8b4307d6 0x2c63e5814713b6 0x29ac2b2857b0d45) (w 0x1ef455587c081ab 0xe141bf82f10996 0x47e17487cb028e 0x1e6c09bc5470e19)))) (q (q (q (w 0xc9c0c4414b8776 0x3441ed835d0b0e 0x1cac15d86e900de 0x1154232817102ee) (w 0x1c240a584cb09a2 0x1a2c3e581470ed2 0x34642985d70d7a 0x1e6c5bc82490f69)) (q (w 0xbb406887c10ebe 0xacc306857512fe 0xba427888530f96 0x1f04058870881a3) (w 0x17842d3860d1556 0x1f2c0a382b30c16 0x1a2c35a885d10a6 0x151c3cd40b18d7a))) (q (q (w 0x2c406887bc8297 0x2c627885d705d2 0x13d427d820901a9 0x197c3e387b70162) (w 0x182c2f085a70c1a 0x175c35a885d0566 0x120457840b190a6 0xe0c1c484cb0f82)) (q (w 0x47c3de84f50ab6 0x1f2c42c80b103fa 0xacc30585a70bb2 0x1a2c35a885d1152) (w 0x2c642985d70d7a 0x114c3a481230e55 0x134c24f84a908ca 0x1d22068c43709a2))))) (q (q (q (q (w 0x3560bb8445097e 0xd8454289090f69 0x51c19280730476 0x14b43cd87430e12) (w 0x1844194870a823f 0x20f457f8a050b16 0x1da42eb852d023e 0x51c19285e507e2)) (q (w 0x1844446828c823f 0x35434580d08247 0x1ba41f885e50d7a 0xf6c27b8437023e) (w 0x2b3c3e083bb0046 0x14b459a807306c6 0x1e6c02f865d0f7a 0x1c244da8147064a))) (q (q (w 0x8c5a58a7681a3 0x48c302859f12ae 0x1da430887ad01ab 0x1ed406885670a5a) (w 0x12fc2608a7681a3 0x48e07d86c0823f 0x1ed40b3c6110f59 0x184406a41898ed2)) (q (w 0x159c2a081890f6a 0x3dc44740d58ed2 0x7161c787088313 0x22ea10cca8506c1) (w 0x944310424f80d2 0x7160e28146856f 0xaee07b811f083d 0x169435988790161)))) (q (q (q (w 0xbe606586c085e3 0x25da194c9bb11da 0xda43e6434f92ba 0xf644af84dc86a7) (w 0x1c221aac7c10ebe 0x51c21b87bd0652 0x184428687088653 0x1ef21abc7690f6a)) (q (w 0xc7c21b832912ba 0xbc41acc147064e 0x3543e189db01a2 0xdde24f83570e92) (w 0x7163e081c50f69 0x12a4178437786ee 0x3543e189db01a2 0xd541ac83570e92))) (q (q (w 0xbc60a3831f06ee 0x12fc20f88c10245 0xd56046879a8247 0x134194814b12dd) (w 0x10dc3de870912ba 0x52e0e282f1028e 0x1acc43c80b10f85 0x276c068814b0bae)) (q (w 0x15b408f40b181aa 0xbc40a3841f0bf6 0x51c07b87088653 0x1ba21abc0b10e92) (w 0x1cac032898d02f2 0xd5c20f8491023e 0x1ed430882f1028e 0x52c2eb86bd0d16)))))) (q (q (q (q (q (w 0x3544ed80d1038a 0xd3a032c0b10e92 0x51c03287bd07d6 0xd74327832880cb) (w 0x1c2403780f7021a 0x1cac4c6817102f2 0xf445a085210f7a 0x1d24032812314ee)) (q (w 0xbc419c81470162 0x1af434587b50c22 0x3440e2814b0bae 0x1c22032c0d513b6) (w 0xbc40e280650076 0x23450c4065828e 0xda4178879b0a8e 0x19406a87090792))) (q (q (w 0xbac3344065828e 0x2c629a80b4811b 0x1cac05aca690f69 0xef4265845508ca) (w 0x10ec3db8a6b094e 0x156c2f580650f76 0x1c31c81b081a3 0xd341a280210072)) (q (w 0x11843b583e707f2 0x13d410480d103fa 0x25d442e87b7166e 0x22a452686bd0d16) (w 0x10ec29985d70d6a 0x182a003c0650f76 0xc741a284c90afa 0x192c35280c30006)))) (q (q (q (w 0x189c330863b0c5e 0x181c1d283448007 0xd2201cc4a7077a 0x192c000801f063a) (w 0x119401c86610006 0x13ac046850311fe 0x293400385a70b5a 0x10343e387b712fe)) (q (w 0x21e435a88a9028e 0x175c35e89750d66 0x10ec4ed87c30a66 0x1962000c0650f76) (w 0x14cc26686871226 0xef426540038876 0x117c4594007894e 0x9d443288790bda))) (q (q (w 0x279c35b86b50d66 0x2caa00fc5db0bae 0x24124828b0536 0x240c4e1403980b6) (w 0x1da412489f6811b 0x21e10d80868187 0x346395818b1385 0x256c2eb849f15cd)) (q (w 0x172455087bf00be 0x26a06ac0650f96 0x13458f849f053e 0x1efc1f5895b009b) (w 0x1f2c23580d50862 0x394027804700ca 0x5c40c087490222 0x16c0e8808d1386))))) (q (q (q (q (w 0x4e400880090096 0x18443e5409b81a2 0x1eec168843b0f22 0x270c0c886e90136) (w 0x26e04681d101a2 0x175c4ed86c913dd 0x12c02786871226 0x1402068c06505a2)) (q (w 0x1eec0688b0f093e 0x3463b48065111a 0x3563dd82d1142d 0x39424f805f15c1) (w 0x11ac06a8b1d12b6 0x1ba406887cb0b92 0x2400889c30322 0x12c02381d1039a))) (q (q (w 0x2340ba81390136 0x9cc15688e4808f 0x1a3c433862b0502 0x2a7426685af0b52) (w 0x3b43e585c908d6 0x11c3df8147094a 0x26c04681c702ea 0x34602589c4808f)) (q (w 0x1ef428083eb0099 0x10ec21b87bf0f76 0x3443a480470862 0x23402781d100b6) (w 0x11c061872a808f 0x130a023c1cd0136 0x13608981150b0e 0x134046c52d1281)))) (q (q (q (w 0x16c004872b0316 0x16c046404d808e 0x1e443e5409b808e 0x1efa061c43b028e) (w 0x3460a387cb10ae 0x11c06ac9430f75 0x8c270412380b6 0x10cc42b414b89ca)) (q (w 0x1dec3a48123038b 0x1efc0a387cb0226 0x16c004809b15d6 0x103406180d48137) (w 0x276c56f408d811a 0x1eec0da843b161e 0x9244a1814d03ce 0x3e408880e500be))) (q (q (w 0x44254808d0f7e 0x4e4023805b0012 0x6443748903009a 0x4604d81810e92) (w 0x1c22023c3311625 0x1363dd832706aa 0x26ec17e8023026d 0x2363cd8a9f0d82)) (q (w 0x23404dc0730f35 0x1b040658300811b 0x36451340c3898e 0x30e1f580c301ab) (w 0x161c072c0670dcd 0x36420540c38186 0x30e4a980c28247 0x161c082802b133d)))))))) (q (q (q (q (q (q (w 0x175c36886b2820b 0x70a09bc05f0b92 0x1a0c34388791226 0x5d425482b3099a) (w 0x4dc3e58b430e56 0x43a09bc45500be 0x1b7c36080cb1392 0xfac4ae80d50982)) (q (w 0x1b0209cc1050e92 0xd2406a82e91606 0x47c15d86df061e 0x27a0a6c05307d6) (w 0x2ec0938163048a 0x259436080cb0dde 0x1ba40c0805500c2 0xe643958a170f6a))) (q (q (w 0x25d40a68369091a 0xce421d85d70d7a 0x8c02f83eb0ed2 0x1f2c2e481050e92) (w 0x26c3dd40238272 0x13404640618046 0x18409b843b0f76 0x1b0406588ed00c3)) (q (w 0x1eec02680690137 0x27e32b8402809b 0x127c1e2817700c2 0xfac02a86df0dd2) (w 0x13421d805f00a6 0x15406a809a80ab 0x30c3e0405587d6 0x5e404f405580aa)))) (q (q (q (w 0x10c374803b078a 0x231406586c113ca 0x10ec011812311da 0x1d2406187c1009a) (w 0xfac1fa805f00aa 0x62c08a402380a6 0x8c2c387b501b2 0x64418489028077)) (q (w 0xec39581150f6a 0x8c2c3805f01b2 0x64412680a28077 0x276c54585d6809b) (w 0x1154182843b02ea 0x1cac4bb84070f82 0xec3e58b431572 0x1d242c380d907d6))) (q (q (w 0x1eea01dc05f01ee 0xee07c803b011a 0x1ed406c80110d81 0x8c54f81110f36) (w 0x49c52240238076 0x15601187088077 0x252a02fc1291489 0xe5418340618b92)) (q (w 0x34c388402d805a 0x862046c7bb0e66 0x252204dc23b064a 0x298a04fc8170fca) (w 0x142a05dc2790422 0x1c52061c1bf0606 0x177206cc713014e 0xcca082c3e508ba))))) (q (q (q (q (w 0x14ec1b04123819e 0xd92093c2e305c2 0xa1a09bc2f507a2 0x73c150413984ea) (w 0x142457987710a46 0x14f427781b90062 0x23a41c18386829b 0x25d435a88650626)) (q (w 0x58e2e485d70d7a 0x70e42882271165 0xea108c53914dd 0x36c091403b84b2) (w 0x86614a8b328247 0x213a0a7c181029d 0x69c38f421b8c2a 0xa1e070873084b3))) (q (q (w 0xa3214dc3f11121 0x2ec4ea428d8c22 0x4e62a581388177 0xcba14fc54d0d51) (w 0xdec2a842a18c2a 0xbc621489f08577 0x26f217ac2ed114d 0x184414941f583ea)) (q (w 0x204429888408527 0x160439f87708603 0xc0e277814d0062 0x1d620e0c1c1024d) (w 0x20ea182c75b0a5e 0x22ca183c8410a5e 0x156c2ba88e910f6 0x11c425888a316f2)))) (q (q (q (w 0x14cc37f87010e22 0xde430a824906d6 0x1c8438280810e32 0x27fc3884309814e) (w 0x8c438d85310c2a 0x1fec14a88310092 0x23c2189c7050cca 0x7a40f883130082)) (q (w 0xc2433281b90ff6 0x20429687050e16 0x1f6a184c7090dce 0x14b43e885310606) (w 0x702181c1b90eda 0x15c40eb41c18b62 0x7c40f682290382 0x9fc0dc830300e6))) (q (q (w 0x226a0e0c76d0a5a 0x218420980e701da 0x1cb423883f70cce 0xba418783510702) (w 0x14cc09a811b0fa2 0x1f843da81c10fb2 0x29c04083f5098e 0x1b9c21683e30b9a)) (q (w 0x86c373411b8612 0x7d441889e2826b 0xb4c16a80bb0796 0x4d452586150492) (w 0x1b9c2968783032a 0x6d454c8a8c826b 0x8a60fa82d08383 0xf2c1ea81c10406)))))) (q (q (q (q (q (w 0xb4c16a80bb04f2 0x1e0c0ca86150492 0x2ee09a86e70a5a 0x65405d8615127d) (w 0x4d4373852d0f06 0x1b9c184811b0436 0x2ee04083f5081a 0x6e433280491269)) (q (w 0x236a08dc4ef093a 0x233a09ac615032a 0xc0e0ca81350882 0x1ab2184c3cb0771) (w 0xc4e2778b5f0372 0x141c015858903e1 0x2d7c0dc8313029a 0xaea0a6c11b09de))) (q (q (w 0xdbc058874d05ee 0x29c40b42f78a1e 0x1f4c05d87d48627 0x83e06b820e863b) (w 0x21bc11383a1053d 0xca64f388b30996 0x1ac2197c1790de1 0x22ba199c0f301f2)) (q (w 0xd162ea84ef0a6e 0x18442b38a3113dd 0x29c04788188693 0x10741e78334869f) (w 0x16cc1b484dd0a26 0xe8c10043358b7a 0xe841cf88b28403 0xd560bd898886a3)))) (q (q (q (w 0xd5e40f80bb1051 0x28621acca330699 0x26ba1b5c35b0722 0xd5a1b7c8a910ba) (w 0x41c35384e30f16 0x6543f0435780e6 0xdfe06b811506ef 0x1ecc03985150f95)) (q (w 0x2043cc8301060e 0x119454e43818e42 0x3bc3a08761145a 0x1cc38189b313ee) (w 0x1ecc08d82491472 0xf8c3cc83810f96 0x1c84040852d0852 0xe063f080bb1066))) (q (q (w 0x7c4408821706bd 0x1b41dd833f009a 0x5e434286fd0342 0x2f430d88ab1152) (w 0xc3c0738a2d162a 0x10a41f1892710aa 0x128c040852d0b9a 0xe0430b87b30492)) (q (w 0x20cc3a084650e42 0x6dc031404d8176 0x43c3b086fd0c86 0x2f40b8817502f2) (w 0x1a0c30d898d0f96 0x13433888611152 0x20429683e30e82 0x185c3d988330946))))) (q (q (q (q (w 0x13639080bb0702 0x18e3cc80830f95 0x2bcc0e38b171471 0x1f2c48f829704e6) (w 0x39c03187610566 0x1ecc2518081021e 0xe0430b804d0316 0x1b6433c862b0e42)) (q (w 0x18e05d88330cee 0x1c8403180d30f95 0x2af41834063809a 0x7bc0e88039145a) (w 0x31c06986a70d22 0x21540738b3b021e 0x924026818b00c6 0x128c1c086170f66))) (q (q (w 0x2ec41984290f32 0xe639080810a5a 0x2b1a026c1bb03e1 0x3cc3484063864a) (w 0x11cc44940c781f2 0xd5c08a41bb87da 0x20cc3738377021e 0x76c3f0430781b6)) (q (w 0xc1e18384c70f66 0x36c06a80291699 0x28e40a6830086af 0x53618387990a5a) (w 0x2b540f8858f160d 0x271a180c547138e 0x27ec2a38301064a 0x2c7407c80c7036e)))) (q (q (w 0xc1c40f80391052 0xba433d430180e6 0xd8421b84650776 0x1ee42a3883306c6) (w 0x34c3a080bd00e6 0x1a44193841f093e 0x20a406b80c70192 0xc04183881f0072)) (w 0x603 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139536062130692181),(1,30528956037008634526900256),(2,32039854985043497655459884),(3,12986944727638820380745),(7,119860593524869),(8,869293695471657095),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,309520072581292062641740251164),(17,118211795648665),(18,124521868339641412000743429),(22,116561655931021),(24,70126147164364328548991125),(28,138546787311701),(29,968376734893375635),(35,1040449725516660871),(36,1040433780048076967),(38,8560320671284265549957),(40,59847953106111429574983815),(42,14430150836),(44,1044945627757289607),(47,8080642276071874658451),(48,208915598770236),(49,70126220901798828529885329),(50,16980189364),(55,810732054760718352),(62,62871559003799854209179781),(63,7563957791726800871560),(64,6980034645),(65,58337349278957948676317332),(67,918838238302544004),(68,389300641935232441916208542080267184160785),(70,109961162588188),(71,16980287575),(73,67),(77,574474001627504458328219648134),(79,13872978480699768766548),(80,9335115478366401601705),(83,16979255381),(84,563003285574426697),(87,9298010292442213613656),(88,127008962699471),(89,1153060607929049303),(90,1139540462862237853),(91,8412530547011919970436),(92,9335065917328211648672),(93,15100207189),(95,1013432525396541599),(97,8707894651364148945029),(99,9298127371192272715900),(104,963869283283828767),(106,959382179619610757),(108,139102583947416),(114,10268778629),(116,17248821372),(119,77378373745318368619258009),(130,15385147559110341468186),(141,8560329707622189408425),(143,1004420928095289503),(144,959377231817392261),(145,117110136283270),(147,69822882403525879189782660),(149,89620802142363),(150,1026906483994468380),(151,1153060607593291949),(152,1013428127148531847),(154,1013431975439507609),(155,1044952225297277064),(156,490926998093676572),(159,1153060607526084765),(160,1139516821349040304),(163,16980295860),(165,1153045214564614304),(166,76169706148595573382414441),(167,7121204408210355814535),(168,9334921795542260662431),(171,513182367407178995354247729794216108826694),(173,103366241173637),(174,1139490979067232343),(175,9076811512392852299977),(176,139102583783509),(177,4612154441172314038342),(179,1139536612759576738),(181,4612122918174146691103),(196,968380033428299912),(201,1153045214564393105),(206,1040437628137422984),(207,8264902537481343279200),(208,12986944727638820446288),(209,126457260540009),(210,1153045214430617760),(212,1044962120633180246),(214,125908377215139),(216,160531650748420),(221,1013430326977274009),(224,4706086068665775854495779962298521),(225,210015110283311),(226,563007133865025567),(228,4501501007125659033647),(234,240188780772721991280060792854),(235,126455515504774),(237,8265100717857529208985),(238,711654512695975969),(245,633895426224322524335742435504),(249,1751958533056086060),(250,70126220897294129323958441),(251,12819210398),(252,1335399),(254,7221379649562506723196548432937037),(255,16980123811),(256,210015110160455),(257,102266259734690),(259,107598678058756990325727277),(263,815244452025278597),(264,1040457422299537541),(265,1139536613296570549),(266,99517749108884),(267,108312969576589),(268,869294245831614633),(269,1013420430030348441),(274,13208337187768711503919),(276,574468863360725207475641720937),(281,287233524764600933984390864913),(285,1040449724912705683),(288,77380033916260054220111972),(290,106115355779234),(295,7785431311701242953865),(297,7379458821941807874076),(300,9445872497403442348197),(307,990910129817165977),(308,107603142224867673034735684),(311,9445872497404247711892),(312,35062649221489628862210087),(315,126035017979635242799349786),(319,1031423831812808851),(323,1044961021927006341),(325,869298643609600157),(326,9335083936125573103778),(329,76472675527316920062967965),(333,1108009218089869447),(334,9334921801041160978591),(335,4095636594410358423596),(336,8301904127414055993503),(337,1908937),(339,42539210835689464714122129626433781792),(347,15237560078127516311578),(349,68010121102126211715899494),(360,126457260441705),(363,1044958822098567304),(364,126457260212329),(365,1031441426146336915),(366,32039670540121858879045636),(367,5132006767728730303067908264353938),(368,887298196832829572),(369,896305396087570564),(370,74357129229031411410845828),(371,124809201172684),(375,6494042136800291659911),(376,37782510954693660795731988),(377,1026930671908069381),(378,1032473428561973812063675949092),(379,1040457423105220809),(380,7859123707455835521156),(384,9298064336191860449404),(385,9445746396065462493337),(386,1035953269224841246),(387,1135024216233681020),(388,8781663611061588770958),(389,1026937276696404133),(390,1026937276964839556),(393,1139536064278200407),(395,17614360247762339142214889415664353284),(396,2150158273188931589491075288940550),(397,106389051190796770332639261),(398,123709421158592),(400,127007486189734),(404,34897276692588713953826813395764640456434419974188),(407,7379346201161308053533),(409,8265109703064537825376),(410,633901168695811224612172914893),(411,70126184003803232857030790),(418,1040457422434017446),(419,8449622213886123122823),(420,9335083933376794034340),(421,812120101421584151194838286344),(423,139103656788055),(424,210015110176847),(425,123160269267102),(426,67103463518287554891948182),(427,959366236701008005),(428,446492340707023092042776690827149491904520),(435,15053020595190753755202),(437,70126110248358183530209478),(438,122609909473438),(439,1032473428561955796015093415956),(440,932334193106534532),(442,1139536614907257008),(443,1135030811961270396),(444,1013416031178530973),(445,119860593524899),(447,76170628485790461626196092),(455,1139534415212847257),(467,1153027619224346784),(472,131406069620886),(475,131407076188351),(479,106389051217824415813468177),(481,106389051190801168647585809),(489,36876296218843253006073888),(494,109961364054101),(496,4612208496464282501208),(508,12544200349672429617172),(510,1153060607593242805),(511,7822230220958086635652),(516,711652314142883973),(524,1022569908321500267456127115302),(527,122060220711062),(530,1013428127551529110),(538,102762421346446116274118676),(543,1891562427138105370),(548,74357203016031898994720918),(550,905311496300576903),(551,120410818699412),(552,9445795929614452318384),(555,12986944727089064615968),(557,12986944727089064181789),(564,1153048512093036720),(566,9445746393866841956512),(567,9076843046387410395302),(577,1013428127954018461),(579,9445746396616157724832),(583,1031442526463271045),(586,8265145769249046364316),(587,1135030266232471708),(590,1044961022799421613),(597,1026935627428962436),(598,63473172402018691619650015179443634207),(603,905319743711641736),(605,68010305569537258440245382),(625,959376683940782227),(630,9445795929614452129967),(636,107598714970261185723138084),(639,20771540433842114880613154476613959702),(640,122060220457095),(644,74659729681894429093699748),(649,138003609215111),(650,69218419633349396719222920),(651,13208364209916567396422),(653,1139538264174731440),(654,9335065917328211706009),(655,9445795942258902958247),(656,139101979811997),(658,1071984270166769830),(659,139103724937380),(660,1026937826452086931),(661,8781690632659889864870),(674,15638241481),(679,1040442026653720711),(681,1139536614974202025),(682,1139510222534189209),(683,9335083936124767641736),(684,1711506404651393116),(689,8486484173537817460935),(695,7121231435306550722696),(697,1135037413527748780),(706,131407076245678),(710,1108012517094449353),(712,9335007376581644943465),(714,9445795942808659026095),(721,3837368674277936144404),(725,87971199090823),(731,139098422173780),(751,14020088509750529450013),(755,125357748912233),(761,58337607564905675761115289),(782,9335065917328211648665),(783,1153027620096827559),(785,1842008532686258180),(786,69822882543159460287029401),(787,14352044320389790793794),(788,15384998937023700566036),(789,3547447),(790,1573027),(792,74357203016034095333597334),(793,3547421),(794,3547423),(798,35062686128491324949266464),(799,1819512527466643500),(800,1842030525603495980),(802,14942340130748496445506),(803,6678482547141717557264),(808,96768164659336),(809,1108003720128938134),(810,15237560095721581633618),(812,206715166040137),(813,180877448249432),(814,14228553845),(817,815235655193903188),(818,1031430430090764457),(821,3514709),(823,1693417238344433737),(825,3449175),(826,56630687998025),(830,1026900988382969956),(831,900800198816596040),(832,954843394345042004),(836,36875816589985437895344160),(837,3514721),(838,105562915258500),(841,7895967656007152246870),(842,1035908187637710950),(844,1032474637598514425730978979908),(845,1139536614907412668),(847,3383655),(848,3449191),(851,9297920205609078169724),(853,87971199107205),(855,83572682702980),(856,1008886589873487968),(859,563007134200692796),(860,1612345298226036774),(861,869298644079050780),(864,98965845491844),(865,657604719426961424),(867,126035128817741066922393660),(868,138003139313814),(873,4280108547545120710678),(879,122060220211335),(881,1612349146651205670),(882,13490004103),(883,168),(886,1008928926910234782),(891,6678505071188846551193),(893,210013029638203),(903,66498779337645340180627590),(914,15385147562958430838861),(915,7121258459653295325332),(919,76472970819349935096955080),(927,815247201408360596),(930,25636487227),(931,120960709206212),(934,1040455223679312073),(935,711649014467035166),(945,1335444),(946,9445746396066402181280),(947,126035128849273411341033549),(951,37782769222625340372484128),(953,12148039837),(954,76473118393301974413525168),(955,6678284360167790911561),(956,869287647755051080),(957,810735354369990788),(959,70126110207819738898407560),(961,127556302217379),(963,1013431426489106595),(964,99516809379987),(965,968373436425642131),(967,1013416029299310728),(969,122060220711091),(970,1031423831812767891),(971,4624919275725802233863661182189600),(974,130302598054029),(975,108312164221061),(977,4361203391989789400602839052197981),(980,117660629925973),(981,126459139588201),(983,59155838735741774843885306342414114884),(984,60755163984163913778397318),(988,1013420430365892744),(999,117661972889689),(1007,1139518469944688740),(1009,1720563080050171935),(1010,15302557813),(1011,1013428126947205273),(1012,139103254085719),(1013,68916188124400893555818644),(1014,1026930676807311390),(1015,71637415128354257066598598),(1016,1026937276695650388),(1017,869287647956467848),(1018,1540282755446382614),(1020,68725315903519),(1021,869296994543542434),(1023,117110136397977),(1024,1153045214564942031),(1031,9445746386167710089369),(1038,869299742987010207),(1043,77380550686333686760472748),(1048,869298644079460514),(1051,70126147101307335890870441),(1052,77380550686333686760734924),(1055,9445602263832338890911),(1057,9445602263833949544608),(1058,2150170653798176453410861072367660),(1059,116561655111769),(1060,9076811512392852299911),(1061,123159665180761),(1062,123159665344601),(1064,210015110283326),(1065,210015110283295),(1066,12617996333166656921622),(1067,563007133932249119),(1068,210013029818430),(1069,702645114417979425),(1070,3416421),(1071,869294245831483545),(1072,3383639),(1073,210015110307871),(1074,3416445),(1075,2535603292888472296343975930331168),(1076,2535603292888878138225496202870864),(1077,2535603292888878138225496202870816),(1078,9445872506202488479932),(1079,33551491928950896100589612),(1080,67705712652168438530211936),(1081,1013432525396541470),(1082,12617996333166656643094),(1084,3383679),(1085,3137917),(1086,139100368904339),(1087,7822108621017824526366),(1088,8449599694788474871961),(1089,959382182840926341),(1090,959382182841196677),(1091,194071185047614),(1092,130304208502884),(1093,1067469668241670228),(1094,1139516821281816738),(1097,990909030104211609),(1098,999917328669024391),(1099,274854729019115366590001463342),(1100,869283249036984350),(1102,262470492037476332793191841836),(1103,7859128224801036189853),(1105,9445795938959898312873),(1106,64987179143083960426365063),(1108,3416405),(1110,240188780772721991280061104160),(1113,210015110414430),(1114,1139536611954204825),(1115,115465033841591145481297942),(1116,990909030104408265),(1118,210015110414398),(1119,1139514621721690274),(1120,999917328266420359),(1121,869283249036443676),(1122,84122639433756),(1123,88521223381022),(1124,990909029768831124),(1125,1153027620096778400),(1128,1139548159443697773),(1130,900804048113533000),(1131,1153060608197492924),(1132,9298059812248247607377),(1134,125907840344228),(1135,262470492037476332790507159556),(1136,103366240968851),(1137,117110606307475),(1138,1153027620231151785),(1139,7933005284632488460420),(1140,208915598770268),(1141,9445872513898734166197),(1143,6678284360167321051165),(1144,6936791013417500614790),(1145,139102516584605),(1146,77379554359460933263442077),(1147,1044947826982305928),(1148,8560329678483520364679),(1149,1153060607593390268),(1150,1108005919286091926),(1152,1134990675491397717),(1153,98966852280416),(1154,954851641957023828),(1155,963858841211764822),(1156,1044941227764777096),(1157,1153045214564942025),(1158,88521223381088),(1159,1040455223410835663),(1160,1153045213960839328),(1161,3449209),(1162,1013416031782666409),(1163,8781695141207319584934),(1164,968373436022988947),(1165,761199057473577093),(1166,210013231210558),(1167,210013029646387),(1168,609136625549358421578226147490),(1169,9445872500154973159629),(1170,8560329678483520290951),(1172,1108009218089869462),(1173,8781695137908314874032),(1174,77380587633839737786450082),(1175,37782916796577929780437024),(1176,8560158544446727987336),(1177,1153027620230996128),(1179,115465033769530252841173014),(1181,120960574726291),(1182,869294244422164616),(1185,905329639316308104),(1186,9445872482559699689625),(1187,8228180212511533465736),(1190,14020520895449146540148),(1191,869298093920936096),(1192,905311496569036933),(1193,10268778631),(1194,68916815457832183499653268),(1196,71939646596761015184359593),(1200,2535603292888472287334577115463712),(1201,9445872500154503168160),(1202,549710364806472495737670254724),(1203,609136020496080754009288392838),(1204,4612122918174683955231),(1205,103366241001619),(1206,8043748802220925706402),(1208,1026930679088848965),(1209,87971199107207),(1210,3514697),(1211,120960574963845),(1212,7708157486397560741648699153154068),(1213,262472608284849956900372332588),(1214,117658348167263),(1215,1026930678283542597),(1216,8560329705974398263431),(1217,14020592917858611003484),(1218,869283249036984348),(1219,59157542297214160414181783057531052100),(1221,9445764404416926318761),(1223,309520072249196622820569219104),(1224,29319845722928921512034336),(1226,7674606730971398152334),(1227,1139527817807241369),(1228,113260906021007),(1229,905316444572688532),(1230,954849988260298775),(1232,562998337772101663),(1233,9334867748498441519252),(1235,1026924081684324520),(1236,120960574455955),(1237,1026919682832375940),(1238,1108009218089869510),(1240,75566055071195379099197599),(1244,126455716831366),(1245,990909029500002437),(1248,887312492832915590),(1249,91819959591047),(1253,869291495843684413),(1254,959370086870941849),(1255,869299193498804257),(1256,1153045214095073440),(1257,123709689569460),(1259,633901471001066598317803561132),(1260,56497382744171945496208457852261122116),(1262,4612154441172850802717),(1263,702645113142878293),(1264,7416455908276235919513),(1265,125357748813929),(1267,563007134334910526),(1268,103366240837765),(1269,12986944728738130272273),(1270,16913170549),(1271,1153060609606852796),(1273,126459139260521),(1274,959382182505652377),(1276,124807187701924),(1277,124806717800596),(1278,968391031027835033),(1279,9445804948359787126960),(1280,87971199082632),(1281,1013430327111630998),(1283,62871559003799854343397511),(1284,126457260343401),(1285,127555161366691),(1287,117658348609669),(1288,633901471001080129457650786476),(1289,9482639885309171630216),(1290,287233524764582917936613949469),(1291,4612154446119847567377),(1293,1040455222470705287),(1294,8523332621290513662121),(1295,33249297426094277888819238),(1296,529892744379672652772230889500),(1301,124825391327876395779563582),(1306,959372834039341206),(1307,135802303979668),(1310,107600485893721058859302980),(1311,8458230324885248585012813404741700),(1315,968373436358566035),(1316,37782510954696409776373792),(1317,126459139653737),(1319,1026918033095172228),(1320,2352999702804366491168060356165652),(1324,210014103674911),(1325,37782990583554224618643488),(1330,968387732626989206),(1331,77380587377131809441857695),(1336,954875284611965077),(1337,107598678076773038438522948),(1338,119860593524888),(1339,119860593524916),(1341,7416311779893550694533),(1342,125909249401001),(1344,13023950806876435439698),(1345,8560194582591139094664),(1347,9335119979764321132676),(1348,12986944727638819995679),(1350,125907236135081),(1352,851249056029835352),(1353,5192871331931180512407868379775136),(1355,76170591758968490734878868),(1361,633901772974222057194904617112),(1362,8560329699926614810760),(1364,8412674679794329354372),(1367,940872213290279995358088757317),(1368,1134993975838253151),(1371,309520072249196622818757050399),(1373,7416311777694326096007),(1375,14942340134597927993410),(1377,1062977069368344687),(1378,7822068058931142991945),(1380,869294244891959444),(1382,968391031363379333),(1383,70126110207819738898301060),(1384,29319845722928921511714845),(1387,1108003719927685270),(1388,77380587620352029118341288),(1390,1067478469435760772),(1393,287233524764609941183981158429),(1394,135802303979684),(1401,1031427680908943508),(1402,905323041642455173),(1404,1693417238478651465),(1405,77379812613877415105822880),(1407,1153060609606852828),(1408,8302025743298712903840),(1411,8781695141208057897161),(1413,1013428127551135879),(1414,109961364054103),(1415,106389051217824415410806801),(1416,1013416029299327124),(1418,869282149525799060),(1419,905329639316308121),(1420,70125113998060368868745369),(1421,1013427028241260745),(1422,905316444102901908),(1425,74357203029547646484463766),(1426,6235715653377287422097),(1427,117112082899092),(1428,1108007568553951367),(1430,999917328669073543),(1431,2535576054278599099717986134999084),(1432,1139538264443338916),(1436,8560081976655523029127),(1438,6678284360168126455881),(1442,1153060608197550268),(1443,1720442134777831503),(1444,9335065929424987136153),(1447,1720443784515035223),(1449,1031442526463664276),(1450,1139534415078629529),(1451,8301904120816382148741),(1452,761196308224704657),(1453,107598678058758090038738980),(1454,123158724812887),(1457,65894242622850078675615876),(1459,1139516821281841314),(1461,905332389907341448),(1466,815235105438089244),(1468,9445804946159153053865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677233 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7e08887890d4d 0x1f845588ae30d75 0x31c083837f1066 0x20a40b8835f01ee) (w 0x10e40a685cd0072 0xc1c40f83011022 0x1e2c353435f84ca 0xe4414835f022a)) (q (w 0xd621afc307103e 0x1b435388d904fe 0x204421c814d00a6 0xd66183881f0602) (w 0x62c46c8a150e81 0x204421c85cd0322 0xc040a687e102e2 0xd621bfc307103e))) (q (q (w 0x17341bf810b0cb6 0xc044088439029a 0x207c01c8829018e 0x5361af81b7060e) (w 0x5344198b110fc1 0x20a41af81b7018e 0x536183881f0072 0x44c1bf83771065)) (q (w 0x35c06480c70d4e 0x207c01c8829029a 0x3e422640c7860e 0x31e06387b2829b) (w 0x87e10f839b0ae5 0x21742af820700c1 0x4f400f406190ca 0x116421f84cd0d6e)))) (q (q (q (w 0x10c435e868b1226 0x128c0e1401f8946 0x1ef401187be8387 0x8e21b84310e12) (w 0x1cac037814d0f61 0x5c43dd81750e12 0x81e188834a80df 0x17c2180c3b31071)) (q (w 0x176c2e488e90272 0x173421c8af88273 0xd2e1de84d0860f 0xfe43e182e91519) (w 0x17b21acc023086a 0xd7e23384cb0706 0x48658e812105f1 0x93612683db140d))) (q (q (w 0x2c3a026c06b0099 0x6443a486e90952 0x1dea17cc0230302 0x9ca1bbc1811236) (w 0x1b5c315867310ea 0x218c159837f8db6 0x71c07383770e92 0x1cc58b812103e2)) (q (w 0x1ed412487090a9e 0x128c03287cb0046 0x151c3e080550f7e 0xbec4d541218f36) (w 0x7c419b81d705fa 0x151c1248011162e 0x1e6c090870900e6 0x1dea090c0550f6a))))) (q (q (q (q (w 0x2c543e18249009a 0xfec1fb80bd09e6 0x8c362866711d2 0x14b41f184630b92) (w 0x1ed43fc87490102 0x1e6c09087bd0e12 0x19543e080650f96 0x176c01183e30946)) (q (w 0x1f2c3e081210f7a 0x4f4082404d80ca 0x1a240bb806e827b 0x6243a482b30952) (w 0x8c38480730f6a 0x118c2ed83390f36 0x1f2c3e081210f7a 0x13602687bf00ca))) (q (q (w 0x70413d83550555 0x127c1be816914ee 0xa7c31f88b3157e 0x1343e087b70f8e) (w 0x18443e582490596 0x1e6c38481811266 0x15a42cc40658f6a 0x47c45983d70aea)) (q (w 0x5940b48097093e 0x81449081fb04f6 0x21e4345800700ca 0x176c2f886c50d9a) (w 0xb2c30882810f96 0x24cc2ea80b109de 0x278c16885310492 0x1f0401187690a5a)))) (q (q (q (w 0x15432e804d0f76 0xabc156879b0022 0x1d240c080f70562 0x1e38487b50566) (w 0x24cc1658611015d 0x1e6c3e080230492 0x1d240c0800700cb 0x1ed438482ad0566)) (q (w 0x223411a8240800f 0x184400082d509e2 0x9243e087690f96 0x25fa037c79b0f6a) (w 0xf141a682e9151a 0x42c59280530dd2 0x3dc40e8359017a 0x19403788630e92))) (q (q (w 0x21e44ba868b05f2 0x1ad435986bd1152 0x1e6c01187690bae 0x1ef402687bb0f82) (w 0x1ed438480550cba 0x884161898a80cb 0x2a340e0802d0716 0xb6124856b036a)) (q (w 0xf1437481711329 0x25a404c83bb0d12 0x24843a481fb0952 0x8c3b4802d103a) (w 0x4402687bb0f82 0xb62ed84ef0f36 0x1a241a189cf0d8d 0x218c25489690daa)))))) (q (q (q (q (q (w 0xbc1ff406f8bb6 0x1b4592828b03e2 0x5a42918999039e 0x182424f857502da) (w 0x17c4362887910a2 0x3dc0c082cb0502 0x176c016806f0e92 0x1eec3e080230ed2)) (q (w 0x1c2402a865d0f7a 0x1ed4124852d000e 0x13bc05885d50f36 0x13403289e305a2) (w 0x1f7c1c580a0800f 0x1c3e588890b22 0x19429685330a62 0x1343dd879b0f6a))) (q (q (w 0x2d43e5400780aa 0x1ef423184650e56 0x1543e0800708aa 0x1f2c2b38000805b) (w 0x1c3de802d08c6 0x1062000c0550f82 0x11ac510400784e2 0x14c26881a102e2)) (q (w 0x39c3848975040e 0x1c44b8311082a 0x1ad4432835f003e 0x2d3c2ed86bd0d16) (w 0x1edc4f382b110f2 0x218402687bb0f8e 0x1f2c2e485d70d66 0x43df84a3028e)))) (q (q (q (w 0x225c1de87c10046 0x1a2c1af8b4f000e 0x7c158886510f2 0x279c35a86b30d7a) (w 0x8c3db87c70bae 0x176c2e484a30f76 0x43df81470f96 0x1052016c7c1009a)) (q (w 0x260a017c67304d6 0x15d444b859908b2 0xbc36586d7169e 0x176c2e484a30562) (w 0x42c34582f880a7 0x105436080e70196 0x1c2433988f900da 0x14c42886d70db2))) (q (q (w 0xf041de833f0dd2 0x1edc3e383bb078a 0x1ed412484a30046 0x278c10885310a5a) (w 0x51c3e580a90f7a 0x1eec3e080010f7e 0x13401682d10f36 0x115406589a880a7)) (q (w 0x1a2c00881a10d82 0x8c42886d90e12 0xb4410887b50946 0x1ef401689e30f36) (w 0x51c3e587bb0152 0x1f0402680010f7e 0x314012405580a6 0x824106862f0c46))))) (q (q (q (q (w 0x14313836708d6 0x1a2c1af85f10bde 0x1b5436c887910ca 0x172401187b70f8e) (w 0x158443440258bb6 0x2d3c44b829f08ce 0x8c3db87c7004a 0xabc2ed85c90946)) (q (w 0x2a0426540258562 0x294012845907d2 0x17cc00882810d82 0x128c01187690e12) (w 0x14c43da82490bb6 0xb442778a7d0422 0x2a43de89e30f36 0x14c3e081470f96))) (q (q (w 0xc4402a82b30e92 0xcf400087bf062a 0x1343dd802d0682 0x17cc0fa828a8023) (w 0x1cac1ce87090492 0x2d3c22c846b112e 0x1a1c36b81a106be 0x1d24008802f0d96)) (q (w 0x14c02a82b30562 0xb4429884ef14fa 0x1ed4016852d13c6 0x128c3e585c90bb6) (w 0x1eec00087bf028e 0x1edc3e38769009a 0x63cd87c10046 0x40a3860f12c5)))) (q (q (q (w 0x8e02081d68023 0x425a80d110e5 0xaf42968228804b 0x274c21980bf004a) (w 0x139c0d287bf07aa 0x21942f88455090e 0x1eec140860b0daa 0x86c16a82ad04f2)) (q (w 0x176c37382491266 0x52c3e5849f0b92 0x185438489030022 0x600084c70f6a) (w 0x5aa008c37b12d9 0x1684528402582ea 0x269c122402d8d12 0x147405c802f82ce))) (q (q (w 0xba026c1950532 0x1c9a017c2490532 0x2f40398943045a 0x10dc0018a51100a) (w 0x204c41184650ba6 0x25f43d381db116a 0x1cdc15681710302 0x20844a282cd05aa)) (q (w 0xa64308804d005e 0x25f452440038f02 0x11ac0b882ad086e 0x1cdc00180c7120e) (w 0x6540ed88130316 0x1e0447288cb01de 0x11ac4268ab6809b 0x654483875503b6))))))) (q (q (q (q (q (q (w 0x1cdc14081710302 0x31c02685c9052e 0x2a4c41340538006 0x1a4a02ac2950492) (w 0x36c0ed878f0a52 0x150c41188ef1026 0x8d458b880500aa 0x1cdc02982d3074e)) (q (w 0x1e0402682971062 0x1361248003018e 0x1adc312852f1049 0x1a22029c2810512) (w 0x176c02ac1750566 0x1964be875508c6 0x34c0c5894f0e7d 0x14c2f980650e6e))) (q (q (w 0x1cc4a185471262 0x9243c08b3d100a 0x76c4098463109a 0x18544108003018e) (w 0x1a4c0f84003809a 0x208c13f81b90a86 0xdd2001c2490006 0x20c4000404d82ce)) (q (w 0x196332800080a7 0x1c82037c2990001 0x2660478097818e 0x28614d88490029) (w 0x2be27785350939 0x178c12882af04ed 0x2fe232881e816b 0xc4a062c60f1245)))) (q (q (q (w 0xe440f40d1811e 0xbc16a40ef9052 0x8b40eb411f8532 0x51e25182f08243) (w 0x23220a5c2350b09 0x2c720b2c0db08fe 0x2b8a0b3c0c901e6 0x1cc28a4169886e)) (q (w 0x5b61cb857282d7 0x1b9a0c4c53b0351 0x55408241a18f72 0x1bec266835f0652) (w 0x21e42ed84a913ce 0x82c35e868b0d66 0x175c35a886511d2 0x41623184370b9a))) (q (q (w 0x3ba0aac92d0001 0x5a204cc8290132 0xd7c19440ef8b9a 0x7c43288790d16) (w 0xa0c35a86b30d7a 0x10c435b85d7050a 0x7e23585db0b92 0x6a64f389cb0d6d)) (q (w 0x6d6231846b0e69 0x1c4a0e0c5471631 0x9c1b841d7886e 0x7d61a78824804f) (w 0x2cba0fdc7e91041 0x221c266420588ce 0x83607e8046840f 0xa0414c8ab7012d))))) (q (q (q (q (w 0x15fc19585248423 0x8a60e7846e8443 0x98a10ec21d0ae5 0x2b2211ac257019e) (w 0x2992120c00101be 0x261c000425181ee 0x156254805484e3 0x1b1a12fc25f0001)) (q (w 0x9de2318a3f0502 0x2da13cc00f16c5 0x1f4a05bcaa90b8a 0x13a451e416182c2) (w 0x9ee0e8898103da 0xb8213cc01504f1 0x100c4bb8453015a 0xfc425f89b084ff))) (q (q (w 0xa5e14b80008517 0x2c5214cc9cd0001 0x56c000429b81ee 0x118c08286b682b7) (w 0xc7c1284105886e 0xaae29d891684a3 0xac61698b67059d 0x2161c4830001)) (q (w 0xf5406240df81be 0x34e0698000818b 0x212bc2570001 0x1844097415182a2) (w 0x20744ce8936825f 0x21e4430877d055a 0xb4605387a4859f 0x21343e7821b0e25)))) (q (q (q (w 0x2c5c0e789a285e3 0x153c38980010cc6 0x9243be809f03ea 0x7d620680a705e2) (w 0x1f940fa866f1005 0x438988b5102e 0x7d620680a705e2 0x184453387e30ea5)) (q (w 0x20da17cc0a70efa 0x1b3c4bc43118a72 0x512189c5d10cda 0x51623883130c66) (w 0x20d9c1b30001 0x974000431390be 0x986130800084bb 0x2144c2890001))) (q (q (w 0x36c0004295852a 0x98e131800081b7 0x2132c2650001 0x33400040dd81ba) (w 0x3260648000819b 0x2067c0cf0001 0x38400040d781ae 0x6de0db800081c3)) (q (w 0x212ac2550001 0xa44000428f851e 0x6e60dc80008523 0x20dec1bd0001) (w 0x96c00041bf837e 0xa96152800084b7 0x218ac8930001 0x24c40004329927a)))))) (q (q (q (q (q (w 0xcf64f48000866f 0x219fc9f50001 0x2764000434193fa 0x85610a80008687) (w 0x21a6c8bf0001 0x27ec000434f93f2 0xd66523800086ab 0x21baca3f0001)) (q (w 0x14a400043778f2a 0xe0e44280008703 0x21c2c89f0001 0x2bd4000438795b2) (w 0xe2e44080008713 0x21cacaf30001 0x23ac00043979382 0xe6e48c80008733))) (q (q (w 0x21cecb490001 0x1fac00043a18cc6 0xe9e56680008747 0x2133c2670001) (w 0x1c3c00043ab946e 0x4fe09f8000875b 0x20edc1db0001 0x1ddc00043af8f16)) (q (w 0xed627180008767 0x21dcc8f10001 0x2cf400043bd95ca 0xf1e28e80008783) (w 0x21e8c5150001 0x2e400043d796ea 0xde61bc80008173 0x21efc6470001)))) (q (q (q (w 0x20c000426f84de 0xf9e30e80008107 0x21f4c6f70001 0x155400043f18a12) (w 0xffe4b5800087ef 0x2205c8b50001 0x23cc000440f93c2 0x84e10980008823)) (q (w 0x2209c8370001 0x154c000441790fa 0x86610c80008833 0x2215c5570001) (w 0xff4000425984b2 0xa1e143800087fb 0x2150c2a10001 0x1ffc000443f8f46))) (q (q (w 0x111649d80008887 0x2225c7730001 0x46c000444d91c6 0x30e06180008237) (w 0x222ec49d0001 0x6ec00041238246 0x83e10780008377 0x2063c0c70001)) (q (w 0x23bc000435786ae 0x25e04b800088bf 0x208fc11f0001 0x26400040038006) (w 0x8d611a80008133 0x2017c02f0001 0x59c000446191c2 0x7060e0800082cf))))) (q (q (q (q (w 0x20b5c16b0001 0x844000416582ca 0x2be05780008423 0x213bc2770001) (w 0xbe400040b7816e 0x6188800085f3 0x1b9a188c99b0dcd 0xc38a40b98172)) (q (w 0xa3c13144678dce 0x111c099428f84aa 0x2841d689ac888f 0xeb63a6878d07d6) (w 0x107c23bc0f90e35 0x16cc202827f064e 0x1d3425a878d075a 0x40c38d427f87d6))) (q (q (w 0x1094580890f080a 0x9fc15d43ad87d6 0x9fe1f588b9075a 0x97215dc3eb1635) (w 0x164c04e8087042e 0x16e420f8059008a 0xf6405083270dbe 0x24a40088422808b)) (q (w 0x460af80a101fe 0x4ac1bd84b508a5 0x16cc07f82e1084a 0x280c00a40878022) (w 0x66204ec327084a 0x242c26f8615008a 0x100c4bb82bb07b2 0x21c04e841b07d6)))) (q (q (q (w 0xfac00889770806 0x4c409140118576 0x272008c4450022 0x7e420182e101f2) (w 0x9fc1f589bb0196 0xb0c00840458576 0x461f58405008a 0x228a022c5db0959)) (q (w 0x113430a8249043a 0x228a043c6e70e16 0x21a04ec6150492 0x10940558b5301e6) (w 0x120423f84730032 0x1b7c01340878022 0x1a52013c40106ba 0x9c20382fd08ee))) (q (q (w 0xf6404380110f1a 0xc7c25c890f084a 0xfc0d040cb87d6 0xc7c212808701fe) (w 0x9c44183708257 0x32a013c31f07d6 0x4ac098802703f2 0x4404383d90972)) (q (w 0x22540fc80268257 0x4425c80cb0256 0xd6a013c3d9010e 0x3c17182e10546) (w 0xf6401380150f0e 0x44239847f010e 0x11d4242896c8023 0x10941f982de804f)))))))) (q (q (q (q (q (q (q (w 0xbe2043c38f121e 0x2c3c341886110f2 0xb3c35940cb894a 0x18440fa81c1059a) (w 0x1bcc25280cb1006 0x1bc0c081910ea6 0xbc438983c7102a 0x1df41248611023e)) (q (w 0x1f9433740cb9026 0x17ac2fe89ef1116 0x4c62e5866e8257 0x4c440b84190f49) (w 0x7c2095c12b0b76 0x32c2a780730136 0x1b9c296802f0e26 0x1f9404f85d71032))) (q (q (w 0x1df40958803051a 0x96204dc61100de 0x12a4266861f08aa 0x241458b875303e2) (w 0x5442a3817100e6 0x1b9c017811f0e26 0x1a2c308806f0efa 0x21204dc09b0d7a)) (q (w 0x64414a879d0186 0x99401a83550316 0x6fc1c4806905fe 0x16fc538826280d3) (w 0x27bc14683490722 0x27e037861111ae 0x98201cc0a70071 0x16e413040c38f26)))) (q (q (q (w 0x57e3fc80388257 0xfe2001c0030f4d 0x2a220ccc69d0cd6 0x126c0d241a182ea) (w 0x4320d2c36906e6 0x20fa086c05d01f2 0x7d630882b1053a 0x45212cc3ef1551)) (q (w 0xc3ea427f81a6 0xa760c382a0851b 0xd9210fc21f0145 0xb6c0d6824f0a82) (w 0xf2413c41ad85f6 0xfb40d6838b071a 0x6b617d833f05b6 0x93e1f783ed04f1))) (q (q (w 0xd3213cc0cf04c1 0x22da150c5f70b2a 0xac643c88610946 0x158a15dc4a3003d) (w 0x16f420e84dd066a 0xb3e0d78b5a8587 0x17642d382690c01 0xb6e24288fa84d3)) (q (w 0xb4216fc0a708cd 0xb7c5aa88130436 0x1c5404780d88437 0x11b4551421b8436) (w 0xedc3f742d18166 0x24542a3809d16f2 0x184c383802f00de 0x1c14287804d07b2))))) (q (q (q (q (w 0x13610d838f0022 0x1b9a04ec06f0c05 0x121404e8393143a 0xc940438a75079e) (w 0xb440c3804d0e36 0x184c10d838f0166 0x21e0fb82cc809b 0x1c4a04ec00b0811)) (q (w 0xf74401421b8872 0xf9c373421b8436 0x14b420987f085a3 0xb4438942df8dce) (w 0x15b434d872e85f3 0x16f4037886d009a 0xbe430984810732 0x12e448782c285f3))) (q (q (w 0x1b22161c5bd0b66 0xdec17182e50976 0x15b4050800f0032 0x180c2d985bd0586) (w 0xb44037804d0732 0x2e2050c6130166 0x2592161c0a109aa 0x3c00c837b01fe)) (q (w 0x69c13140ff802a 0x6ae1b880e30356 0x98e4f78a870bf9 0x95c172c06f04bd) (w 0x16cc4f7838685f7 0x29ca19ac06f0842 0x1c6438d82ed0332 0x167429685cd0e22)))) (q (q (q (w 0x17f42ad83350492 0x10841d885b313de 0x243c17d80bd0156 0xbe41ee806f07e6) (w 0xb0c07f83cb08aa 0xb4405980a1090a 0x97a0ccc613009a 0x38c0d5832d0f26)) (q (w 0xbe41fa806f0332 0x121416180ff0912 0xb4430980b30142 0x6dc1324199809a) (w 0xcf409087f28357 0x159c2a488e5036e 0xcac017859d0b36 0x2404e841f0762))) (q (q (w 0x3fc1e58199001a 0xb44037804d0586 0x28424286130166 0x1340c380b8809b) (w 0xb4417c83f501b2 0x95c0db815c809b 0x29c1d0825f04ca 0xdd43d783428143)) (q (w 0x29e42e88a905da 0x2e62ba856d0b35 0x279a054c0a90071 0x1c4206cc4a90876) (w 0x1d0207fc7190a66 0x56205fc1b5017e 0xe6a045c4b30116 0xb8414b8289088e)))))) (q (q (q (q (q (w 0xd041338443072e 0x1262090c0db0536 0x194c22083ab00de 0x28d40ca80430dbe) (w 0x36c07c85ab0222 0x56613383410722 0x1e3c0aec1db0dcd 0xfac0ac812101aa)) (q (w 0x201a06ac00301b6 0x31c373845f096e 0xcc132806f00a6 0x4544c28815001a) (w 0x237a019c82b01ae 0x46408e84b30396 0x20b40a188530d72 0xc94319869f10f2))) (q (q (w 0x17c440386cf0d8a 0xd4c061830f08be 0x21423885db06fa 0x1bc14a8077018e) (w 0x24c13280350502 0xa6c3ab882f003a 0x26140c881710652 0x7606b85d3022a)) (q (w 0x7403bc1b70dcd 0x7601988151056 0x14b4019c1f10dcd 0x31c23884390d6e) (w 0x994140806f058a 0x7403481bf100e 0x205406b8115130a 0x740cf86e6803b)))) (q (q (q (w 0x7606a80030016 0x1b9a034c24505a5 0x7606b801d16ae 0x1d422a8a911195) (w 0x279c24f819309c2 0x19f203ac615032a 0x14cc34a86e70236 0x6a061c52d0a62)) (q (w 0x232c1bc828113ba 0x1b9c06184390c2a 0xebc340838f018e 0x203c3734119832a) (w 0xebc30a81190cfe 0xa5c1324119832a 0x4764ee87388237 0x7408c83af0d61))) (q (q (w 0x2272090c0d50006 0x50c03d8079056e 0x1b1431a86330116 0x176c15985f10d9e) (w 0x14c0998223087a 0x20bc3c282810512 0x18c203dc171022e 0x11c403d83ab07e6)) (q (w 0x22644c281910dea 0x1734090890d0302 0xe6c17280c7102a 0x32412b80930666) (w 0x35400e81190d62 0xecc415401d8006 0x17042c680b1100e 0x175402383310892))))) (q (q (q (q (w 0xf442a38ace808f 0xc1c403805d0dce 0x127c42986d71226 0x22640048013083e) (w 0x26142388047105a 0x1ee07c88150302 0xa0c14288790089 0x1adc0b186b30566)) (q (w 0x201c21c83070a62 0x20b403d830f064e 0x3e40498471008e 0x20544c288990302) (w 0x27bc3768512808b 0x1ad4183404791ae 0xcb4023882b014e 0x11e29884390b9a))) (q (q (w 0x1b241a984950731 0x11c416407b883e 0x2054308807b0662 0x2daa023c80700de) (w 0xc9c004842b061a 0x107c1a986e700ba 0x1140638047064e 0x740c0890d01f2)) (q (w 0x20aa022c0d50006 0x14cc41686e70002 0x6e437340478a62 0x97a045c82b00bb) (w 0x254c08540a78b86 0x9740f0827a8163 0x1fec415825505da 0x21744a986e70002)))) (q (q (q (w 0x11c16585d70d6a 0x201c21c85cd0026 0x15ba000c815029a 0x96c0e986e700b6) (w 0x4c058800100a6 0x474063400181f2 0x10e4140806f052e 0x46612486e68163)) (q (w 0x20b429880b10596 0x20540a688070002 0x97417682ce8003 0x19603282551056) (w 0x7dc42881f5018d 0x17140278427093e 0x6cc10c83bd0fe6 0x217443c80650406))) (q (q (w 0x16c2eb86b50d66 0x10e42e680f90026 0x1b9c156814d100e 0x16c0e8819c80cb) (w 0x19441680b18dce 0x53440380470002 0xdbc0454065902a 0x6bc4a9810b017a)) (q (w 0xbbc373408b8872 0x8ac2eb86b50116 0x10e42e680f900ca 0x53440380470002) (w 0x35400e8045102a 0x2ce437340478006 0x8b423886b70a5a 0x14c15f80c70e72))))))) (q (q (q (q (q (q (w 0x11c140806f052e 0x53440384390002 0x3540018815008a 0xb52000c01d0026) (w 0x25ca022c615047e 0x7407c8001032a 0x218c3a940018006 0x11e43186e0803b)) (q (w 0x982032c0d30235 0x356064808b84ae 0x36208dc189024d 0x2b1431e411d855a) (w 0x4862e481710322 0x682093c1050ea1 0x10dc39d875908ca 0x47e308811e8267))) (q (q (w 0x5663a881a10e65 0x47a0b1c0c905f5 0x239c567418783fe 0x1de448483d1036e) (w 0xce40b380730a8e 0x118c1e2823282cf 0x1a04361874f0186 0x62642385c90cfe)) (q (w 0xa0429681b50d6d 0x6dc0d5890900ca 0x131c0ed884701ae 0x177c142886e8333) (w 0x20d41f282eb0a32 0xfec1fc85a30e76 0x1ad443288a90766 0x17242eb86b30d3e)))) (q (q (q (w 0x15e44bd81a8833b 0x177c14286e30aba 0x205c40c812111d2 0x1a7c049819d0e6a) (w 0x1ad443285590d66 0x17242f581b50bae 0xdc17982dc8243 0xfe42ed8767168e)) (q (w 0x2024405867f07f6 0x2f4064812111aa 0x156435b828104ca 0x1acc454886510f2) (w 0x150c0e385d70d6a 0x92448481e70a7a 0x6642e485eb108e 0x76c0da800302ce))) (q (q (w 0xde00084c70dce 0x56400e83b30265 0x1a2c35b82810be6 0x175c35986bd10f2) (w 0x760da85c9108e 0xdc0d381b30372 0x131c0ed81670492 0xde00086e70006)) (q (w 0x1fb402a812d0e65 0x1242ed82890be6 0x7c40f781b91496 0xdc2968a0b066e) (w 0x59c4238249036a 0x131c37381db0006 0xecc34040378002 0x3e421f867f0cfa))))) (q (q (q (q (w 0xe54085830b01e6 0x34c14b818b00ca 0x76c0b38199006e 0xc3738001098e) (w 0xf1417a86f2806f 0x14cc337863d0d6a 0x14b44928a4a8243 0x1d64096c4a902d2)) (q (w 0x1f9440b873b0cfa 0x1d44096867e8267 0x4cc090880304a6 0x58c0b387e5108e) (w 0x5443088249128a 0x5c426381db0816 0x31c0ff811f0322 0x2c8a096c1b7035e))) (q (q (w 0x40c2d985bd0bca 0x552081c26f0732 0x97411685bf04aa 0x40c22a812d03ce) (w 0x18440a8811f059a 0xdc063806f03fe 0x92400084c70006 0xb8c03d40378dce)) (q (w 0x1ee0ff81630c22 0x4b610884a9054d 0x1d443918a170dc1 0x17242ed812d0fda) (w 0xddc0c4412d908e 0xfcc318839a8267 0x4b416483ab0312 0x41c03d80c70266)))) (q (q (q (w 0x5c40c581810212 0x131c0ed81670492 0x1ee036806700b6 0x9f400e89211495) (w 0x29c16581b303c6 0x59c12483ab04ca 0xe6c00b84c703b6 0x1fb2083c0c906ee)) (q (w 0x41c14a801d0422 0x76c0b388470492 0x5c2e4807b098e 0x412084c0c906ee) (w 0x1a0433f874f0186 0x95c1898108825b 0x76c0b38093025a 0x1b9c01b806700b6))) (q (q (w 0x31c00084c70006 0x112c06980828213 0x14cc1e283de8107 0x1d1403c86408267) (w 0x1bc444b83670286 0x21e4099880d0e66 0x1b141cf84a10c66 0x2584433837d0d9e)) (q (w 0x8842ed82e70be2 0x143c2ea80490452 0x74111852d1496 0x4a4140829500a6) (w 0xddc01d8107022e 0x211c12480930736 0x1ec03681db02ce 0x20c06385c9098e)))))) (q (q (q (q (q (w 0x1b0c0618a168093 0x12208bc01b0cfe 0x20c08b80c9002e 0x131c0ed81670212) (w 0x19c02d80030002 0x31c373803700da 0x1cec0bc83de8093 0xecc19787328213)) (q (w 0xa5400e87f10212 0x5c0648377020e 0x59c1248083022e 0x19c02d84c703b6) (w 0x200a00ec07b00da 0x5dc3ac4107824e 0x1d4a023c2f5008e 0x21e4083804701b2))) (q (q (w 0x292c2eb86b50d66 0x6cc0f18921055a 0xeac05382cb035e 0xddc14b8065024a) (w 0x77400b80c90736 0x1724024801d025a 0x211c1248093018e 0x16c26381db02ce)) (q (w 0xdc03d806d00ce 0x61c00180010dce 0x1b9c000800300f6 0x40c08f401d806e) (w 0xde0ff861102a2 0x200c3a9811d0595 0xa5c0c5808305be 0xdc06380bf08c6)))) (q (q (q (w 0x9240b3801d08aa 0x131c37381db0006 0x119439940018002 0x39c42a40039006) (w 0x89c18b829e803b 0x263c1058275074a 0x24bc34483d3115a 0x10a41f185d108c6)) (q (w 0x263a01bc4a30bb6 0x2aea023c5d10852 0x128c4f3404981ea 0x6cc37340658862) (w 0x9940d385f300cf 0x17ca036c265149e 0x9940d381b30492 0x17cc12a824480f7))) (q (q (w 0x69c03681bd04be 0x452036c07b04ca 0x1b60c0806d067a 0x97a01bc0c1006d) (w 0x12943a9407b8b7e 0x4b43584083902a 0x2043fc87ec8183 0x1d4c3f8885681b3)) (q (w 0x118406040d981b2 0x31c04982990b56 0xa403681a7023e 0x1b9a060c11504ca) (w 0x2aa406c4103872a 0x6042068a0f0206 0x17140008b5d0182 0x48440141078222))))) (q (q (q (q (w 0x7ec04787e501a2 0x17fc4f78455081a 0x41c06380390c22 0x5c413281af00f6) (w 0x45ae80c10322 0x76c05b40d184be 0x2d740c0810301b2 0x34413280290002)) (q (w 0x16c05040b78182 0x2dc063861104c6 0x99400080d10052 0x76c40a402980f6) (w 0x43ab87f90dce 0xacc076837e8143 0x43a05bc75310c6 0x1b5c0b88673003a))) (q (q (w 0x118c2ed860b1492 0x29401b88c2803b 0x204182854f0e9e 0x5c40a380930eba) (w 0x144414f40378002 0x1e5c1058275074a 0x11c4c88037056a 0xb2c0b8892f14b6)) (q (w 0xf8c231801d055a 0x9240ed81c7016e 0x25f41ca81ab162e 0x1b40508001081a) (w 0x213200ec6e70052 0x4206801d02ba 0xe0c426809a803b 0xaf430f8b1704c6)))) (q (q (q (w 0xb9416685c504aa 0x31c01c8611005e 0x1034014806d003a 0x9940d3807b0002) (w 0x210c12a825e803b 0x99400e81950c2a 0xa60d284c4803b 0x201bc1950621)) (q (w 0x275c16940478176 0x6e40f181df00a6 0x1b614a806f034e 0x26e3c18afb00a5) (w 0xed4401843300e9 0x31c000840d0202 0xab40ca820f00de 0x2074221887e80eb))) (q (q (w 0x794169807502a6 0x83c036809b0a5a 0xa542d58115021e 0x1b9c30a8047032a) (w 0x19fa01bc01d006e 0x5cc37a40478186 0x1b60ee87570e72 0x1b9c03ac19116b1)) (q (w 0x1d8c40e80688137 0x60400e8289052a 0x263c0ae81b480d3 0x31c2e482970502) (w 0x284000843100de 0x1a4036806f018e 0x7414b80370136 0x1bc05080c680d3))))))))) (q (q (q (q (q (q (q (q (w 0x772036c037003a 0x6d407384ff00ea 0x10c437381db021e 0x1034036897d0b92) (w 0x31c14b82810002 0x1a4164803700de 0x256440c406d803a 0x10542ba830f0a22)) (q (w 0x1b1443082b10fea 0x39c35b85f10a5a 0xa040ed8b15036a 0xdc1448295052e) (w 0x172425185db00da 0x10c400e806f018e 0x7c203ac6e70002 0xdc0ae409b836e))) (q (q (w 0x12bc1a881568143 0x29635988790866 0x2c373819f0135 0x2c52005c52d058e) (w 0x2c373814f10e2 0x1d405088150102 0x401b806900da 0xc0c014400b803a)) (q (w 0x12c436988d5026a 0x185414e875301da 0x6540fc80d3081a 0x2ec16880c70b92) (w 0x7600580db0002 0x1dba014c179028d 0x31c05f852f02ea 0x205c17887530106)))) (q (q (q (w 0x103446288150196 0x7406d80d30002 0x242412d85f302d6 0x7e400580730a8e) (w 0xde37381c10492 0xe404087f90609 0x242412d85f3006e 0x40e082490a8e)) (q (w 0x5ac039850f0016 0x1a0a01bc1f90dce 0x1bcc1568b0f1456 0x6040c882cd0ea6) (w 0x1bc308811f005e 0x14c4251801f018e 0x206c46281f90126 0x205401b88d5085e))) (q (q (w 0x400e800b01b6 0x16c0dc8908803b 0x2042968a4b1412 0x32406b80010cfe) (w 0x7401b850f0016 0x76000801d0cea 0x7bc0dc81d11069 0x16c00e82491212)) (q (w 0x35c29980c30dce 0x7e296800b0192 0x60412680290df1 0x202c0da8ad10eb6) (w 0x34c05e882d0e7a 0xe400e800b01b6 0x405d842d07c6 0x1b9c0e88b168053))))) (q (q (q (q (w 0x25ca014c01f0052 0x2b443a8818101ea 0xa404688070006 0xf8c00580db01a6) (w 0x405d801f085a 0x7c412d85f28007 0x1e0c12481c100e6 0x6d4568874f0dce)) (q (w 0xc358801b008e 0x34c06b80bb085a 0xf8c00580c901b6 0x20429680010072) (w 0x2c440c40018002 0x2c06d80010742 0x7b43734001803a 0x2e4a186e68007))) (q (q (w 0x6e206823b0235 0xb6a00ec5810555 0x4357401f8c1e 0xa2a00bc0170c5a) (w 0x130459640298bd2 0xde4d08038805f 0x1dd2023c5c907c1 0x4207405b8022)) (q (w 0x1b62bc81c880d3 0x225a030c5cb00c1 0x17e415040758a9a 0x2362d082688107) (w 0x1b9a04dc2430dcd 0x91c37340a18472 0x2de2a186e68163 0x1b9a05fc53d0dcd)))) (q (q (q (w 0x92c37340c18a7e 0x32e0ec86e68187 0x1b9a068c23d0dcd 0x1cc373407180e2) (w 0x15e02b86e680e7 0x1b9a06cc1cd0dcd 0x74437340e7839e 0x1ae03586e681db)) (q (w 0x1b9a080c1e90dcd 0x4346410383de 0x4260398360820f 0x45e15180711505) (w 0x2a92083c1070d5d 0x344101411b87b2 0xa8c1b1411d8136 0x16dc390411f80e6))) (q (q (w 0x4964a981068243 0x49e239847f14e9 0x3d4078c0f1020d 0x4a6061803281eb) (w 0x97a096c9670ca5 0x1c5a099c405129a 0x99209ac7d70002 0x51e06b814380ee)) (q (w 0x194a096c3eb0259 0x98201fc03f0086 0x10e1c0825700ba 0x53e01989b90005) (w 0x211204dc09b0065 0x182428b88b3044a 0x5462ed84eb10de 0x5a0a9c3a908a1)))))) (q (q (q (q (q (w 0xca006c00d0026 0x364020820300ce 0x36401f86508027 0x16fc12a810702aa) (w 0xef4132825d01c2 0x5e08c806f046a 0x55605f80e708dd 0x3c00a8019020d)) (q (w 0x562428475001f 0x25200cc4b91001 0x22543f3852b045e 0x12e419583090326) (w 0x55e02687d2812b 0x2cc20acc11d0b35 0x2dc02e8083168a 0x4c0804083801a))) (q (q (w 0x1d94488800e8027 0x1ea43e9415d93a2 0x59e072810682c7 0xa3c06880130066) (w 0x35405b80d307d2 0x19c04d416980ba 0x5ae0c6827e8137 0x53a0b9c0d10065)) (q (w 0xca027c003009e 0x6a0c0c0b100e2 0x304039810905fe 0x6e1a280ed064a) (w 0xc4101825504c1 0x13bc057805d02aa 0x40a057c0bf001a 0x42605f80d101ce)))) (q (q (q (w 0x3b402b80fd00a1 0x438c40518662 0xf6c03140578fb2 0x61e23c800e80c7) (w 0x2c9a0c4c43b0e21 0x4da0c5c3eb01b6 0x1d2a09bc2a300e6 0x41a0c8c72d02ea)) (q (w 0x41a086c10d14f6 0x1cc4a8814d1402 0x2cc00c800e829b 0x1f82062c60f018a) (w 0x64e3e987d708c6 0x4bc0be881d0525 0x2404389412f801a 0x66619d8516832b))) (q (q (w 0x3a0cec9df0e25 0x3a0cfc48d08f6 0x3410141a591fa 0x6ae006881c834f) (w 0xd32029c00d00a5 0x341b841b3801a 0x6de0068384836b 0x23d20dcc00d12d9)) (q (w 0x341f441bd801a 0x706006829c837f 0x9a04fc00d013d 0x344734027801a) (w 0x5a600681688393 0x4a08ec00d0239 0x340ac4013801a 0x36006801682b3))))) (q (q (q (q (w 0x2cc28d81b900b5 0x9c1b540178c1e 0x16e2bf8094804f 0x2561e4831f023d) (w 0x6d60da80f915ad 0x8e08080230065 0x1ae03586e5020d 0x6e657f85bb1661)) (q (w 0x4d20e5c259020d 0x1343ea41cd8876 0x55e0ab881e839f 0x3120e7c1cf1051) (w 0xd2c32241d18902 0x74e18d845b157e 0x20820c3c48b030d 0x23c0ab41cf839e))) (q (q (w 0x73e0fd81cf0176 0x24aa0ecc4670fa9 0xbf408341db8232 0xa8c03582d71436) (w 0x48601c812083bb 0x46e05f80730235 0x77e3e980a90fa1 0x69607b82510349)) (q (w 0x174021812b0369 0x123c1f581ad01b6 0x10e0638267030e 0x10c063808f0519) (w 0x22e04581068087 0x32063c0430e41 0x1c2c02e800d8c22 0x23c38a80c70086)))) (q (q (q (w 0x6e2021c043018e 0x31e02e860f016e 0x2dc0b4845d0551 0x21e410080a4835b) (w 0x115422c80750d66 0xd7c37f813901be 0x19415d81c3169e 0x172438e85db0946)) (q (w 0x1acc43c86b510ca 0x6b2032c6bd0d16 0xd54132826104aa 0x17ac06d800100ba) (w 0x48c04540438086 0x1944050805280eb 0x2ca436f8501077a 0xcc02080748117))) (q (q (w 0x2dc08c82870202 0x10e021870b00ba 0x4a03ac25704f1 0x11ac012401381a2) (w 0x270c014819a804b 0x53c0078059023a 0x237402780330006 0x17404a801b00e6)) (q (w 0x108a00dc169016e 0x53a014c0310b82 0xd8a02cc10701ca 0x125c00d40a58392) (w 0x6e021800102d2 0x174021809f0425 0x1c0424f816e829f 0x2b4055805510ce))))))) (q (q (q (q (q (q (w 0x1bfc42d822d045e 0xa0414b805304c2 0x1b9403583b904ae 0x4640c080330202) (w 0x176c0eb81950e16 0x53c04b89ed0036 0x2dc02e84c70086 0x254c09486ea8037)) (q (w 0x68c3968059142e 0x40b480d50fa2 0x2dc02e83f1015e 0x1041dc40ab8086) (w 0x1adc01981010502 0x65438582d90232 0x2bc42380970156 0x10c05b805d07e2))) (q (q (w 0xa4400980588083 0x1c2c1a780d50366 0x2bc020809f1662 0x174021801b07e2) (w 0x6ca009c1d9016e 0x1641a7895302e6 0x35405b85271662 0x27ac375401b80ba)) (q (w 0xcc32a80c30d06 0x1740b480730e5a 0x58c29683e30862 0x77c2ed84a3081a) (w 0x10c00087d30072 0xa5c42d898e8073 0xcc37283b90502 0x1c2c02e81190302)))) (q (q (q (w 0x10c4021871308c6 0x20429681210b9a 0x10c38980a90e22 0x41a009c0130072) (w 0xe614b83ff067a 0xcc01c86e50061 0xa5c08c8265069e 0xc605b805d0086)) (q (w 0x1f4a01cc03b020d 0x10c01dc7130002 0x541e580828083 0x6c38b860f018e) (w 0xd1c02c401b8026 0x20e02e80d50a8a 0xa200dc01b012d 0x13c021808307e2))) (q (q (w 0x1644a980030096 0x4d418e805d01aa 0xcc08e825504c2 0x406a805912a6) (w 0x17428780130086 0xb6435b4003816e 0x187c4ff82810436 0x404011819d0462)) (q (w 0x1c2c30a81190062 0x2dc02e850f0086 0x4c00d80030e2e 0x4e00981348007) (w 0xbdc2ea8043015d 0x400187db0037 0x4c05d81d90026 0x6c38a40298082))))) (q (q (q (q (w 0x104014871b0176 0x41a001c0130006 0x1343a5401381ba 0xa5c12f401b8ec2) (w 0xc612a81a68053 0x562019c4370269 0x17e40cd8583079a 0x4540d982910bee)) (q (w 0x2545548357028e 0x99c0c380db07d6 0x52408a40418006 0x2545548357028e) (w 0x99c0cf80db07d6 0x7243c940438006 0x21943e88133074e 0x218c02a86d5039a))) (q (q (w 0x1d2c396839b0b96 0x2a5c22784410fb2 0xfac04b85db0086 0xc133845501b6) (w 0x10c4cb80408087 0x1f5c3ea870b07d6 0x10e29d80628083 0x41a020c0410fa5)) (q (w 0xe8a02cc3a71182 0x1e7c55481a50b72 0x36c1a0818b01ee 0xd202ec00307d6) (w 0x3d4042807705fa 0x44404d817b02fe 0x1cc151813700d2 0x174385403581b6)))) (q (q (q (w 0x13f202ec7d30faa 0x174020406389f2 0x38403b82608083 0xd64069810c80bb) (w 0x7243bf408381ee 0x1cc08880c901ae 0x18a042c0030546 0x1ec0d7845511a2)) (q (w 0x34c15283f706ea 0x129c1df406390ba 0x20e0bd808280f7 0xa0404b8193156d) (w 0x41c03b814707ee 0x1d2c0b880f901e6 0x1cc041814d0222 0x20e38580d30fae))) (q (q (w 0xf0435a8063012d 0x179c3e889710cb2 0x174c3eb83f50106 0xc38580330fb2) (w 0x1a40c840638082 0x1dfc08a406982e2 0x10c19280f70336 0x1cc29687ab010a)) (q (w 0x35c0e440438006 0x3dc088841f0192 0x3bc24f84a90e96 0xfd403980690086) (w 0x2d2021c72d0fae 0x18e40f981d30276 0x6cc0d882230c6e 0x10d401082090502)))))) (q (q (q (q (q (w 0xbd434c83750d16 0x1ad435e80971152 0x1f444b886590782 0x1f743ec80430bce) (w 0x1cb4232870b0066 0x24c03180030fae 0x40a010c7d50082 0x1060c4803f0546)) (q (w 0xa5c0be81ab0595 0x14b423789f28087 0x1c0425482b313ce 0x28406c80410086) (w 0x25c0838255034e 0x113412f83ab014e 0xa5c208806700ee 0xc00080df0482))) (q (q (w 0x18e30883988083 0x18c2008947030d 0x194c20f86c90756 0x1bc22681c900d6) (w 0x12c0054063874e 0xe9c035810700c6 0x113400081890097 0x12a031c09700de)) (q (w 0xe62025c06f089a 0x182c0d085d908aa 0x1af443c868b0c22 0x12c07f85d70d66) (w 0x172c38084a90566 0x402086ff00ae 0x4640a0404b8006 0x19c0d5406980de)))) (q (q (q (w 0x41a006c00d00d2 0x113409180838286 0x18c006804a812b 0x1ac052400d812e) (w 0xa8c2f88281089a 0x9436a83bb10ca 0xe9c23585db10c6 0x3c15188f6804b)) (q (w 0x72402c802f097e 0xe9c226809500d6 0x1b9406c800a805f 0x2a5c12b805e8097) (w 0x1661f58123020e 0x3f406c80911149 0xbc02980590dca 0xe9c00685eb0082))) (q (q (w 0x1c0202fc0010312 0x172c0c4805f004a 0x402086ff00ae 0x1ada012c003001a) (w 0x164140820d13e6 0x17ac1f583a7005e 0xbe00186ff08d6 0x1c6c2ae84a102a1)) (q (w 0x2c402885ed0352 0x1a7c43c8095030a 0xa1414186dd10ca 0x285c35a86b30502) (w 0x3fc38885d70d6e 0x9402a8701005e 0x1bfc00685db08d6 0x15c38e85cb0082))))) (q (q (q (q (w 0xc00080930e26 0x6ac0338022801b 0x3401040238572 0x9603b8106801b) (w 0xa2017c44d0105 0x3438b402981be 0x1ae2006c0210002 0x29a020c5770632)) (q (w 0x3b40608b0707ae 0x9cc07580410e36 0x169c0fe800b038e 0x182c48f88590aea) (w 0x1a7c43c8a59123a 0x1acc31588a910ba 0x17342eb86bf0d6a 0x12a438e80570126))) (q (q (w 0x1bfc14b83390566 0x29d2020c0030002 0x18442908469027e 0x1ac02089f30232) (w 0xc00086ff082e 0x45c03f830c8083 0xc9436e807d00e2 0x5c40bb83bb0232)) (q (w 0x414524896913e6 0x1bfc0208097032a 0x12a404983f50002 0x2c1a020c0030566) (w 0x25c2ba82e50b86 0x81c29689f3017a 0x5d4077802d1492 0x12a4000804108ca)))) (q (q (q (w 0x232016c0030566 0x1bc305837508aa 0x1acc04b885d10f2 0x196408282ed0d6a) (w 0xacc01680ff0e22 0x15c04980010952 0x26c021402d8006 0xd6403581190546)) (q (w 0x115c250813c8083 0xeec56188bc80a3 0x216c03d863d000a 0x1c6c19281170dba) (w 0xa8c2ad805102a2 0x1a2c2f682e90232 0x1c9413b869f10f2 0x1af4142828310ca))) (q (q (w 0x175c35b86b50d66 0x1c7402b80930b9a 0xc00086ff0bb6 0x1b94076800a80a3) (w 0x55401c81a68017 0x994053806700ee 0x39c00e40398baa 0x1a142798628803b)) (q (w 0xfe202cc4cd10d6 0x17e4548865155e 0x56c21380fb01c5 0x512031c5c30b82) (w 0xf0c002828500f2 0xab416581850dba 0x22f4000871d0126 0x129c0318b070aea)))))))) (q (q (q (q (q (q (w 0xfd402c849f0942 0xc942ea852d0dfe 0x1b54342800113e6 0x15c2ed80bd00be) (w 0x6aa002c0030b9a 0x216c16580710136 0x14c01c800502e2 0x27cc08c800b003a)) (q (w 0x65402080510a5a 0xcc1fa8001012e 0xa8c01140058006 0xb4380811900d2) (w 0xee404d401d8002 0x1a400581ab00ce 0x74060806f0002 0x14000802d0e02))) (q (q (w 0x34019802d0e02 0x1bfa002c0210002 0x9c422a8465025e 0x25c454885d00de) (w 0x196417683c10d6a 0x1c0400280ff0e22 0xcc0008057005a 0x160018021001a)) (q (w 0x1c5a006c0cd0025 0x7640108001000a 0x95402581a6800b 0xa5c014802f00ce) (w 0x1f62009c0df0482 0xc8c083401d8006 0x47c18a8445049e 0x582010c1371376)))) (q (q (q (w 0x25c0478005081a 0xc040074023800a 0x18410281388053 0x1b435a82af10ca) (w 0x175c4f382bb008e 0x10343ee884b0f56 0x143c04980050946 0xc2e785db09d6)) (q (w 0x6da00ec01d0046 0x2fc084809b0062 0x254c03981ca805b 0xc06d802d01ca) (w 0x179c01a874a805b 0x1cb423582bb00aa 0x10c43ee87db005a 0x1400185db0126))) (q (q (w 0x42c03b80f0805b 0x34c46381bf0092 0x9ac0ea402f80e6 0xc621884a31492) (w 0xf6c081821f0a3d 0x5c40bc86eb0186 0x1d2c017872d0062 0x1cc1f1815f0212)) (q (w 0x1f6c3e981930182 0xc2f5800503be 0x1c2c2f58617005a 0x48200ec01d0046) (w 0x8e002801d0002 0x263c084807110b5 0x2c04a828100a6 0x1bfc23582bb13e6))))) (q (q (q (q (w 0x10c4000871d0026 0x1aca009c0030b92 0x4c403289e7000e 0x1724009871101fe) (w 0x425180570862 0x8c00280030126 0x19c1324007803a 0x3614b800d0086)) (q (w 0x604051821706c9 0x3442d807107b6 0xdc018870102e2 0x27cc07f81190016) (w 0x10c41f180810a5a 0x17ac0008713032a 0x1400380230006 0x242a002c135003a))) (q (q (w 0x183c1ec82a3004e 0xff2003c00303a2 0x1c08e84b9002a 0x3cc0124007802e) (w 0x1cc0428327009e 0x441ec811f0546 0xebc2d581668017 0x360c680d302d6)) (q (w 0x43c08a80e501e9 0x7600180568027 0x11840078b0b020d 0x183c059801f028e) (w 0x44c3558124803f 0x8e0c180f7075e 0x146c525805b001d 0x2cc0d980d1002e)))) (q (q (q (w 0xc296860f003e 0x2e08d800a802f 0x542fc83cb09d9 0x76a00ac1b30c1e) (w 0x21a012c3d90546 0x183c0034027852a 0xa5c02281bc800f 0xb608c8615031e)) (q (w 0x1c2a003c2a3000d 0x14006c02d001a 0x18341ea80b8805b 0x31400c849f001e) (w 0x344359801510f2 0x2cc0ab81b30cb2 0x1f44385839d003e 0x6c003804d0566))) (q (q (w 0x1e002809701d2 0x1e4c26d811d02a5 0x12e408a821d04aa 0x2554015814700ba) (w 0x99c1a0818b1552 0x1f4c1f580db0376 0x2c39687d108be 0x2e00185eb0002)) (q (w 0x12ac56e814b0b35 0x1400887470032 0x664098400f8006 0x217448986a116b6) (w 0x6bc30486d50dae 0x13642cd808b0aea 0x143c007816d09aa 0x5741f581190b96)))))) (q (q (q (q (w 0xc00480050c2a 0x3b401f8102801f 0x3c38d85d5017e 0x46430a8095059a) (w 0x1400887110e16 0x287c1368088801f 0xdf42ba863500c2 0x29d411b86db0daa)) (q (w 0x12e425a803d10a6 0x3640458651093e 0x24c554810704b6 0xe041f582b30e3a) (w 0x13ac02980050022 0x4ac09640158006 0x2404e807701c2 0x44380850f002a))) (q (q (w 0x2fc5084009800a 0x14c16080090e36 0x5740cb86dd001e 0x1c0415985db0bd6) (w 0x1430a8119004e 0x23a2004c0030e16 0x15d42ad860910f6 0xf6401282a30b3e)) (q (w 0x1c4c0ce845f0e22 0x185408c82b30012 0x2c38587010dfe 0xb400280070bb6) (w 0x8c3854007803a 0x76400380050382 0x5c0058096800f 0xc940f54009800a)))) (q (w 0x441ec86150232 0x14b4388870b13e6 0x1400680090006 0x764003801d0a66) (w 0xf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581209),(1,229),(2,224),(3,86),(9,87971601784980),(16,990909029970157721),(19,1153027619291504798),(20,633901471001066613163358257351),(29,1736788),(57,13490135177),(58,14295531667),(71,16980287575),(75,2064508),(76,16913186940),(93,15100207189),(101,11879637157),(103,14295408787),(109,14295441557),(127,125357748584553),(140,1581233),(143,114362699792537),(144,10201563223),(147,1013431426489106584),(178,1013427027905683609),(182,1135037413527888044),(221,123709756711065),(224,15101075615),(226,563007133865025567),(231,139102583226464),(238,1040455223276544146),(266,11946795156),(299,1466515),(337,1908937),(400,127007486189734),(438,122609909473438),(546,14765695123),(697,1135037413527748780),(755,125357748912233),(1067,563007133932249119),(1157,1153045214564942025),(1273,126459139260521),(1289,9482639885309171630216),(1414,109961364054103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2677233 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x260c180db0025 0x15fc19080cb0b31 0x1d410a812702da 0x77412b80cf088a) (w 0x3fc4f985eb07b2 0x14b405d81210e26 0x73c04c400b8006 0x242a006c40d098e)) (q (w 0x167c0b6857306da 0xc00283d90546 0x1c04000874a801f 0x4e04780968023) (w 0x8200ac029023d 0xf6406d80731426 0xf640dd8165002a 0x3a00ac0030546))) (q (q (w 0x18540e08119004e 0x17ac00a870b000a 0x3e002840d0026 0x1f442f381c50021) (w 0xc00280010012 0x70442b80108003 0x4385800b161a 0x14006800f000a)) (w 0x1c00280bb0076 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h27 h28 h60 h63 h64 h91 h108 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u26 := (R u60 (R u28 (R u27 Z1398 27) 28) 60)
  have u32 := (R u60 (R u28 (R u27 Z1401 27) 28) 60)
  have u20 := (R u60 (R u28 (R u27 Z1403 27) 28) 60)
  have u12 := (R u60 (R u28 (R u27 Z1404 27) 28) 60)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2677233 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4100,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1073 85),Z2161,(R Z3209 u122 122)⟩,⟨Z290,Z1500,Z2367,Z3756⟩,⟨(R Z564 u91 91),Z1755,Z2583,(R Z3919 u12 12)⟩,⟨Z809,(R u37 Z1907 37),(R u120 Z2839 120),Z3998⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4124,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1128,(R Z2219 u108 108),Z3325⟩,⟨Z404,Z1543,(R u63 Z2385 63),Z3787⟩,⟨Z647,Z1797,Z2641,(R Z3938 u12 12)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1961 37),(R u57 Z2915 57),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4152,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1219,(R u101 Z2304 101),Z3525⟩,⟨Z477,Z1635,Z2426,Z3866⟩,⟨Z683,Z1828,(R u120 Z2685 120),Z3959⟩,⟨Z930,Z2022,(R u121 Z2942 121),(R Z4041 u26 26)⟩⟩,⟨⟨Z178,(R (R Z1338 u92 92) u122 122),Z2340,Z3665⟩,⟨Z505,(R u101 (R u65 Z1692 65) 101),(R Z2484 u108 108),Z3897⟩,⟨Z753,(R Z1868 u108 108),Z2773,Z3979⟩,⟨Z1028,Z2064,(R u63 (R u57 Z3117 57) 63),(R Z4077 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4106,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),(R Z2168 u122 122),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z308,Z1527,Z2371,Z3761⟩,⟨Z602,Z1761,(R Z2591 u122 122),(R (R Z3923 u12 12) u26 26)⟩,⟨Z814,(R u37 Z1913 37),(R u120 Z2889 120),Z4002⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4131,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),Z2224,Z3331⟩,⟨(R u1 Z411 1),Z1550,(R u63 Z2392 63),Z3825⟩,⟨Z657,Z1801,Z2645,(R Z3943 u20 20)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1985 101),(R u57 Z2924 57),(R Z4025 u20 20)⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1226 120),(R u101 Z2313 101),Z3598⟩,⟨Z488,Z1648,Z2437,Z3875⟩,⟨Z713,Z1842,(R Z2697 u124 124),(R Z3964 u26 26)⟩,⟨(R u27 Z954 27),(R u120 Z2043 120),(R u60 (R u57 Z2947 57) 60),(R Z4045 u26 26)⟩⟩,⟨⟨Z182,(R u28 (R u27 Z1346 27) 28),Z2344,Z3708⟩,⟨(R u27 Z528 27),Z1712,Z2488,(R Z3901 u26 26)⟩,⟨Z773,(R u101 Z1889 101),(R u120 Z2791 120),(R Z3984 u26 26)⟩,⟨(R Z1037 u92 92),(R u57 Z2076 57),(R u121 Z3150 121),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R Z2193 u59 59),(R u120 Z3305 120)⟩,⟨Z343,Z1533,Z2375,Z3769⟩,⟨(R (R Z615 u92 92) u108 108),Z1770,Z2600,(R Z3928 u12 12)⟩,⟨Z820,(R u101 Z1936 101),(R u120 Z2901 120),Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4136,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),(R u60 Z2229 60),Z3415⟩,⟨(R u65 Z441 65),(R u63 (R u27 Z1571 27) 63),(R u63 Z2401 63),Z3854⟩,⟨(R Z666 u69 69),Z1811,(R u60 Z2655 60),Z3948⟩,⟨(R (R Z904 u20 20) u26 26),(R u101 Z1995 101),(R (R u57 Z2929 57) u59 59),(R Z4029 u20 20)⟩⟩,⟨⟨Z139,(R u57 (R u27 Z1248 27) 57),(R u101 Z2322 101),Z3651⟩,⟨Z496,Z1656,(R Z2460 u64 64),Z3880⟩,⟨Z723,Z1848,(R u37 (R u21 Z2720 21) 37),Z3969⟩,⟨Z972,(R u120 Z2049 120),(R u57 Z2952 57),(R Z4067 u32 32)⟩⟩,⟨⟨Z186,(R u27 Z1358 27),Z2348,Z3718⟩,⟨Z539,Z1729,Z2541,Z3906⟩,⟨Z777,(R u101 Z1894 101),Z2797,Z3990⟩,⟨(R Z1041 u92 92),(R u121 Z2102 121),(R Z3181 u64 64),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4117,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),Z2214,Z3317⟩,⟨(R Z352 u69 69),Z1539,Z2379,Z3776⟩,⟨Z619,Z1787,(R Z2616 u59 59),(R Z3932 u12 12)⟩,⟨Z824,(R u101 Z1940 101),(R u120 Z2908 120),Z4014⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4143,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1213,(R u60 Z2237 60),Z3495⟩,⟨(R u65 Z449 65),Z1587,Z2413,Z3861⟩,⟨Z671,Z1818,Z2677,Z3952⟩,⟨Z924,Z2009,(R u121 Z2938 121),(R Z4037 u26 26)⟩⟩,⟨⟨Z174,(R u121 Z1280 121),Z2332,Z3656⟩,⟨Z500,(R u37 (R u1 Z1666 1) 37),Z2476,Z3885⟩,⟨Z748,Z1857,(R u101 (R u85 Z2746 85) 101),Z3973⟩,⟨Z1016,(R u120 Z2054 120),Z3105,(R Z4071 u32 32)⟩⟩,⟨⟨Z261,(R u85 Z1475 85),Z2361,Z3724⟩,⟨Z547,Z1751,Z2564,Z3911⟩,⟨Z792,(R u101 Z1901 101),(R u63 Z2824 63),Z3994⟩,⟨(R u85 Z1065 85),Z2139,Z3204,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4103,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2164 u108 108) u122 122),(R Z3210 u122 122)⟩,⟨(R Z296 u69 69),Z1510,Z2368,Z3758⟩,⟨Z592,Z1757,Z2586,(R Z3920 u12 12)⟩,⟨Z810,(R u37 Z1908 37),(R u120 Z2842 120),Z3999⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4125,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,(R Z2220 u108 108),Z3327⟩,⟨Z405,Z1544,(R u63 Z2388 63),Z3810⟩,⟨Z648,Z1798,Z2642,Z3940⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1969 37),(R u57 Z2916 57),(R Z4022 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4158,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1221 120),(R u101 Z2307 101),Z3579⟩,⟨(R (R Z480 u12 12) u26 26),Z1636,(R Z2432 u127 127),Z3868⟩,⟨Z695,Z1830,(R u120 Z2686 120),Z3961⟩,⟨Z932,Z2026,(R u121 Z2943 121),(R Z4042 u26 26)⟩⟩,⟨⟨Z179,(R Z1339 u122 122),Z2341,Z3668⟩,⟨Z507,(R u101 (R u65 Z1698 65) 101),Z2485,Z3898⟩,⟨Z765,(R Z1869 u108 108),(R Z2776 u56 56),(R Z3981 u20 20)⟩,⟨Z1031,(R u57 Z2067 57),(R u63 (R u57 Z3118 57) 63),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4107,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),(R (R Z2169 u108 108) u122 122),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z309,Z1529,Z2372,Z3762⟩,⟨(R Z612 u92 92),Z1762,(R Z2592 u122 122),(R (R Z3925 u12 12) u32 32)⟩,⟨Z815,(R u101 Z1932 101),(R u120 Z2893 120),Z4003⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4133,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),Z2225,Z3339⟩,⟨(R u65 Z434 65),Z1551,(R u63 Z2394 63),Z3830⟩,⟨Z660,Z1808,Z2646,(R Z3944 u26 26)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1986 101),(R u57 Z2925 57),(R Z4026 u20 20)⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1227 120),(R u101 Z2316 101),Z3620⟩,⟨Z489,(R Z1653 u92 92),(R Z2456 u64 64),Z3876⟩,⟨Z718,Z1843,(R u37 (R u21 Z2710 21) 37),(R Z3966 u32 32)⟩,⟨(R u27 Z956 27),(R u120 Z2045 120),(R u60 (R u57 Z2948 57) 60),(R Z4048 u26 26)⟩⟩,⟨⟨Z183,(R u28 (R u27 Z1347 27) 28),Z2345,Z3713⟩,⟨(R u27 Z529 27),Z1723,(R u57 Z2490 57),(R Z3903 u32 32)⟩,⟨Z774,(R u101 Z1890 101),(R u120 Z2792 120),(R Z3987 u32 32)⟩,⟨Z1038,(R u121 Z2093 121),Z3158,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4114,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1106 85),(R Z2194 u59 59),Z3306⟩,⟨Z344,Z1536,Z2376,Z3773⟩,⟨(R (R Z616 u92 92) u108 108),Z1773,Z2601,(R Z3929 u12 12)⟩,⟨Z821,(R u101 Z1937 101),(R u120 Z2903 120),Z4007⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4139,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),(R u60 Z2231 60),Z3458⟩,⟨(R u65 Z443 65),(R u63 (R u27 Z1572 27) 63),(R u63 Z2402 63),Z3858⟩,⟨(R Z668 u69 69),Z1813,(R u60 Z2661 60),Z3949⟩,⟨Z920,(R u101 Z1996 101),(R u121 Z2935 121),(R Z4032 u20 20)⟩⟩,⟨⟨Z141,(R u57 (R u27 Z1251 27) 57),Z2325,Z3652⟩,⟨Z497,(R Z1657 u92 92),(R Z2461 u64 64),Z3881⟩,⟨Z724,Z1850,(R u101 (R u85 Z2736 85) 101),Z3970⟩,⟨Z981,Z2050,(R u57 Z2954 57),(R Z4068 u32 32)⟩⟩,⟨⟨Z187,(R (R u27 Z1367 27) u59 59),Z2356,Z3719⟩,⟨Z542,Z1732,Z2553,Z3907⟩,⟨Z779,(R u101 Z1895 101),Z2804,Z3991⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),(R Z3184 u64 64),Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4118,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1110 85),Z2215,Z3318⟩,⟨Z386,Z1540,Z2380,Z3780⟩,⟨Z621,Z1788,(R Z2618 u59 59),(R Z3933 u12 12)⟩,⟨Z827,(R u101 Z1941 101),(R u120 Z2909 120),(R (R Z4017 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1214,(R u60 Z2240 60),Z3517⟩,⟨Z455,(R (R Z1601 u91 91) u127 127),Z2415,Z3862⟩,⟨Z672,Z1820,(R u120 Z2679 120),Z3953⟩,⟨Z925,Z2011,(R u121 Z2939 121),(R Z4038 u26 26)⟩⟩,⟨⟨Z175,Z1331,Z2333,Z3658⟩,⟨Z501,(R u37 (R u1 Z1672 1) 37),Z2477,Z3886⟩,⟨Z749,(R Z1865 u108 108),Z2753,Z3974⟩,⟨Z1018,(R u120 Z2056 120),(R u63 (R u57 Z3106 57) 63),(R Z4072 u32 32)⟩⟩,⟨⟨Z262,(R u85 Z1481 85),Z2362,Z3735⟩,⟨Z551,Z1752,Z2565,Z3913⟩,⟨Z804,(R u101 (R Z1904 u69 69) 101),(R u63 Z2826 63),Z3995⟩,⟨(R u85 Z1066 85),Z2140,(R Z3205 u122 122),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4104,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1076,(R (R Z2166 u108 108) u122 122),(R u63 Z3231 63)⟩,⟨(R Z297 u69 69),Z1520,Z2369,Z3759⟩,⟨Z593,Z1758,(R Z2588 u122 122),(R Z3921 u12 12)⟩,⟨Z811,(R u37 Z1910 37),(R Z2858 u127 127),Z4000⟩⟩,⟨⟨⟨Z61,Z4126,Z61,Z61⟩,(R u21 Z1140 21),(R Z2221 u108 108),Z3328⟩,⟨Z406,Z1545,Z2389,Z3820⟩,⟨Z650,Z1799,Z2643,Z3941⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1970 37),(R u57 Z2917 57),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4159,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u120 Z1223 120),(R u101 Z2310 101),Z3589⟩,⟨(R (R Z482 u12 12) u26 26),Z1646,(R Z2434 u127 127),Z3873⟩,⟨Z697,Z1839,Z2689,Z3962⟩,⟨Z934,Z2029,(R u121 Z2944 121),(R Z4043 u26 26)⟩⟩,⟨⟨Z180,(R (R Z1340 u92 92) u122 122),Z2342,Z3670⟩,⟨Z510,(R u101 (R u65 Z1703 65) 101),(R Z2486 u108 108),Z3899⟩,⟨Z771,(R Z1870 u108 108),(R Z2777 u56 56),(R Z3982 u20 20)⟩,⟨Z1034,(R u57 Z2070 57),(R u121 Z3137 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4108,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1086 21),Z2170,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z331,Z1530,Z2373,Z3763⟩,⟨(R Z613 u108 108),Z1763,(R Z2593 u122 122),(R Z3926 u12 12)⟩,⟨Z816,(R u101 Z1933 101),(R u120 Z2894 120),Z4004⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4134,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R u60 Z2226 60),Z3341⟩,⟨(R u65 Z437 65),Z1553,(R u63 Z2398 63),Z3833⟩,⟨Z663,Z1809,Z2647,(R Z3946 u32 32)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1987 101),(R u57 Z2926 57),(R Z4027 u20 20)⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1228 120),(R u101 Z2317 101),Z3644⟩,⟨Z491,(R Z1654 u92 92),(R Z2458 u64 64),Z3878⟩,⟨Z719,Z1844,(R u37 (R u21 Z2716 21) 37),Z3967⟩,⟨Z968,(R u120 Z2047 120),(R u60 (R u57 Z2949 57) 60),(R Z4065 u32 32)⟩⟩,⟨⟨Z184,(R u28 (R u27 Z1349 27) 28),Z2346,Z3715⟩,⟨(R u27 Z531 27),Z1726,Z2511,Z3904⟩,⟨Z775,(R u101 Z1891 101),(R u120 Z2793 120),(R Z3988 u32 32)⟩,⟨(R Z1039 u92 92),(R u121 Z2096 121),(R Z3179 u64 64),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4115,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),(R Z2195 u59 59),(R u120 Z3310 120)⟩,⟨(R Z347 u69 69),Z1537,Z2377,Z3774⟩,⟨(R (R Z617 u92 92) u108 108),Z1774,Z2606,(R Z3930 u12 12)⟩,⟨Z822,(R u101 Z1938 101),(R u120 Z2906 120),Z4008⟩⟩,⟨⟨⟨Z87,Z4141,Z87,Z87⟩,(R u85 Z1170 85),Z2234,Z3467⟩,⟨(R u65 Z446 65),(R u63 Z1573 63),Z2409,Z3859⟩,⟨(R Z669 u69 69),Z1814,(R u120 Z2674 120),Z3950⟩,⟨Z922,(R u101 Z1997 101),(R u121 Z2936 121),(R (R Z4035 u26 26) u32 32)⟩⟩,⟨⟨Z172,(R u121 Z1268 121),Z2329,Z3653⟩,⟨Z498,(R Z1658 u92 92),Z2465,Z3882⟩,⟨Z727,Z1851,(R u101 (R u85 Z2742 85) 101),Z3971⟩,⟨(R Z983 u91 91),(R u120 Z2051 120),(R u121 Z3039 121),(R Z4069 u32 32)⟩⟩,⟨⟨Z190,(R u21 Z1449 21),Z2358,Z3721⟩,⟨Z543,Z1749,Z2562,Z3909⟩,⟨Z781,(R u101 Z1896 101),Z2806,Z3992⟩,⟨(R u85 Z1060 85),Z2117,Z3199,Z4088⟩⟩⟩,⟨⟨⟨⟨Z35,Z4119,Z35,Z35⟩,(R u85 Z1111 85),(R Z2217 u108 108),Z3321⟩,⟨Z402,Z1541,Z2381,Z3782⟩,⟨Z622,Z1791,(R Z2619 u59 59),(R Z3934 u12 12)⟩,⟨Z830,Z1958,(R u120 Z2910 120),(R (R Z4019 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4148,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u120 Z1215 120),Z2276,Z3521⟩,⟨Z459,(R (R Z1605 u91 91) u127 127),Z2417,Z3863⟩,⟨Z674,Z1821,(R u120 Z2680 120),Z3954⟩,⟨Z927,Z2016,(R u121 Z2940 121),(R Z4039 u26 26)⟩⟩,⟨⟨Z176,(R (R Z1336 u92 92) u122 122),Z2335,Z3661⟩,⟨Z502,(R u37 (R u1 Z1677 1) 37),(R Z2482 u108 108),(R Z3895 u12 12)⟩,⟨Z751,(R Z1866 u108 108),Z2770,Z3975⟩,⟨Z1019,(R u120 Z2057 120),(R u57 Z3111 57),(R Z4073 u32 32)⟩⟩,⟨⟨Z284,(R u85 Z1487 85),Z2365,Z3737⟩,⟨Z556,Z1753,Z2567,Z3916⟩,⟨Z806,Z1905,(R Z2829 u56 56),Z3996⟩,⟨(R u85 Z1068 85),Z2141,(R Z3206 u122 122),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4105,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1081 21),(R (R Z2167 u108 108) u122 122),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R Z298 u69 69),(R (R Z1521 u26 26) u32 32),Z2370,Z3760⟩,⟨Z596,Z1760,(R Z2589 u122 122),(R (R Z3922 u12 12) u20 20)⟩,⟨Z813,(R u37 Z1911 37),(R u120 Z2888 120),Z4001⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4128,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1144 21),Z2222,Z3329⟩,⟨(R u1 Z408 1),Z1546,(R u63 Z2390 63),Z3824⟩,⟨Z656,Z1800,Z2644,Z3942⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1972 37),(R u57 Z2923 57),(R Z4024 u20 20)⟩⟩,⟨⟨(R u65 Z126 65),Z1225,(R u101 Z2311 101),Z3591⟩,⟨Z486,Z1647,Z2435,Z3874⟩,⟨Z700,Z1840,(R u120 Z2692 120),(R Z3963 u20 20)⟩,⟨Z936,Z2042,(R (R u121 Z2945 121) u122 122),(R Z4044 u26 26)⟩⟩,⟨⟨Z181,(R u28 (R u27 Z1342 27) 28),Z2343,Z3707⟩,⟨Z512,(R u101 (R u65 Z1704 65) 101),(R Z2487 u108 108),(R Z3900 u20 20)⟩,⟨Z772,(R u37 (R Z1888 u5 5) 37),(R u120 Z2790 120),(R Z3983 u26 26)⟩,⟨(R Z1036 u92 92),(R u57 Z2074 57),(R u121 Z3138 121),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4109,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),(R Z2191 u59 59),(R u120 Z3304 120)⟩,⟨Z334,Z1532,Z2374,Z3764⟩,⟨(R (R Z614 u92 92) u108 108),Z1765,Z2594,(R Z3927 u12 12)⟩,⟨Z819,(R u101 Z1934 101),(R u120 Z2895 120),Z4005⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4135,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),Z2228,Z3412⟩,⟨(R u65 Z440 65),(R u63 (R u27 Z1566 27) 63),(R u63 Z2399 63),Z3835⟩,⟨(R Z665 u69 69),Z1810,(R u60 Z2649 60),Z3947⟩,⟨Z883,(R u101 Z1988 101),(R u57 Z2928 57),(R Z4028 u20 20)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,(R u101 Z2320 101),Z3645⟩,⟨Z495,(R Z1655 u92 92),(R Z2459 u64 64),Z3879⟩,⟨Z720,Z1845,(R u37 (R u21 Z2719 21) 37),Z3968⟩,⟨Z969,Z2048,(R u57 Z2951 57),(R Z4066 u32 32)⟩⟩,⟨⟨Z185,(R u27 Z1353 27),Z2347,Z3716⟩,⟨(R u27 Z532 27),Z1727,(R u121 Z2516 121),Z3905⟩,⟨Z776,(R u101 Z1892 101),(R u120 Z2794 120),Z3989⟩,⟨(R Z1040 u92 92),(R u121 Z2100 121),(R Z3180 u64 64),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1108 85),Z2213,(R (R Z3313 u124 124) u127 127)⟩,⟨(R Z349 u69 69),Z1538,Z2378,Z3775⟩,⟨Z618,Z1785,(R Z2615 u59 59),(R Z3931 u12 12)⟩,⟨Z823,(R u101 Z1939 101),(R u120 Z2907 120),Z4013⟩⟩,⟨⟨⟨Z88,Z4142,Z88,Z88⟩,Z1180,(R u60 Z2235 60),Z3488⟩,⟨(R u65 Z447 65),Z1582,Z2412,Z3860⟩,⟨(R Z670 u69 69),Z1817,Z2676,Z3951⟩,⟨Z923,(R u101 Z1998 101),(R u121 Z2937 121),(R Z4036 u26 26)⟩⟩,⟨⟨Z173,(R u121 Z1271 121),Z2330,Z3654⟩,⟨Z499,Z1659,Z2475,Z3883⟩,⟨Z747,Z1856,(R u101 (R u85 Z2745 85) 101),Z3972⟩,⟨(R Z988 u91 91),(R u120 Z2053 120),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z4070 u32 32)⟩⟩,⟨⟨Z247,Z1470,Z2359,Z3722⟩,⟨Z545,Z1750,Z2563,Z3910⟩,⟨Z786,(R u101 Z1898 101),(R u63 Z2823 63),Z3993⟩,⟨(R u85 Z1062 85),Z2138,Z3200,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4122,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1112 85),(R Z2218 u108 108),Z3322⟩,⟨Z403,Z1542,Z2382,Z3784⟩,⟨Z645,Z1796,Z2627,(R Z3935 u12 12)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1960 37),(R u120 Z2911 120),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4149,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1217 120),Z2299,Z3524⟩,⟨Z466,Z1634,Z2421,Z3864⟩,⟨Z677,Z1824,Z2683,Z3956⟩,⟨Z929,Z2020,(R u121 Z2941 121),(R Z4040 u26 26)⟩⟩,⟨⟨Z177,(R (R Z1337 u92 92) u122 122),Z2336,Z3663⟩,⟨Z504,(R u37 (R u1 Z1678 1) 37),(R Z2483 u108 108),Z3896⟩,⟨Z752,Z1867,Z2771,Z3976⟩,⟨Z1027,Z2059,(R u57 Z3112 57),(R Z4074 u32 32)⟩⟩,⟨⟨Z288,(R u85 Z1488 85),Z2366,Z3739⟩,⟨(R Z559 u91 91),Z1754,Z2577,(R Z3918 u12 12)⟩,⟨Z808,(R u37 Z1906 37),(R u120 Z2838 120),Z3997⟩,⟨(R u85 Z1069 85),Z2143,(R Z3207 u122 122),Z4099⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
