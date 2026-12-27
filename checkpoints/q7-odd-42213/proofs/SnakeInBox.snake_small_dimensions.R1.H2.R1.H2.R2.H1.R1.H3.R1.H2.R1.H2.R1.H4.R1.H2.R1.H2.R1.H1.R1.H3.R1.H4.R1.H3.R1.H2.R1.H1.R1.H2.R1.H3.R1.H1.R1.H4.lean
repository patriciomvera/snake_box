import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s1882677 : Store4 := (node (node (node (node (node (lf 57349) (lf 499761) (lf 3547567) (lf 57349)) (node (lf 47830836371463) (lf 102762974726248130400518164) (lf 3342663) (lf 47830836371463)) (node (lf 725166411895472272) (lf 123709890896033) (lf 85771570872336) (lf 725166411895472272)) (node (lf 11363716796102272647188) (lf 958547) (lf 136354475212896) (lf 11363716796102272647188))) (node (node (lf 1122313) (lf 15503909063) (lf 3408153) (lf 1122313)) (node (lf 119307280490633) (lf 14564384981) (lf 3178845) (lf 119307280490633)) (node (lf 10847144907794660253702) (lf 15571132612) (lf 126454038577176) (lf 10847144907794660253702)) (node (lf 12752183446) (lf 7852564565) (lf 12752183446) (lf 12752183446))) (node (node (lf 9961593105863934074886) (lf 5167947789) (lf 3457321) (lf 9961593105863934074886)) (node (lf 51129505521685) (lf 6376087635) (lf 3539301) (lf 51129505521685)) (node (lf 4094042157) (lf 57731273498665) (lf 123155906297886) (lf 4094042157)) (node (lf 4228341811) (lf 8389615675) (lf 4228341811) (lf 4228341811))) (node (node (lf 46731190509573) (lf 1712273) (lf 3473719) (lf 46731190509573)) (node (lf 18144022437905) (lf 123709890977949) (lf 3375481) (lf 18144022437905)) (node (lf 26941055115281) (lf 1908905) (lf 123156577386536) (lf 26941055115281)) (node (lf 139100905971869) (lf 16779165886) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1409359877) (lf 1613893) (lf 3227913) (lf 1409359877)) (node (lf 100615985504407) (lf 103367511432038939215151126) (lf 3260747) (lf 100615985504407)) (node (lf 55528894308389) (lf 123709555343520) (lf 98965710602256) (lf 55528894308389)) (node (lf 1499191) (lf 1007699) (lf 138553901154406) (lf 1499191))) (node (node (lf 9739988966106397196292) (lf 1044953874094915720) (lf 3326235) (lf 9739988966106397196292)) (node (lf 7969822190145161576584) (lf 123709622509721) (lf 3293533) (lf 7969822190145161576584)) (node (lf 26940786663461) (lf 57731273252903) (lf 1277980) (lf 26940786663461)) (node (lf 101717107875993) (lf 8121147479) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 82209907429036952849072136) (lf 1695823) (lf 3244331) (lf 82209907429036952849072136)) (node (lf 85837127663781805736280076) (lf 1810525) (lf 3178861) (lf 85837127663781805736280076)) (node (lf 7315365933) (lf 15638257893) (lf 1376296) (lf 7315365933)) (node (lf 1548349) (lf 16980599003) (lf 1548349) (lf 1548349))) (node (node (lf 99516339658901) (lf 6107603027) (lf 3162431) (lf 99516339658901)) (node (lf 2214830105) (lf 139103322218701) (lf 3506553) (lf 2214830105)) (node (lf 3691421747) (lf 1639378441399271468) (lf 100067638165556) (lf 3691421747)) (node (lf 4228309039) (lf 1024121) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 4630683653) (lf 1459221259950268420) (lf 3522833) (lf 4630683653)) (node (lf 18143619768341) (lf 118761685827734) (lf 3424597) (lf 18143619768341)) (node (lf 10773348923201055662084) (lf 1876069) (lf 138548129792016) (lf 10773348923201055662084)) (node (lf 11437260579116744491030) (lf 111830139851395718072385586) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 11342585993) (lf 745549) (lf 3309861) (lf 11342585993)) (node (lf 50029859676187) (lf 15101272277) (lf 3318163) (lf 50029859676187)) (node (lf 10920940892388331929608) (lf 108203214755541699262988326) (lf 123155772080156) (lf 10920940892388331929608)) (node (lf 136901614280873) (lf 7986667575) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 82814444134824463330082835) (lf 5302181903) (lf 3309875) (lf 82814444134824463330082835)) (node (lf 34636696838159) (lf 53332555767885) (lf 3244399) (lf 34636696838159)) (node (lf 4228243495) (lf 136904835915945) (lf 1753174) (lf 4228243495)) (node (lf 68723570860061) (lf 68726792364093) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 47830433718291) (lf 14698602707) (lf 3178821) (lf 47830433718291)) (node (lf 88521357631641) (lf 53332690034775) (lf 3219847) (lf 88521357631641)) (node (lf 3691405331) (lf 201218077605934) (lf 138550545711156) (lf 3691405331)) (node (lf 34638307647519) (lf 3187075) (lf 34638307647519) (lf 34638307647519)))) (node (node (node (lf 4764803079) (lf 56630687948871) (lf 3227927) (lf 4764803079)) (node (lf 10330573015638421454856) (lf 48934106603545) (lf 3359063) (lf 10330573015638421454856)) (node (lf 30239321546759) (lf 107598678076773038304280612) (lf 98966247473176) (lf 30239321546759)) (node (lf 11437512784544503480342) (lf 8121131109) (lf 11437512784544503480342) (lf 11437512784544503480342))) (node (node (lf 9887797121270329483268) (lf 14631420108) (lf 3260711) (lf 9887797121270329483268)) (node (lf 33537051025429) (lf 16711884953) (lf 3342691) (lf 33537051025429)) (node (lf 483373) (lf 15571148998) (lf 1294366) (lf 483373)) (node (lf 1116994424494424216) (lf 16712007864) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 46732801122323) (lf 15101206735) (lf 3506485) (lf 46732801122323)) (node (lf 855771900802154638) (lf 68725718556701) (lf 3359091) (lf 855771900802154638)) (node (lf 3288719401) (lf 16712016101) (lf 2031736) (lf 3288719401)) (node (lf 4094009373) (lf 139105000063164) (lf 4094009373) (lf 4094009373))) (node (node (lf 47830433718279) (lf 102762974726248130400632900) (lf 3342661) (lf 47830433718279)) (node (lf 123705863954577) (lf 52232641437727) (lf 3416479) (lf 123705863954577)) (node (lf 33538661834773) (lf 15906709713) (lf 138550679928886) (lf 33538661834773)) (node (lf 4228358177) (lf 3293443) (lf 4228358177) (lf 4228358177))))) (node (node (node (node (lf 155653) (lf 499745) (lf 3383707) (lf 155653)) (node (lf 47832447049751) (lf 1761367) (lf 3162443) (lf 47832447049751)) (node (lf 29140078370853) (lf 123709823844560) (lf 86871082516496) (lf 29140078370853)) (node (lf 11363716799950764670996) (lf 958515) (lf 138553498501216) (lf 11363716799950764670996))) (node (node (lf 22541666164743) (lf 126458200178887) (lf 3473689) (lf 22541666164743)) (node (lf 6789122479188201341064) (lf 136903762043093) (lf 3195229) (lf 6789122479188201341064)) (node (lf 10847144912192706764806) (lf 15839568068) (lf 136349643374616) (lf 10847144912192706764806)) (node (lf 101717107974313) (lf 7852564533) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 13825605775) (lf 7315628109) (lf 3522857) (lf 13825605775)) (node (lf 51129237020685) (lf 8255168603) (lf 3359079) (lf 51129237020685)) (node (lf 7315267629) (lf 66527500754985) (lf 125354929586206) (lf 7315267629)) (node (lf 4228341787) (lf 8255135803) (lf 4228341787) (lf 4228341787))) (node (node (lf 46732801187861) (lf 15101206673) (lf 3522871) (lf 46732801187861)) (node (lf 2214846489) (lf 139103053766813) (lf 3408249) (lf 2214846489)) (node (lf 3288702993) (lf 16712016041) (lf 125355600674856) (lf 3288702993)) (node (lf 1564735) (lf 2048190) (lf 1564735) (lf 1564735)))) (node (node (node (lf 4630585349) (lf 55531042086981) (lf 3326217) (lf 4630585349)) (node (lf 118209782161559) (lf 103367511405016791359471638) (lf 3293515) (lf 118209782161559)) (node (lf 55528088969221) (lf 1013430876934635680) (lf 123154966773776) (lf 55528088969221)) (node (lf 34638307680279) (lf 1007667) (lf 34638307680279) (lf 34638307680279))) (node (node (lf 9740061023700435124228) (lf 1044953874766020744) (lf 3522845) (lf 9740061023700435124228)) (node (lf 7969822190145161560200) (lf 16711885015) (lf 3342685) (lf 7969822190145161560200)) (node (lf 26940786647049) (lf 56631493189671) (lf 92369446043676) (lf 26940786647049)) (node (lf 136901614297257) (lf 8121147447) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 97317584773257) (lf 5436465223) (lf 3309867) (lf 97317584773257)) (node (lf 1302559) (lf 53332555817045) (lf 3309933) (lf 1302559)) (node (lf 3288719399) (lf 16712016103) (lf 1474612) (lf 3288719399)) (node (lf 4094124085) (lf 2072701) (lf 4094124085) (lf 4094124085))) (node (node (lf 1237015) (lf 5704933395) (lf 3350935) (lf 1237015)) (node (lf 2214830097) (lf 123709890863261) (lf 3539321) (lf 2214830097)) (node (lf 3959857203) (lf 16980484325) (lf 123157382692916) (lf 3959857203)) (node (lf 4228309023) (lf 1024097) (lf 4228309023) (lf 4228309023)))) (node (node (node (lf 4630814725) (lf 15369609413) (lf 3490067) (lf 4630814725)) (node (lf 13745439023113) (lf 1777753) (lf 3473749) (lf 13745439023113)) (node (lf 10773348927599370608644) (lf 55531981545509) (lf 85772107743256) (lf 10773348927599370608644)) (node (lf 11437512784544503578662) (lf 2056403) (lf 11437512784544503578662) (lf 11437512784544503578662))) (node (node (lf 11342651529) (lf 745551) (lf 3326245) (lf 11342651529)) (node (lf 10404369013426501156891) (lf 16711885013) (lf 3342687) (lf 10404369013426501156891)) (node (lf 10920940892388331913224) (lf 108203214782563847118569510) (lf 125354795368476) (lf 10920940892388331913224)) (node (lf 136901614280857) (lf 2039929) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 1220629) (lf 7449862223) (lf 3391797) (lf 1220629)) (node (lf 52231030431767) (lf 68725987057749) (lf 3285391) (lf 52231030431767)) (node (lf 3154436111) (lf 16712016101) (lf 1835104) (lf 3154436111)) (node (lf 4094074925) (lf 114852565098911132447113276) (lf 4094074925) (lf 4094074925))) (node (node (lf 30238650343447) (lf 119861130461395) (lf 3227973) (lf 30238650343447)) (node (lf 123705863954589) (lf 53332690001999) (lf 3309947) (lf 123705863954589)) (node (lf 3959840787) (lf 1958119) (lf 123157516910646) (lf 3959840787)) (node (lf 11732412989545260630046) (lf 3195139) (lf 11732412989545260630046) (lf 11732412989545260630046)))) (node (node (node (lf 2617434119) (lf 56630687883271) (lf 3277079) (lf 2617434119)) (node (lf 10330573015638421438472) (lf 66526426882073) (lf 3539287) (lf 10330573015638421438472)) (node (lf 56628540153895) (lf 107598678058756990325784612) (lf 100065759117336) (lf 56628540153895)) (node (lf 12752191671) (lf 8121131093) (lf 12752191671) (lf 12752191671))) (node (node (lf 9887797121271134789636) (lf 5436448837) (lf 3309863) (lf 9887797121271134789636)) (node (lf 51129237069845) (lf 9150593986187843240088) (lf 3375461) (lf 51129237069845)) (node (lf 483375) (lf 130857454854342) (lf 92369580261406) (lf 483375)) (node (lf 4228358203) (lf 16711876792) (lf 4228358203) (lf 4228358203))) (node (node (lf 46731190542357) (lf 15101206733) (lf 3522869) (lf 46731190542357)) (node (lf 1318945) (lf 105181121531399715726917660) (lf 3391859) (lf 1318945)) (node (lf 26941189333009) (lf 15638241449) (lf 2064508) (lf 26941189333009)) (node (lf 33538661785629) (lf 139104999932092) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 47832447000599) (lf 102762089264516544363790356) (lf 3162439) (lf 47832447000599)) (node (lf 123705863938201) (lf 12913153249393756454942) (lf 3441021) (lf 123705863938201)) (node (lf 11363464594523139899412) (lf 130857454665904) (lf 125358687682646) (lf 11363464594523139899412)) (node (lf 4228259873) (lf 3318163) (lf 4228259873) (lf 4228259873))))) (node (node (node (node (lf 155655) (lf 401441) (lf 3178761) (lf 155655)) (node (lf 47832446984199) (lf 52232641372183) (lf 3195211) (lf 47832446984199)) (node (lf 55528357437477) (lf 123709823844512) (lf 1179664) (lf 55528357437477)) (node (lf 12349513876) (lf 974899) (lf 126459138850916) (lf 12349513876))) (node (node (lf 22541666164741) (lf 1044953874766020804) (lf 3522841) (lf 22541666164741)) (node (lf 7969714099905612644488) (lf 15101272279) (lf 3244381) (lf 7969714099905612644488)) (node (lf 10847144912193109417990) (lf 129757943210180) (lf 138548666662936) (lf 10847144912193109417990)) (node (lf 101717107974297) (lf 7852433461) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 1187857) (lf 14832738501) (lf 3162411) (lf 1187857)) (node (lf 51131384569877) (lf 104576584825608357357961242) (lf 3457383) (lf 51131384569877)) (node (lf 4094009381) (lf 66527500738601) (lf 126454441230366) (lf 4094009381)) (node (lf 8254906427) (lf 1702428837122097210) (lf 8254906427) (lf 8254906427))) (node (node (lf 46732801122309) (lf 1728595) (lf 3244349) (lf 46732801122309)) (node (lf 2214846481) (lf 123709890928845) (lf 3449251) (lf 2214846481)) (node (lf 3288670225) (lf 1941613) (lf 126455112319016) (lf 3288670225)) (node (lf 4228341815) (lf 1949886) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 4630618117) (lf 55531042021381) (lf 3244301) (lf 4630618117)) (node (lf 117658348617879) (lf 118761685926086) (lf 3342667) (lf 117658348617879)) (node (lf 55528894341157) (lf 6913040483) (lf 125353990062096) (lf 55528894341157)) (node (lf 30239992635415) (lf 811059) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 9740061028098481635332) (lf 1044953874766004360) (lf 3522847) (lf 9740061028098481635332)) (node (lf 17044376608787) (lf 14564384921) (lf 3162463) (lf 17044376608787)) (node (lf 10920940892388331929636) (lf 108203214782563847118798918) (lf 98966515908636) (lf 10920940892388331929636)) (node (lf 136901614297241) (lf 7986798679) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 1543675923) (lf 6375989319) (lf 3326251) (lf 1543675923)) (node (lf 52231030448159) (lf 68725718605909) (lf 3342701) (lf 52231030448159)) (node (lf 4228259887) (lf 1908967) (lf 1490998) (lf 4228259887)) (node (lf 4094124061) (lf 68727732019293) (lf 4094124061) (lf 4094124061))) (node (node (lf 17044108140563) (lf 6107586579) (lf 3522881) (lf 17044108140563)) (node (lf 2214797329) (lf 139103322218653) (lf 3162491) (lf 2214797329)) (node (lf 3557187603) (lf 16980484301) (lf 125356405981236) (lf 3557187603)) (node (lf 4228243487) (lf 991329) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 1543577607) (lf 125358554316997) (lf 3178773) (lf 1543577607)) (node (lf 10330573015638421454868) (lf 53332287348821) (lf 3490133) (lf 10330573015638421454868)) (node (lf 30239724216359) (lf 59930162274341) (lf 86871619387416) (lf 30239724216359)) (node (lf 11437512784544503578646) (lf 2048210) (lf 11437512784544503578646) (lf 11437512784544503578646))) (node (node (lf 92369178460297) (lf 181425459019852) (lf 3162407) (lf 92369178460297)) (node (lf 10404369013426501148690) (lf 16711950553) (lf 3514795) (lf 10404369013426501148690)) (node (lf 127555698237576) (lf 130857454854342) (lf 126454307012636) (lf 127555698237576)) (node (lf 136901614182553) (lf 13872496543863466164312) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 46730922074131) (lf 6375989263) (lf 3424565) (lf 46730922074131)) (node (lf 86440483642843358226989070) (lf 68725718556749) (lf 3342703) (lf 86440483642843358226989070)) (node (lf 7449600047) (lf 1908965) (lf 1867876) (lf 7449600047)) (node (lf 4094074909) (lf 139104127525053) (lf 4094074909) (lf 4094074909))) (node (node (lf 47830836387863) (lf 1744981) (lf 3260741) (lf 47830836387863)) (node (lf 88521357598865) (lf 53332690001951) (lf 3342715) (lf 88521357598865)) (node (lf 11289668611578937106450) (lf 1958095) (lf 125356540198966) (lf 11289668611578937106450)) (node (lf 12819292319) (lf 3227907) (lf 12819292319) (lf 12819292319)))) (node (node (node (lf 4764917767) (lf 1468229558850871302) (lf 3293463) (lf 4764917767)) (node (lf 88520954929301) (lf 66526426865689) (lf 3359067) (lf 88520954929301)) (node (lf 56627600613383) (lf 107598678076773038304034852) (lf 123155503644696) (lf 56627600613383)) (node (lf 104465954168982) (lf 8121131061) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 25840603766799) (lf 6241755205) (lf 3375401) (lf 25840603766799)) (node (lf 51131384569883) (lf 6376104027) (lf 3391845) (lf 51131384569883)) (node (lf 163831125229612) (lf 1908841) (lf 98966650126366) (lf 163831125229612)) (node (lf 4094124083) (lf 136904768684216) (lf 4094124083) (lf 4094124083))) (node (node (lf 46730922074117) (lf 1843409) (lf 3359031) (lf 46730922074117)) (node (lf 18144022470681) (lf 123709890978005) (lf 3539315) (lf 18144022470681)) (node (lf 3288719377) (lf 2040041) (lf 98967321215016) (lf 3288719377)) (node (lf 68723570810909) (lf 139104060407996) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 47830836371475) (lf 102762974726248130400632852) (lf 3211591) (lf 47830836371475)) (node (lf 123705863938193) (lf 1843297) (lf 3383707) (lf 123705863938193)) (node (lf 11363716799950764785700) (lf 129757943038128) (lf 125359358771296) (lf 11363716799950764785700)) (node (lf 516129) (lf 3326211) (lf 516129) (lf 516129))))) (node (node (node (node (lf 141838207991812) (lf 1441185969645944864) (lf 3211529) (lf 141838207991812)) (node (lf 84022336846697872777953286) (lf 103367511432038939215151174) (lf 3244363) (lf 84022336846697872777953286)) (node (lf 29139809902597) (lf 123709823778976) (lf 92368640737296) (lf 29139809902597)) (node (lf 12617949332) (lf 1007715) (lf 138553766936676) (lf 12617949332))) (node (node (lf 22541666230281) (lf 1044949476048404616) (lf 3244315) (lf 22541666230281)) (node (lf 7969822186296669536392) (lf 136904298930391) (lf 3277149) (lf 7969822186296669536392)) (node (lf 1384489) (lf 1892455) (lf 86871887822876) (lf 1384489)) (node (lf 136901614297269) (lf 8121147495) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 82209907429036952849072140) (lf 15906480325) (lf 3195179) (lf 82209907429036952849072140)) (node (lf 85835946946058649289785356) (lf 14832853203) (lf 3539303) (lf 85835946946058649289785356)) (node (lf 3020201997) (lf 15638257893) (lf 138549069316126) (lf 3020201997)) (node (lf 3959840795) (lf 2072827) (lf 3959840795) (lf 3959840795))) (node (node (lf 83417800140907063963435012) (lf 5839167571) (lf 3309885) (lf 83417800140907063963435012)) (node (lf 18143888220177) (lf 139103322218709) (lf 3473785) (lf 18143888220177)) (node (lf 11879645328) (lf 68726792429613) (lf 138549740404776) (lf 11879645328)) (node (lf 4228341791) (lf 8389599329) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 2483200005) (lf 1459212463857246212) (lf 3326223) (lf 2483200005)) (node (lf 1253401) (lf 118761685926038) (lf 3391829) (lf 1253401)) (node (lf 55528894275589) (lf 194620404039779) (lf 126453501706256) (lf 55528894275589)) (node (lf 34638307581975) (lf 679987) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 10268844169) (lf 647245) (lf 3178789) (lf 10268844169)) (node (lf 32437673631771) (lf 136903762043033) (lf 3211615) (lf 32437673631771)) (node (lf 10920940888539839889416) (lf 108203214782563847118798886) (lf 100066027552796) (lf 10920940888539839889416)) (node (lf 101716973658265) (lf 7986798647) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 3422740499) (lf 7449731143) (lf 3522863) (lf 3422740499)) (node (lf 34636696870935) (lf 51133398294557) (lf 3211631) (lf 34636696870935)) (node (lf 7449485359) (lf 15638257833) (lf 1736788) (lf 7449485359)) (node (lf 33539064504349) (lf 8389369917) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 30238247673875) (lf 14430150867) (lf 3547567) (lf 30238247673875)) (node (lf 6509830169) (lf 8265136760400524181660) (lf 3187075) (lf 6509830169)) (node (lf 3959873587) (lf 1957999) (lf 126455917625396) (lf 3959873587)) (node (lf 34638576148511) (lf 3162371) (lf 34638576148511) (lf 34638576148511)))) (node (node (node (lf 2617319431) (lf 1630279) (lf 3211543) (lf 2617319431)) (node (lf 10330573011789929414664) (lf 66526426882133) (lf 3539285) (lf 10330573011789929414664)) (node (lf 56628003282983) (lf 107598678076773038304280644) (lf 1245208) (lf 56628003282983)) (node (lf 11437512780695877238806) (lf 8389599349) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 24740957921293) (lf 1695949) (lf 3211559) (lf 24740957921293)) (node (lf 1286173) (lf 15101272217) (lf 3309923) (lf 1286173)) (node (lf 385069) (lf 15973810407) (lf 138548935098396) (lf 385069)) (node (lf 833265998702641304) (lf 16712007896) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 46731190509587) (lf 16040714439) (lf 3473717) (lf 46731190509587)) (node (lf 86441664369572614550798350) (lf 51132995575837) (lf 3482023) (lf 86441664369572614550798350)) (node (lf 91277957943850287122137102) (lf 15638241449) (lf 1884262) (lf 91277957943850287122137102)) (node (lf 8389107765) (lf 139105000063196) (lf 8389107765) (lf 8389107765))) (node (node (lf 30238247673863) (lf 51132995510293) (lf 3293509) (lf 30238247673863)) (node (lf 123705863954585) (lf 52232909938719) (lf 3391869) (lf 123705863954585)) (node (lf 1482805) (lf 16040960209) (lf 126456051843126) (lf 1482805)) (node (lf 12819284126) (lf 3252619) (lf 12819284126) (lf 12819284126)))) (node (node (node (lf 4765048839) (lf 14430101703) (lf 3375385) (lf 4765048839)) (node (lf 119307280507029) (lf 66526963769369) (lf 3391835) (lf 119307280507029)) (node (lf 56628540203047) (lf 15839592677) (lf 125354526933016) (lf 56628540203047)) (node (lf 12349530262) (lf 8389566517) (lf 12349530262) (lf 12349530262))) (node (node (lf 25840603750407) (lf 7315497029) (lf 3408169) (lf 25840603750407)) (node (lf 33537319477269) (lf 8255152219) (lf 3457381) (lf 33537319477269)) (node (lf 3288703013) (lf 66527500755045) (lf 100066161770526) (lf 3288703013)) (node (lf 8254890043) (lf 8389615707) (lf 8254890043) (lf 8254890043))) (node (node (lf 46732801155093) (lf 15101206673) (lf 3408183) (lf 46732801155093)) (node (lf 2214846493) (lf 139103322218715) (lf 3252619) (lf 2214846493)) (node (lf 3288703017) (lf 16712016041) (lf 100066832859176) (lf 3288703017)) (node (lf 95509714816837451367415836) (lf 2048238) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 47832446984211) (lf 102762974708232082422267924) (lf 3227975) (lf 47832446984211)) (node (lf 123705863905425) (lf 6510338141) (lf 83572547584016) (lf 123705863905425)) (node (lf 11363716799950764785684) (lf 958563) (lf 126458870415456) (lf 11363716799950764785684)) (node (lf 4094042145) (lf 3350935) (lf 4094042145) (lf 4094042145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f22c5c2670511 0x17c0bf44bd89f2 0x163e0b483a50b1b 0x117224cc4fd0931) (w 0x65420f859189fa 0x164e02f8169012a 0x25227bc4f909ed 0xf7a2cac07b0532)) (q (w 0x126420f43938726 0xe141c782888b2f 0x20c0b481948b33 0x16761e383d68b37) (w 0x10e2148c21f0521 0xdac2b6443989a6 0x3dc054459f8ae2 0x1686186832c8153))) (q (q (w 0x160615c82b70b01 0x160429182b50a39 0x16061b5859c8a47 0xf6a2d1c25d0605) (w 0x13641c845a5878e 0x139422a44d98806 0x6760fa819c88ab 0x1242247c4f9091d)) (q (w 0xf1c1ec449189ca 0x974173830289cb 0x105e20b808685cf 0x64a1dec35d0779) (w 0xadc298445d88ba 0x16a60b481808b4f 0x5ee0c1838302f5 0x10720c1c36b07b9)))) (q (q (q (w 0x12c4245438387f6 0xfee09e82350896 0x9ee13d83810501 0xa0609e83ff0899) (w 0xf6a1c0c38d0635 0x137c20c441d83c2 0x14ac0d4852e8833 0x113627c84528353)) (q (w 0x116624a84b508b1 0xee224ac3c70839 0x3c42a045ab8362 0xd941ee40f181f6) (w 0x130e27e84c287bb 0x9fa2d6c2e90605 0x112c09e45af871e 0x16c607b83088897))) (q (q (w 0x15322d9c2ed0839 0x115427d45b5833e 0xbe01780a488ab 0xfd22dbc3c707bd) (w 0x1c22485b989be 0x1c2dc84868b77 0x5a40be45b9846a 0x16fe26f84868b7b)) (q (w 0xff22e0c1690325 0xf241ca43fd87fe 0xa8e15183b68793 0x10921ffc3b10b35) (w 0x16c29644258802 0x124624884fa8b37 0xfd61fb83f5000d 0x9f21fbc40308b9))))) (q (q (q (q (w 0x110a201c181071e 0x100423144438802 0x1006200845a88bb 0x61222dc5bb0279) (w 0x112409e4463834e 0x121e24382348893 0x108227dc1e1030d 0x166a229c45309f2)) (q (w 0x123c210459b80be 0xfc41f780068b77 0xfc626b844087df 0x78c1f244238846) (w 0x16542cb828a8883 0x170e13383b100f6 0x171613e85bb0129 0x66203bc0770131))) (q (q (w 0xf822e3c3b103d6 0xe140c843e1878e 0x6660f181918332 0x2aa1c2c2b9076d) (w 0x1ac14540ab8066 0x172e15a83b68b93 0x4b22e6c2a7076d 0xe3418c45cf8886)) (q (w 0xa642e145d18302 0x174e16c827c8b87 0x2c605780b107f5 0x96e174825b0615) (w 0x1312248c49107a5 0x135c25f44c589ae 0x135e24c84e0897f 0x1a2eac36b07b1)))) (q (q (q (w 0xc3419743fd87fa 0x11b6237846c8baf 0x174a2ecc30d0661 0xe5e1cb829704ce) (w 0x174e1d280630ba5 0xef2216c46f0859 0xfa42a343bd856a 0x8d42df84728bb7)) (q (w 0x2240ce45bf8422 0x151c04185788113 0x177e15282908bbb 0x16a2044c1a50111) (w 0x20c2e345a9873a 0xfe61fc80068b8f 0x142003c3f3000d 0x111409e40518826))) (q (q (w 0x4f6223813c87e7 0x5d20abc44f02ad 0x120c11a417588a2 0x111624282348827) (w 0x8d2223c4890469 0x123411a444f8916 0x114624e82c4846b 0xc3a162c49f0589)) (q (w 0x12dc18744838972 0x121626d8390861f 0xf121c8c4dd0721 0x13cc1e2448989ea) (w 0xf1627683c48917 0xb12228c4fd08a1 0x13e424242c589f2 0x14625a8050890b)))))) (q (q (q (q (q (w 0x1042215c46f0855 0x11bc0ab441188de 0x11a6277846882af 0x11ea21ac4ef0869) (w 0x13bc256446f89de 0xfce27783f288f7 0xf12209c4ef0825 0x13c425143c589de)) (q (w 0x1e2788006891b 0x111209ec4f10279 0x137c204444589e2 0x11ce26f84728813) (w 0x11d223fc4df08fd 0x134c223447589a6 0x11de2588476888f 0xfe224ec4b10951))) (q (q (w 0x12c422743f98962 0x103e235840e889f 0x10a2219c46b0865 0x11ac205442988d6) (w 0x11ae08485d08817 0x5f224fc1090639 0x14da1c0c1090702 0x116a251c1d503ae)) (q (w 0xe02254c16d02d6 0xe061d1844d097a 0x12b60f580830329 0x8aa258c45d0329) (w 0xfea25ac25d06c2 0xc6418d8143047e 0xf1c0fb83e2896f 0xea414b858a8973)))) (q (q (q (w 0x136e1b9833689a7 0x16e226ec471041d 0x9ea26fc26b04d2 0x16bc0bf44ed8b76) (w 0x116a277c44d091e 0xf8a278c117023a 0x46c2eb44f3878e 0x13e60b7845a89eb)) (q (w 0x1bc27ec1710329 0x16be092812c80df 0x2521eec2c907b9 0xa32036c05500da) (w 0x13241b445bb843e 0x17860a185d18826 0x16da2f1c14306d1 0x179e2bb85e586e6))) (q (q (w 0xcc22f4c1f509e5 0x52c2eb45eb803a 0x17404d414f829e 0x12fc27345ed804a) (w 0xe9c18683b50632 0x82c26f44e78732 0xcb22f7c27d04f6 0x6c2f545f184a6)) (q (w 0x17ce21284ea8bd7 0xc722fac1e30325 0xc5a2fbc23d0486 0x88419a42438486) (w 0x31a18bc373069a 0xe9c2ec45f9839a 0x1de01180768bb3 0x4ca2fdc00f025d))))) (q (q (q (q (w 0xcea211c09b0846 0xe4064433b86e6 0x17fe1ba85b68bfb 0x18060ac815f0895) (w 0x9e2110c2210675 0xfb42ac433b84d2 0x18161d784f48c07 0xd0427a824f0661)) (q (w 0x13d608d83af061a 0x10f21a5c34b09b5 0xfac2ad43f787ee 0x18261ae83b68c0f) (w 0x154430182ab8556 0x7a408f81928c17 0xd3419a460d875e 0xfa42b3433586e6))) (q (q (w 0x18461b583d68c1f 0x842309c08309a5 0x162a30ac3ef08e2 0x47c27c4617875a) (w 0x13e60c8819500de 0xa9430cc25d0611 0xaf4160827c8c37 0x187603d828a8583)) (q (w 0x25230fc359076d 0x3bc04a44ed89da 0x188e07b83048c43 0xf7a312c263060d) (w 0xadc18243df86e6 0x18a6031817e8c4f 0x16ca1a4c3490671 0x12c424d462b878e)))) (q (q (q (w 0x18b61b683d68963 0x3d4017462f8592 0x3d61ae85ca805f 0x187a1acc3590b95) (w 0x3e4184461f854e 0x18ce1b5831e8c63 0x18d60d8835f0771 0x18de0b4839f02fd)) (q (w 0xed231cc2b10605 0xeac1da463b868a 0xeae1d5863a8c7b 0x18ee1cd82970769) (w 0x18fe1af81b50771 0x17561e381e10ba9 0x8b2147c271051d 0x594103464184ba))) (q (q (w 0x19160fa81a08c87 0x15ee2bd83ad0b09 0x116a2ccc599032d 0x18340cb81e5009a) (w 0x95c11141938326 0x1941fe4257844a 0xe741da460d80b2 0x12a6254817e873b)) (q (w 0x12640cb801f0515 0x21427584e108ba 0x1926125821c8c8f 0xed2325c44f0915) (w 0x37c2f9c0950be6 0x986130822c8c9b 0xb9a1b6c36d09c9 0xdcc1f042e78562))))))) (q (q (q (q (q (q (w 0xa9e153860887c3 0x16c2159c2b30c11 0xee22d8c2b704ba 0x189a327c35f0356) (w 0x2aa328c0fb05da 0xcc05140ab856e 0x194e07d86268147 0x292263c401098d)) (q (w 0xabc30440a58066 0xf760e483dc855f 0x18ea2ecc33f0bb1 0xe641d5463b8752) (w 0xeae1d884ac8733 0x139a24fc3a3093d 0xec430e44ad867e 0x13be1d284ee89cf))) (q (q (w 0x11aa30ec3b10c8d 0xec42cc446b8746 0x18161a086048b33 0x1612323c3530c65) (w 0x8d21a1c343068a 0xc6a165c2cb05a2 0x161618681090746 0x13be1ce84ef09c5)) (q (w 0x6ec02685eb08b5 0x4b40c0817d029a 0x110c20085c1032e 0x46c1d7816908ba) (w 0x4b40a0817c8377 0x5a422184010376 0xfdc09641418236 0xebc1a0814f02aa)))) (q (q (q (w 0xfe20aac6050236 0x65c00885eb009a 0x12f42c881810636 0xe8c21f843d089a) (w 0x4241d7830d02d2 0x6020ddc11b0682 0x5a420081410012 0xefc13583908283)) (q (w 0x8fc2f183f9041e 0xc6c18c84b70016 0x4b400c81410982 0x11dc26481bb025e) (w 0x13d41d1844b07e6 0xebc08d83410662 0x4240b48155061a 0xf0c136839082ab))) (q (q (w 0x83c26f83908377 0x121c2e884730782 0x9a426e420f847e 0xf0c0dd839107de) (w 0x8fc0a18155041e 0x504260831b0632 0x6409684f50746 0x46c1a08331025e)) (q (w 0xdc20a0c30d075e 0x43c0c0414389a2 0x9f422c817a821f 0xf5c1ec82c90392) (w 0x164424c85988377 0x9a612e8306841f 0x9ae04a85970b15 0x15cc2bf86050ac1))))) (q (q (q (q (w 0xe4603d809684db 0x151a1d7c25d0c71 0x15c429285790112 0xdfc1c68180877f) (w 0x1c410c85b886ff 0xbea1e1c617050e 0xfde22283d9895e 0x10f603f8171032d)) (q (w 0x19e1f7841500cd 0x44a051c1af0145 0x83c270413f827e 0x83e14d807b0732) (w 0x134c20ac4d70c75 0x100425e846a887f 0x17c1ce84eb09c6 0xbdc144445b853a))) (q (q (w 0x120410e428980ea 0x5ac2c6447387fa 0x1d4071809889a3 0xc6411f836889a7) (w 0x4241d1830d0b0a 0x10161f7840489af 0x137608883f90861 0x12142f782bf0c95)) (q (w 0x1ec13544df891e 0x4240c045858762 0x165e14c858a8b1b 0x9aa20bc007082d) (w 0x19a135c0e300ea 0xbc42434067809a 0x754314459985e6 0x123c20145eb874a)))) (q (q (q (w 0x100e27584e30802 0x8722f7c347066d 0x13aa30bc48708fe 0x17022e7c3990b9e) (w 0x46c10745c18236 0x18a608d8130841f 0x18e60cb838f09cd 0x642325c1c9030d)) (q (w 0x5ea32ac5d9050a 0x41c099465783ae 0x101620280288cb3 0x117408d8655041d) (w 0x83e27084c309d6 0x196e082815f0265 0x19760388055012d 0x42e085820d0635))) (q (q (w 0x47608e821b0bb1 0xff2277c05f09dd 0x18e232fc07100f2 0x5e03d8019002e) (w 0x2ca31cc01f07f9 0xe1c19740b38386 0x8c03c80968387 0xe1e00f8130865f)) (q (w 0x19a330c21d0032 0xea421f8287003a 0x138424c829704ce 0x1d42f946638c76) (w 0x9e2332c3a901c6 0x86c14546678c2a 0xcea334c65f07fa 0x11e411a8211057a)))))) (q (q (q (q (q (w 0x14d431585888677 0x90c13c466b8afe 0x19142a342438416 0x19be1f485790cdb) (w 0x19c629786450a4d 0x175c2ec824f06e1 0x13542f184ad0252 0x19a40a7c14f099a)) (q (w 0x19142a045d98752 0xdc406d826904da 0x7040de813b040e 0x8cc15f84d902ea) (w 0xfe425584d505b6 0x130c24c83a90cd2 0x178e18682c902ee 0xb6c17d847b0941))) (q (q (w 0x165c14582c1049a 0x11b41d485e300e2 0x1994270849909d6 0x9fc106827d047a) (w 0x18ec271848f04ce 0x130c08e839b052e 0x17c22f1c63b09c2 0x8d42f8c3c30432)) (q (w 0x3a416785f30cbe 0xc3408e83e90bc6 0x138426184990752 0x9fc106827d047a) (w 0x18ec271848f04ce 0x9a22f1c39b052e 0x19d6164867381e6 0x143c33bc0f90c49)))) (q (q (q (w 0x14d4074809b004e 0x178c2bf85450cea 0xb2433284eb084a 0x138c247826704fa) (w 0x178e1cd82970c76 0x14ea33ac0ed0055 0xe6c14b86650c8a 0x12b22f1c5e30abe)) (q (w 0x4ac160824d0bc2 0x1c432e85970516 0x13ac21283a90bb2 0x8f427084c30932) (w 0x99c13f820d04fa 0xa5c31d84e3091e 0x17c424345d98736 0x130c24c826707ea))) (q (q (w 0xf340b984d88bc3 0x4ac12684ad096e 0x1c432e85970516 0x4742ec82cd0bc2) (w 0x13ac21283a9061a 0x13842618499097a 0x9fc106827d047a 0x18ec271848f04ce)) (q (w 0x4ae0ac839b052e 0x5ce22384a705b5 0x143c2bf86770a89 0x19942f181650256) (w 0x123c133827d0592 0xe6c14b863b09c6 0xb0425582da8257 0x126414582870cbe))))) (q (q (q (q (w 0x9f413f823d09c2 0xf36271848f04ce 0x8a4113825d0575 0x12de2f285108453) (w 0x12dc07c85e50a8d 0x98428540f984d2 0x26c01380f90576 0x8a410b83cd01d2)) (q (w 0xea414182750766 0x19942758425011e 0x9fc104827d0592 0x18ec271848f04ce) (w 0x9861a6839b052e 0x198415dc23305b5 0x120425583cd096f 0x25c04d865f01d2))) (q (q (w 0x10941d482610042 0x9fc11e84eb0886 0x99c14b839b04fa 0xc9c31d84e3091e) (w 0x99c13f820d07d2 0xa5c31d84e3091e 0x12ac25b42618736 0x3e42a943278902)) (q (w 0x99c13e82c90cca 0xa5c31d84e3091e 0x9841f481650736 0x11ec17d40f98256) (w 0xfa416d412b849a 0x199409584a104c3 0x99c13f827d047a 0x138c24782c107da)))) (q (q (q (w 0x4ae1cd82970c76 0x165c14585f301d2 0xea41f680f900d6 0x18ec13384e10932) (w 0xaa07cc39b052e 0x152223dc2350816 0x13ec2ad40f981f2 0x17a429b44b787d2)) (q (w 0xfa425b852f0a17 0x149c27d8546896f 0xa2402983e9096e 0x47402a805b0bc2) (w 0x90c07c805d0986 0xc34271848f097a 0x138424c82970736 0x12de13383a90c76))) (q (q (w 0xff41458023070d 0x77c10343878cbe 0x4c4092813b02a2 0x24604880930cb6) (w 0x24e145824d0439 0x119421b80910b2e 0x120402d83f5000e 0x99c02e8055070e)) (q (w 0xa2c12686608123 0x2420a8c2670b2e 0x12040a8807907d2 0xa5c13383a9070e) (w 0x1264275844308da 0x15402e863b09c2 0x16220a8c1770123 0xf92232c53509f6)))))))) (q (q (q (q (q (q (q (w 0x15e42a3837303ea 0x149c0fa83e08a1f 0x119428784fb0a5e 0x14c21f846580ea) (w 0x14c232453580b6 0xff424085350126 0x126414b82670752 0x17402d863b09c2)) (q (w 0x81404c409380aa 0xa5c04980790046 0x54431d84eb084a 0x24e07c84b707d2) (w 0x5462b0862b0c1d 0x24c07c805b0a56 0x10f42dc409387da 0x5c30b80f98236))) (q (q (w 0xe44160823d041a 0x11741cd827d04fe 0x138c24784eb084a 0xa5c13384e7049a) (w 0x138424c807b0b2e 0x50a232c3a90c76 0x83c30283f503d2 0x50e27084c3023a)) (q (w 0x174107c24d08e5 0x7ec09844b780aa 0x1dc08c80230322 0x17402a8143096e) (w 0x110c212845d08ca 0x99c273824d09d6 0x126403d8597052e 0x1de1d4863b09c2)))) (q (q (q (w 0x834076801708f5 0x16541c882c1047a 0x9341cd827d04fe 0x165c14b826709ce) (w 0x5420a1c3a900f6 0x86c12183f50b32 0x139c25e839b061a 0x1ec2cb829704ce)) (q (w 0x14ac02a805d0752 0x138424c814300b6 0x117421284e3091e 0x24c03b863b09d6) (w 0x99c10784e682a3 0xea403d8597052e 0x12640a1805500ba 0x1094271848f09c2))) (q (q (w 0x1dc31d84eb08ba 0x6420a1c1510126 0x5c00f809903fa 0x24c03d84e70286) (w 0x138422e84250932 0x99c1d4863b09d6 0x7040ba4093852e 0x4cc0a581248287)) (q (w 0x9342094151825e 0xb0416d83cd0942 0x99c13e827f047a 0x25a0e0c4e3091e) (w 0x7ee32f83fd0046 0xa2c0fec01f025d 0x142107c0790046 0x5c407380e10166))))) (q (q (q (q (w 0x102c1fe802b00de 0x83400b82350852 0x16541c882c1047a 0x9341cd827d04fe) (w 0x165c14b826709ce 0x5d2037c3a900f6 0x1852073c1130272 0xe4603c817180e2)) (q (w 0x175429743cd847a 0x814099447b8aea 0x2c00985ed0a6b 0x9f413f83cd0bab) (w 0x13ac22184250736 0x99c14b84e3091e 0x4922ecc43f0c76 0x4fc0898131026e))) (q (q (w 0x7cc10345e182a2 0x44c09c8137028a 0xbb42a041f3827e 0x19c40f085a50c8a) (w 0x16c1f6866f08f6 0x1ec03580930bb2 0x14d22ecc43f00ea 0x17b400584430026)) (q (w 0x9fc197823d02e2 0x9f427584250126 0x123c13382970736 0x17b229ac63b09c6) (w 0x942df45e3840a 0x14d41458097049a 0x9f413f82c1047a 0xa5c13383a90736)))) (q (q (q (w 0x123c27584250126 0x18ec270849909c6 0x166413045358bb2 0xfbc25083f500b6) (w 0xaf403c805d00aa 0x8bc16882fa84c3 0x1d42ec82bd04c2 0x17402a8007095e)) (q (w 0xbea130c0790a6a 0x1e400384af00ea 0xe44117823107da 0x99c1cd826104f2) (w 0x138c2478093052e 0x15402e85d90c76 0x4fc10742618a6a 0x83e219838707fa))) (q (q (w 0x15410784b305f5 0x24c275844300ba 0x984145824d02ee 0x99c1d484e10932) (w 0x18ec29a85d9057a 0xb462ec82ff052e 0x14441c3c0fd04d1 0x15542c085370b06)) (q (w 0x8d416a84d3004e 0x154107805b084a 0x110c270849900ba 0xa5c0bb863b09d6) (w 0xbd416483a904ce 0xa2c12682bd05a2 0x126429a82610bb2 0xa5c049863b09c2)))))) (q (q (q (q (q (w 0xcea168c3a904ce 0xa2c12682fb0462 0x98410784b30bb2 0x126429a805d00aa) (w 0x24c275844309c2 0x138c24783a902ee 0xa5c1cd82670c76 0x18a409f812e841f)) (q (w 0xfe423984310236 0x83e1f6820e8723 0xecc2aa83550451 0x85c047828304ea) (w 0x123c13c80210412 0x138424c828b09c6 0x134c1cd82670752 0xa5c31d84eb084a))) (q (q (w 0x98404982d1041e 0x4bc09f81308127 0x24e0498548841f 0x16fa130c00b0c29) (w 0xa2c04b824d0016 0x8f42cb82c105a3 0x14d6133827d04fe 0x1766117823105f5)) (q (w 0xf66126800707b1 0x135a2f6c4950acd 0x17c6084817b03a6 0x15a4307c19d0a79) (w 0xb6c11984730be2 0x19161e8817a8be3 0x17c222dc45b0212 0x1ac25e840107d2)))) (q (q (q (w 0x8f403a807900f6 0x123c1cd827d04fe 0x7ec26684ab09c6 0x126413383a9050e) (w 0x109421f807109c2 0x2dc14b863b09d6 0x9fc1e6827c8cbb 0x10fc31d84e3091e)) (q (w 0x19741cd8267052e 0x14f42f48570879b 0x7540bd465d8ad2 0x17c432e81090cdf) (w 0x1ec03584bd0802 0x1e413e823d00ea 0xa1c0fd84cd0956 0x1c427084990752))) (q (q (w 0x9fc2758425087e 0x18ec271848f04ce 0x14b20fdc39b052e 0xea40fd839708b6) (w 0xe6c13e84eb0802 0x138c2478267052e 0x149a0fdc3cd0c76 0x18521e6c52f0a16)) (q (w 0x10fc03c807103f6 0xe6c13e827f047a 0x138c2478267052e 0xe6c13f85d50c76) (w 0x110c212829704ce 0x18ec271848f09d6 0x142e1f4865c83f7 0x1ec0dc81fb00be))))) (q (q (q (q (w 0x23c049843f00ea 0x119432e41fb8766 0x5ec0ea81c08bab 0x13ac20083a90212) (w 0x17c631d82970736 0xe6c2f886650ba9 0x5c416845d5852e 0x17540b8c32f0932)) (q (w 0x13ac21284e10752 0x9f413f823d0582 0x123c13382970736 0x183a168c63b09c6) (w 0x4ac145432f80d6 0x11942b48665065e 0x13ac20083a908b6 0xe6c13e84e10932))) (q (q (w 0xb441cb8267052e 0x138c24781fb0372 0xecc04780930c76 0x8f416081708257) (w 0x4ac133827d04fe 0x109414b83a90736 0x1384271848f09d6 0x1972095c1fb0c76)) (q (w 0x5c603b805f00ea 0x1972144c2890cb9 0x8d41fe802309a6 0x1892144c3a90512) (w 0x59404c850901b6 0xc3425b80910046 0xa2c12682890486 0xe6c2b882ed02e2)))) (q (q (q (w 0x109414b82670752 0x138c25e848f09d6 0x166c31d84e10932 0x1dc02f856b00aa) (w 0x167c1eb402387d2 0x166c2b882ed078e 0xfa402f80230ad6 0x8e095809303f6)) (q (w 0x4c09984250bc5 0x123c133805d04fe 0x110c1cd829709c6 0x8c012863b09d6) (w 0x4340bd402387da 0x6e40ce402583a6 0x14ec03d855f00d6 0x23c049843f00ea))) (q (q (w 0x8a203bc0230766 0x6433a4091869a 0x197c14580970be6 0x672086c3a90816) (w 0x8d4126828b00d6 0x834037855f021a 0x109422e84e90752 0x8f4270849909d6)) (q (w 0xb04133827d04fe 0x18ec271848f00ee 0xa5c332853b0372 0x157402f83b3011e) (w 0x1de011839b0126 0x1ac03d819d0abd 0x199429d80770a6a 0x13ac21283a90372))))))) (q (q (q (q (q (q (w 0x157402f84e10932 0x18ec271848f0046 0xa5c1d9808f0126 0x18ac29240778736) (w 0x24e28c851d0a26 0x6f410380db0c4d 0xff40a18175029e 0xc3426c804f07f2)) (q (w 0x12541e6410d8986 0x11cc335807d0a1e 0x7411e82c9021a 0x24c1d48499050e) (w 0x4ae24a8582821b 0xb2408681438a62 0x36c3138142821b 0x4b408281df040e))) (q (q (w 0x13640c5816f0c02 0x11cc233830d0236 0xb24086807f07f2 0xea424c8287003a) (w 0x194c296410d8126 0xb34049810d0ad6 0xe6c11982bf059e 0x10fc03b829704ce)) (q (w 0x13ac221846d09c2 0x43610682c90c76 0x50e28d85e90a29 0x81a0b8c0770a2d) (w 0x175c25680db0252 0x4a61b883690c4e 0x2262b980890a81 0x4ec0e681c50252)))) (q (q (q (w 0xc3426c84df0272 0x13c03e821d05b6 0x128426484cf00fe 0x104c22283fd08fe) (w 0x11b41d48235090e 0xb2427084c309d6 0x83400e827d047a 0x18ec271848f04fe)) (q (w 0x4a61cd829704ce 0x8920cec1a5033d 0xadc0dcc34d04ba 0x77e104819d0aee) (w 0xf1c2d9819d0a5d 0x1ac0ef41fb80d6 0x138424c8287042e 0x99c1d482970c76))) (q (q (w 0xd342a241df887e 0x189c12e80f7044a 0xa261048229856e 0xa22168c2b70c45) (w 0x85c16481df0c26 0x4340b881290432 0x138c247827d04fe 0x1264143843f0736)) (q (w 0xea414b863b09c2 0x15ba094c55304ce 0x6e610b82190372 0xff403f807d0cb9) (w 0x15ac15b81b9046a 0x7411e82090252 0xea42708499050e 0x9fc086820d087e))))) (q (q (q (q (w 0x18ec271848f04fa 0x5c413382970736 0x1604292410d87d2 0x9f41f4851f0592) (w 0xe6c31d84e3091e 0x2a2094c267052e 0x842978527034a 0xcac2d2820f03c2)) (q (w 0x16fc15f82cf09b2 0x10cc16482670432 0xadc11e821108f2 0x7cc09d85ae8153) (w 0x7ec0b280eb078a 0xc3c119802909b2 0x99c054821d0bc2 0x197423b804f00d6))) (q (q (w 0x185403f807d077e 0x11bc21a8469003a 0x11e4205843308e2 0x1974044823d0422) (w 0x8f430a807f00fa 0x11ec2bc4089803a 0x16042b640a9833a 0xb3c054413b8ae2)) (q (w 0x2c40f380d68153 0xb6c043804101be 0xfec2508419081e 0x1062098487046a) (w 0x37c0f380af01ad 0x4f41c182db010e 0x54421b843b091a 0x2a402082510432)))) (q (q (q (w 0x4bc0a5801d00d6 0x106099815f02ca 0x8a42be83490afd 0x4ec02086130236) (w 0xc0058013025e 0x11b421f839b0112 0xb24275842d0886 0xa1c10b823d0412)) (q (w 0xa5c31d84e10932 0xba020c2670752 0xfa4020402f856e 0x138c247827d04fe) (w 0x99c14b863b0736 0x10603b810d0252 0xf1c2c0841d0a65 0x1061f680408113))) (q (q (w 0x18416782d70b71 0x43600485fa8153 0x4a6004800f0265 0x4f629281a50af1) (w 0xf1c2b985b30a5d 0xf2c049819d0297 0x144c1c384fe8373 0x6742bc41df8a3a)) (q (w 0x5940dc81df07d2 0x1ac16486630252 0x18ec2758443087e 0x4c402380288373) (w 0x7b40f381250c02 0x92c128821901ae 0xfe420384370152 0x30c05d8417000e)))))) (q (q (q (q (q (w 0x1340dc80610182 0x13ac208842d0886 0x138424c8287003a 0x99c1d482970c76) (w 0x3dc3124029887e 0x14c429385010187 0x194c19a857e8373 0x59408d81df0372)) (q (w 0x240078129025e 0x13ac22182c90cc6 0xea414b8287042e 0x1264014861304ce) (w 0x140a004c63b09c2 0x189a0dcc0f701fe 0x5940dc81e18592 0x41410c848283e7))) (q (q (w 0x4b426c80a90892 0x7a40c5818f0916 0x304133820703ca 0xff416c82cf018a) (w 0x13403083f907ea 0x7cc2a940c1803a 0xa1c06086130a2e 0x110c13382970932)) (q (w 0x18ec27084eb08da 0x241cd83a9087e 0xa602080770052 0x5ea062c15b0891) (w 0x8920adc10303a6 0x7ce15b825d06aa 0x5ec0a4c14906d1 0xe020fdc10908d6)))) (q (q (q (w 0x89613c849f07ba 0x8a611e81090c29 0x5ec1e781fb0c29 0x10041fe84cd0452) (w 0x9fc11e84bd09d6 0xe6c271848f04fa 0x138424c8287003a 0x99c1d482970c76)) (q (w 0x17a42a141fb887e 0x60c144c5750453 0x96413180428307 0x7d407b830701b2) (w 0x160c2bc85250a8e 0x4240e483cf0306 0x5b403e818102fe 0x4ca021c2c900d6))) (q (q (w 0x41c005817b0402 0x9f413f804303f6 0x99c14b84e3091e 0x18ec27584430802) (w 0x842021c39b087e 0x8f416d84a708ea 0x1dc021804081b3 0x15f4313851e8087)) (q (w 0x15f428f853301f6 0x194c29b41838b02 0x4240c185830a4a 0x7ee1f482c900c6) (w 0x78c0c181a10af1 0x4cc20280e5040e 0x11b40b581790c02 0x6861f483f90886))))) (q (q (q (q (w 0x13c4239822f064d 0x8040e981cb025a 0x18c1cd81a102fa 0x1004221805900ca) (w 0xb24306863b09d6 0x5241c041a187d2 0x7ec0d085f7063a 0x138c25e806b0736)) (q (w 0x16403284170c76 0x9dc00e860d099a 0xb34243414987d2 0x58406241a185aa) (w 0x15f41768532818b 0xdac1aa832482c3 0x5860c1816103f7 0x160c29281f30b0d))) (q (q (w 0x85c031816103e7 0x123c0a482790412 0xe6c133863b09c6 0xb120b0c3e9052e) (w 0x8641038235019e 0x4dc202812501ca 0x18041b48133025a 0xe340b581790632)) (q (w 0x13ac221846d0716 0x10dc26683f9082e 0x12f4084801d000e 0x54c02340e589c6) (w 0xec22484050c92 0x72c099812d09ae 0x5f4100820303a6 0x584084820b01ca)))) (q (q (q (w 0x1004221806307d2 0x120425e84eb0822 0xfd4206860d099a 0x9e40328059003a) (w 0x138424c82870292 0x138c247843f0752 0xa5c1cd82670c76 0x39620281508077)) (q (w 0xee02180770075 0x49616480290275 0x33e10380cf0191 0x44c09f81d9028e) (w 0x734278413b81be 0x11c068820703b2 0x37c099812d080a 0x180405780c8808f))) (q (q (w 0x90423980470402 0x4ec30a822f0476 0x105c1fc80df0862 0x49413c801100ce) (w 0xfa401d80770736 0x110c2368043009a 0x123c27584110856 0x1264143801d09c6)) (q (w 0xea414b863b09c2 0xf82023c43f04ce 0x86406b856f03c6 0x2ec054857104a2) (w 0x13ac216804d0052 0x138424c8287003a 0x99c1d482970c76 0x7b422440bb887e))))))))) (q (q (q (q (q (q (q (q (w 0x101409840d183ce 0x112406b803d02a6 0x37c10381cd0172 0x17f201ec3f501a2) (w 0x8043008165015e 0x2ec13c820b007a 0xfd41fc80df081a 0x3c0828067082e)) (q (w 0xfa401d80770736 0x110c2368043009a 0x123c275842b085a 0x1264143801d09c6) (w 0xea414b863b09c2 0x3e023843f04ce 0xc6c18683350add 0x10c1cd802904ee))) (q (q (w 0x85c27184bd0076 0x18ec2708499050e 0x11c13383a9052e 0xdc0674029801e) (w 0x4cc01e840503b2 0x39201bc0df009a 0x10dc01b8165029e 0x19c20b83fd000e)) (q (w 0xa413c80110416 0xa1c00e8047001e 0x10ac24784990986 0x1342368443085a) (w 0x10fc27584e309c2 0xea41cd83e90c76 0x10c03b829704ce 0x7441e9400f8076)))) (q (q (q (w 0x8bc15d40298782 0x4b408a8448806f 0x8040e981cb0077 0x185201ec16902fa) (w 0x10e13e827f047a 0x199a023c11b0325 0x11cc026c22f006e 0x4240818043008e)) (q (w 0xa5c1f485eb007a 0x13ac200844308ba 0x18ec0b484e3091e 0xfd41cd83a904ce) (w 0x122201ec3fd0956 0xf2033c2bf037e 0x16a201ec08500fe 0xea057c065020e))) (q (q (w 0x5f40e981cb0c02 0x12ac026403b82d2 0x2bc01e404d87fa 0xf631d84eb0802) (w 0x8bc30a80c104f1 0x44c096811b08e6 0x1fc1fc843104ce 0x3ac06440bb810a)) (q (w 0x8c41c880b5080a 0x30413c8615045e 0xa5c13383a90736 0x110c236808309c2) (w 0x138c24784eb0856 0x1fc1fa84270c76 0x4e40a28147010a 0x126414386630176))))) (q (q (q (q (w 0x110c271848f04ce 0x18ec27084eb08da 0xe6c1d48297087e 0x8cc24484d88193) (w 0x46c0c68473061e 0x2ec09c80c9025a 0x13ac221846d0736 0x126414384e3091e)) (q (w 0xea414b863b09c2 0xfe41fe866304ce 0x2ee21f808500fe 0x1264143803d0249) (w 0xea414b863b09c2 0x9e4007843f04ce 0x10141c8822f0c2a 0x110c1cd80bb02ca))) (q (q (w 0x104271848f09d6 0x138424c8287007a 0x99c1d482970c76 0x10fc042807700fe) (w 0xdc40e140bb801e 0x44c0a2813707a6 0x46c20280c5025a 0x8fc23983910052)) (q (w 0xb6413c8615045e 0x13ac221839b0176 0x130c27184f7091e 0xa1c01e80410cc6) (w 0xa5c31d84e10932 0x13541fa82670752 0x1fc1fc843107fa 0x3c21f808500ee)))) (q (q (q (w 0x114405c82068053 0x11c075838b0316 0x101408280a9046a 0xc3431485cf0486) (w 0xff41cd84730236 0x6340ab84488177 0x145a062c16f0316 0xba411c40c98c4e)) (q (w 0xbc28840cf85be 0xbe03585dd0a4a 0xbc12480cf0191 0x35e19a826c81a3) (w 0x81c06d80eb01a2 0x62424481c5037e 0x1fc04283fd042e 0xa5c143824f0466))) (q (q (w 0x81a068c2670752 0x63c0758449039a 0x4cc0968405022a 0x31406884d90626) (w 0x93c1fa80530986 0x12f401480bb04a2 0x9e403f808508ba 0x13ac23684430182)) (q (w 0xa1c01e80410cc6 0x1dc21f84e10932 0x18ec271848f0752 0xa5c1cd8267001e) (w 0x63c07582068177 0x76432d812d080a 0x21403f80bb020a 0x198c275844308da)))))) (q (q (q (q (q (w 0xa1c01e804100ee 0xa5c31d84e10932 0x3c21f82670752 0xdc430240bb8052) (w 0x3061fe84d508e6 0x33c06481b90a2d 0x93c06b8249005e 0x20c0c481590182)) (q (w 0x10402982170986 0x138424c8287007a 0x99c1d482970c76 0x21405d81650052) (w 0x3c21f807f00ee 0x30c29e402987d2 0x59400485090ad6 0xb240b281df0592))) (q (q (w 0x44094806104f2 0xa1c01e80410052 0x20c221848f0932 0x10fc27584e309c2) (w 0xea41cd800f0c76 0x2603b829704ce 0x3e30a82610cb1 0xb6a004c3ed0011)) (q (w 0xff425381070cde 0x1f40408235088e 0xb242c0828905f2 0x144406986428053) (w 0x3fc07b85db0946 0x149431380db01f6 0xa616480290b06 0x81c017c16b0c01)))) (q (q (q (w 0x78c0ea85eb01be 0x111c25384f305b6 0xb242c08289089e 0xa2c10b824d03e6) (w 0x100423683a90052 0xb04270849909d6 0x9fc104827d047a 0x18ec271848f04ce)) (q (w 0xa22014c39b052e 0xbc0c0403d8b02 0xc0008107001e 0xa4179844f0b7e) (w 0xb0427584010886 0x99c13f827d047a 0xa5c31d84e3091e 0xbd40c1400f8736))) (q (q (w 0xa603182c9007a 0x9e42aa820903f5 0x1862014c2670052 0x14dc07d802f856e) (w 0xfb42c1404180c6 0xe6c01485250082 0x18ec271848f052e 0x3e03b8009001e)) (q (w 0x132c179849d006d 0x17dc1b485d103aa 0x11ac160815b02f6 0xa6084826704fa) (w 0x2162b985e90a81 0x194405dc0f70a4d 0x7f2042c085005e 0x20414580c18032))))) (q (q (q (q (w 0xbe417b82350c1a 0x2140a140c384ce 0x18c084820b0186 0x12f42478224810b) (w 0x21613380850187 0x179a062c5e50a89 0xfd408e80c50bd2 0x99c061820b0b32)) (q (w 0x138c27084c3052e 0x21417a839b0c76 0x138c14b83a90736 0x138424c84eb0886) (w 0x21602c80650c76 0xcda061c015025d 0x1624064c373069a 0x82c2cc83f5023a))) (q (q (w 0x160c31d84e10986 0x17dc0e985d0819f 0x33c13c849f0702 0x1042c182f305e2) (w 0x42413380850a4a 0x12f4014805900ca 0x13ac20084e3091e 0xa5c03b80090c76)) (q (w 0x6c06140298736 0x3a020c0c10516 0x1fc028400f8052 0x13a405e80430053) (w 0x5a40bf861d015e 0x99c14b839b04fa 0x13ac20084e3091e 0xbcc2df40858c76)))) (q (q (q (w 0xb0411e808501b2 0x138c247827d04fe 0xe6c2758401015e 0x21613382970c76) (w 0xb0c259804d05f5 0x40c023848309b2 0x110c22e83ab0076 0xea427084e3091e)) (q (w 0xfe430680630736 0x1874042805907ea 0x2bc133829702d2 0x2431d84eb0802) (w 0xea023c3ed001e 0x16a402c83f907ea 0x2bc30e80470212 0x99c1cd800f02d2))) (q (q (w 0x13ac2008443052e 0xdcc2f7400f8c76 0x3e1f4800e8077 0x31a023c11b0665) (w 0x111c25382db040a 0x71c0de82ff0266 0x4c005800d02ea 0x104c23882110006)) (q (w 0x13ac2158443089e 0x9f413f823d0582 0xe6c31d84e3091e 0x542001c267052e) (w 0x106c009800b0872 0xcb40278087082e 0x93412982f90516 0x12641c683a90006))))))) (q (q (q (q (q (q (w 0x9fc27584430986 0x99c31d84e3091e 0x39a001c39b052e 0x11dc108404d8862) (w 0x140008041009a 0x9f413f823d0006 0x13ac2718443091e 0x99c1d4839b0c76)) (q (w 0x2403b8499052e 0x138431d4003801e 0x1f402840038006 0x2c42fc4005815a) (w 0x4cc08b815f0c02 0x2c0068151025e 0x37c00283fd0026 0x5cc21d84af05f6))) (q (q (w 0x8f42278445046a 0xbe401e83be800b 0x3c03b82c9000a 0x13ac215844309d2) (w 0x9fc00482c10006 0x18ec271848f04fa 0xe13382970736 0x83c10884770861)) (q (w 0x93414580150036 0xc00085bf0002 0x9f413f82c1047a 0x1384221848f0932) (w 0xe6c31d84eb09c6 0x2414b82670752 0xbfc13e4003801e 0xe6c31d84e3091e)))) (q (q (q (w 0x24001829704ce 0xa2c10d86608007 0x2a40208081027e 0x10c423e805700c2) (w 0x99c227844502e6 0xaf4164818305ae 0x138424c844305f2 0xea414b863b09d6)) (q (w 0x612002c2c9007a 0x1552006c571027a 0x824029800d03f6 0x14c006800504f2) (w 0x99c31d84e3091e 0x149a002c2970736 0x15c054400d8b62 0x2403b8004802b))) (q (q (w 0xe1f68003001e 0x171c145811b0c2d 0x464133808305f2 0x13ac22e83a90b8e) (w 0x8f416084e10932 0xa5c1cd827d04fe 0x18ec271848f04ce 0xf1c3088554800b)) (q (w 0xf603f84fc8037 0xff4009800b025d 0xb2400d4041887a 0xa5c1cd827d009b) (w 0x18ec271848f04ce 0x160c1688546809f 0x14027852500a3 0x99c1cd827d0592))))) (q (q (q (q (w 0x18ec271848f052e 0x15b401d856e800b 0x2160088472809f 0x9e416480150111) (w 0x46408d804f010a 0xe6c0f585c7007a 0x138c24784eb08ba 0x126414b80830516)) (q (w 0x99c1d4863b09c2 0x162200ac2f9000a 0x161c2e3811b0076 0x18ec275845d002a) (w 0x46400c820e802b 0x216007854a809f 0x104237811b0439 0x8442198471009e))) (q (q (w 0xf92020c2310676 0xcc41b7838d0bea 0x1552027c11b008e 0x6c0c383d50646) (w 0xc002820900a6 0x6e04280770012 0x138c247804d04f1 0x99c31d82970736)) (q (w 0xec2c3401b8036 0x10f402083d88077 0xec2c4811b0436 0x117414b83a90736) (w 0x138c24784eb0886 0xd1c190403b8c76 0x13c020c5870b12 0x13ac22e83a90076)))) (q (q (q (w 0x5431d84e10986 0x1400882090036 0x1dc004800f0006 0x94c0238040800b) (w 0xea41048005049a 0x6c31d84e10986 0x142002c0090006 0x149400282790592)) (q (w 0xa5c133839b0036 0x5431d84e3091e 0x1dc004800f0006 0x2e405f80d48007) (w 0xfa41f68002800b 0x5343304003824e 0x47404080050516 0xfec23f83f5007e))) (q (q (w 0x161d4848707ee 0x3e200ac02f0a35 0x13d408e82430216 0xea41cd8267061a) (w 0x12f424784eb08ba 0xe6427084c309c6 0x156a00dc003052e 0x6940c2403b87d2)) (q (w 0x1060a1854d007f 0x15c1fa811d0bcd 0xfb427084c30296 0xbe4243820d04fa) (w 0x138c24782790416 0xa5c1cd82670c76 0x49c00482f70006 0xe6c13e8053007e)))))) (q (q (q (q (q (w 0x138c2478267052e 0x8c02085170c76 0x138c247827d00a6 0xe6c13381270c76) (w 0x1201fc03b052e 0x15c10381d9039a 0x3ec284852d02ca 0x97418480db01fe)) (q (w 0xbdc15b84f303c6 0x15ac28c865d05f2 0x8c007803b007e 0x110c23683e90012) (w 0x130c24c84eb085a 0x83413e83ed09c2 0x138c24782790416 0xe6c13381270c76))) (q (q (w 0x52002c003052e 0x168a00ac53f01ee 0x32c25c403f856e 0x27c1824015802a) (w 0x6940c2819d013a 0xec2a980150083 0xfb400282c90a2e 0x15aa00ac1270046)) (q (w 0x3c28b8015007e 0x1416483ed0046 0x4642e34005824e 0x117400d83f70c2e) (w 0x82c00283ed09d6 0x18ec271848f04f2 0xc14b839b04ce 0x3e0938009049a)))) (q (q (q (w 0x5609380230a2d 0x195200dc3ed0aa5 0x181408d836f0882 0x11c2d880c4808f) (w 0x130c275845d0012 0xc01d800509c2 0x49c31d801b002a 0xbdc007828a8007)) (q (w 0xea413380030106 0x138424c8009052e 0xe00281270c76 0x3dc18383770b6d) (w 0x62425c83c707ae 0xb241f685530a2e 0x8c002803b0006 0x5a430e4003824e))) (q (q (w 0x1902004c60d000b 0x1722007c03306c2 0xcc25a80a7042e 0xc3418c4015856e) (w 0x15a402f851a8047 0x145402f853c808f 0xa5c1338008809b 0xff400c828a8013)) (q (w 0x6940d18170809f 0x1d402784d280a3 0xa5c1d4826700aa 0xf431c828a809f) (w 0x8d40f580830b8e 0x3dc055405787ee 0x159c17c854700ef 0xadc05240818006))))) (q (q (q (q (w 0x21e1958120810b 0xa140ca819703d2 0xfdc0278234813b 0x147402f856a809f) (w 0x2a60fa819a814b 0x2b624784e30c75 0x6641f140af84fa 0x1402058c473003e)) (q (w 0x84018809901da 0x16cc1b0825d044e 0x139c03d82170aa6 0x10940b883c70296) (w 0x16c270849909d6 0x123c13c820904fa 0xe6c133863b09c6 0xec28b83ed052e))) (q (q (w 0x2c633480b08063 0x9f405cc0530309 0x14431d84e3091e 0xa5c1cd82670062) (w 0xbe417b80568063 0x2fe001854880af 0x168c18083610459 0x154c15b80330156)) (q (w 0x149a060c1af0412 0x14c060407780ee 0xc601880bf07da 0x2ba007c2b7001d) (w 0xa5c1cd82670062 0xc405682788063 0xc614b839b04ce 0x166c28980630a31)))) (q (q (q (w 0x15b402f851e815b 0x1341058056815f 0x9a42c080f3015e 0xfb405280ad05da) (w 0x117401d83a9008e 0x44270849909d6 0x138c247827d04f2 0xa5c1cd80310c76)) (q (w 0x1944297404784ce 0x9f42b4857300c6 0xc431d84e3091e 0x11c13382970736) (w 0x15aa026c3ed0076 0x19442b040a58ca2 0x2142f2857e815b 0xa2c2d080bf80d6))) (q (q (w 0xa2a060c24d04a6 0x121404e830d017e 0xeac06083f70586 0xec00183a9015a) (w 0x14c27084c30932 0x10ec00484b30bb2 0x9e4008800507f2 0x138c247827d00b2)) (q (w 0x3c413382970736 0x117402681690756 0x11c1f6863b09d6 0x12cc1d585d90422) (w 0x294004816908f2 0x9e400884eb08ba 0x18ec271848f04fa 0x99c14b839b0062)))))))) (q (q (q (q (q (q (w 0x1341f6803b008e 0xeac00685308023 0x442a5816900c6 0x123c13e84eb08ba) (w 0xe6c018863b09c6 0xfb40238267052e 0x2ec298400d809a 0x17c28b401181e2)) (q (w 0x138c247827d008f 0xe6c133854b0c76 0x54295404d852e 0x99c2a980fb0352) (w 0x14c0c482970752 0xbc2a9401580c6 0x123c24c827d002a 0x152c31d84e309c2))) (q (q (w 0xc14b839b04ce 0xc400683ed009a 0x56056852a801b 0x139a017c2ff0019) (w 0xc614b8267082a 0x1742128499009d 0x18ec33284eb09c2 0x3415e82970736)) (q (w 0x5c1fe404d85f2 0x165404c806d00ba 0x13e04182970752 0xfd402e806f0a69) (w 0x33401e8191003e 0x10942478499009e 0x138c27084e908ba 0xe6c018863b09d6)))) (q (q (q (w 0x20c00182970752 0xb243398546809f 0x81a036c5370b06 0x11cc27c81630c96) (w 0x264288801703d6 0xa5c1d480db01fa 0x1174236807b0062 0x138424c84eb084a)) (q (w 0x15403682690c76 0x123c13f805300ba 0x18ec0b984e3047a 0x160c29b8031049a) (w 0x99c1f485790a4a 0xaf416482970736 0x3741fb4017801a 0xc403d85f3049a))) (q (q (w 0xb5c2bc852500b6 0xea41cd801705b2 0x5e00682bd052e 0x9fc02e80550161) (w 0x12cc22e848f0932 0x13ac27184e1047a 0x93431d817305f6 0x99c049803100f6)) (q (w 0xaf414b83a90736 0x1561e383cb001a 0xfdc12680310a2d 0xaf42a6805505ae) (w 0xc60178017001a 0x146c0a582d70099 0x222026c00d002e 0x12f41d5838d0486))))) (q (q (q (q (w 0x13ac271845d091e 0x99c0b980558c76 0xbc15e82970736 0xbe400682c90796) (w 0x1b6106827e80bb 0x15c2c080610a3e 0x138422e848f0932 0x13c31d84eb09c6)) (q (w 0x17416b8487046a 0x5c01882f9009a 0xa5c1d4839b04ce 0xbc00682bd0592) (w 0xc60d780aa802f 0x14c2026c5670b06 0x5424a81af00ee 0x123c13f8053009a))) (q (q (w 0xb5411e863b09c6 0xa5c1cd826707ee 0x3415e82c90006 0x5600b802f0022) (w 0x202026c0a30ac1 0x1342f681af092a 0xa2c035800300d2 0x99c1d4824d052e)) (q (w 0x14c42d38304809b 0x18ec2708499009a 0xb24008801507d2 0x5600b802f001a) (w 0x13607b84b90a8d 0xc600180310a91 0xc1405083790269 0x156c1e383d7060e)))) (q (q (q (w 0x1342a481af0062 0xc00a82d90aa6 0x5c017800d0592 0x14c41f4812a802b) (w 0xd6c09a40318592 0x9fc106857d0066 0x123c24c805700c2 0x13ac27184e108ba)) (q (w 0x6bc01882d70c76 0xe6c13385610ae6 0x3400182970752 0xc600a8017005e) (w 0x5406584b90af1 0x15429b404d87d2 0xa5c1cd826702e6 0x1604286404f8592))) (q (q (w 0x76410381630a22 0x83430b811f07f6 0x7c0b7806104fe 0x171c1d580570516) (w 0x11b422e848f0932 0x18ec27584e309c2 0x3fc02782d703d6 0xe6c13380db01f6)) (q (w 0xaf416482970752 0x189c04182f9001a 0x5401883e9009a 0xbc00682c9002e) (w 0x5e0178552802b 0x2a400fc08d033d 0x29a017c0510506 0xba018c033056e)))))) (q (q (q (w 0x3416480170082 0xaa00ac54b002a 0x25c070820d0032 0x1d404a85350516) (w 0xaf40d083f70812 0x99c13f82d505a6 0xf405980288033 0x60413f801307ea)) (q (w 0x99c00281690012 0x13a414b83a90736 0x123c275840108ba 0x137a015c42909c6) (w 0xfd40b6817f0396 0x123c13f820d061a 0x12cc306827e805f 0xaf41fb82fb047a))) (q (q (w 0x12ac01584a48067 0xaf41cd8033006e 0x123c1338297000a 0x50c292402b89c6) (w 0xfcc09181568067 0x7fc0fc81d3086a 0x94c250816b065a 0xdfc0bd824d04aa)) (q (w 0x5cc16d809b0302 0x8f400580130002 0x123c261827f0382 0x138c27084250802) (w 0xcc02f839d09d6 0xea41cd826707d2 0x3415e8003052e 0x600b82fd002a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3083225872680137549680771590242332),(1,544992735355641897),(2,113944505517494023846535175),(3,216055242866692),(4,1012748897858443669405427998741),(6,4464580492431935070293),(7,123708212846745),(8,725163659088871452),(10,4464580492431599509556),(11,8264686337757771653205),(12,2096708343687235132312481782789164597329328946265232449556),(13,1835129),(15,963871487609258136),(17,107598678076773038438522916),(18,1387164214124453908),(20,1062178850868946647605405974547),(21,4203859270083536030462882065874880416834633756),(23,20942845222653152213788522504981519594136242346048457770434566),(24,8301863588419735830676),(25,684615316705361944),(29,2064505),(31,15101296793),(33,56494542827987555553604353461124644868),(35,83568588398613),(40,55919571480725637013626965),(51,1837536825943236669),(54,841834289289466077568756252677),(66,8301796029477522948244),(67,88859700516782703827542022),(72,614088082847792696718301266056),(87,8412526029114077519893),(92,12349513749),(100,231),(122,2040033),(133,881448370657337264749968433157),(134,10920940888539839766533),(135,93091568209844249846513669),(160,59488956659663841706005026728650768388),(170,886396201694690895436865437737),(185,37480242601799905253621788),(189,1387141674136010772),(204,1396220891536605206),(212,6825997952930667626524),(221,42041906553441638036667007117381894164),(224,34438015136444261848777492277882973522422371876868),(240,123705796796509),(272,15571149015),(276,1139536062332043294),(299,72241878047170970334658756),(301,1139534415280054432),(308,15101296800),(309,292182262275129505533585989652),(317,12544200349672429617172),(320,224854020571180),(324,1139536056761630750),(327,120411020517526),(328,118761685901462),(337,136904768676053),(339,16711950551),(341,2040023),(343,16711868569),(345,2040021),(357,1837521980522930254),(371,16980386005),(395,1892567),(417,1035953266741813289),(421,2040039),(428,16711983329),(438,16980222140),(450,16712007833),(457,1949907),(462,13872496543862660726837),(471,15101296853),(478,16711950520),(481,31240913382126718609381001687943051324623807365124),(484,16980336850),(495,2048231),(503,213856219611140),(504,3481897),(506,218254266122244),(507,3542202753600092471326),(508,222652312633348),(510,224851335888900),(511,11437373172956055117855),(512,3547445),(513,933441851864542824582573490196),(520,3547409),(529,2109588490735310581555671108583432),(530,3547417),(533,3547421),(543,4464580491881843695638),(545,3547433),(549,222105241501740),(550,3416373),(553,2531609),(554,3121461),(556,2793781),(558,3547447),(561,136901480063124),(565,881506399244266231986032812052),(566,3547457),(579,217709342736460),(580,1837536825943212090),(583,3416405),(584,103065538357668497993728060),(588,3383639),(596,6247269378149671555080554283057156),(600,12654997893409333985302),(606,3416421),(607,3481957),(609,3383655),(610,3481959),(611,2941237),(616,93091568137790504703533081),(620,124826092412252981700476978),(621,1900775),(622,30224768984008543076139012),(626,16980476092),(630,227807566732794247322431307796),(631,2454463747326441790823180771172377),(633,2072766),(637,139100368904340),(645,810714457004474398),(657,119305065463832),(666,3813890259493122497550519969549656285102915604),(701,1035953272983052388),(704,16980418780),(706,232759326963799318555384815636),(709,103367511432038939215175702),(710,93091568209844249846685716),(711,11363577188362450542617),(712,3383607),(713,2393542236369772647757286555721750),(715,103367511432038389324652566),(718,16980476124),(720,108203214782563847118823494),(721,15101296856),(724,11363739315200122454036),(725,136904768397481),(726,1139534415280079053),(730,12349259830),(731,2072814),(733,118761685926095),(734,11363716799950899028004),(736,93696104915640006664953897),(737,26297272838392927807021076),(738,2352987321590326626475598363672596),(741,16712007905),(742,136904768757975),(745,102763306749625409194074141),(751,123709488226454),(754,2072807),(756,16980041887),(757,1387155418031472669),(767,2072783),(769,2031713),(771,2064481),(772,2040024),(773,794710),(781,15101255840),(783,136904567431383),(784,10330613578821393367060),(790,139104999932109),(791,139104999809117),(792,1013428677374107793),(793,16980443365),(794,16711590057),(795,11363757332347545362452),(797,1693419987324821589),(798,13872496542763149099063),(799,16711491737),(802,93091900287288364071419924),(803,16980582629),(806,20106967047813607907064896203457216532),(807,16711606441),(811,1387177408263913492),(822,1135007721478651934),(825,123709823377565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1882677,get4 s1882677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1882677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x14d400c806d0381 0x1384212848f0932 0xe7403a84eb09c6 0xea41cd826700be) (w 0x540068003052e 0x145c17c801705fa 0x17a42c440018002 0xf9408083730aee)) (q (w 0x11410381e304d2 0x51c254803902ba 0x103421380b5018e 0xe34009832d07ea) (w 0x17ac07484d102f6 0xa2c03c807103aa 0x9fc1fb824d04a6 0x10ac24784990986))) (q (q (w 0x138c270846d0802 0x99c019839d09d6 0xb2414b83a90736 0x2dc00b82fd057a) (w 0xb5c16c801500c6 0x1932005c00d0002 0x168200cc3a900ea 0x147c290802f0436)) (q (w 0x160420084c307be 0x18ec27584e309c2 0x121c1e385b706de 0x2c17c80190a4a) (w 0x403182d905ae 0xa5c1d4839b04ce 0x5400682bd0592 0x5c164803e8003)))) (q (q (q (w 0x14ea000c00d0002 0x2e2b3855f0bd2 0x122421b808709b1 0x19402c8009000e) (w 0x7c40f7823d04fe 0xffc0b981970516 0xfa401582f90106 0x3415e80030752)) (q (w 0x99c002801705fa 0x123c275845d02d2 0x18f4270849909c6 0x541cd82970002) (w 0x136418981108013 0xff41f78489085e 0x73c05e81db0052 0x16a40bf827f0026))) (q (q (w 0x123c004806305b2 0x138c27084e90802 0x18f4002816909d6 0xe6c13380150002) (w 0xaf400182970752 0x1ec21f4001801a 0xc4c03384d8800b 0x6040bf810f07fa)) (q (w 0x1ac2da400984fe 0x14fa006c001087e 0x146c29780750ce6 0x5e03a850a802b) (w 0x146200cc0510a99 0x3421f8019002e 0x1428b400d8002 0x36000800d000b))))) (q (q (q (q (w 0x3a00bc1af0061 0x14c007c27f0412 0x1ac2478549002e 0x154c31d843f09c6) (w 0xc14b839b04ce 0x152c00083ed001a 0x15da00bc047001b 0x4c01083c30122)) (q (w 0xb3c074817b0136 0xa0c13a801503aa 0x13ac20084250766 0x1264143801d042e) (w 0x8f416483a909c2 0x99c13f820904fa 0xa5c31d84e3091e 0x14e200ac43f0736))) (q (q (w 0xfa4035866d0bd2 0x145c00a843f00ea 0x4006801b002e 0xc2002c001000a) (w 0x152404280fb0352 0x18c029806b0006 0x440428548802b 0x14c03180150106)) (q (w 0x421f806b0006 0xfb4006801b000a 0x112c0ae80488023 0x94016824b04a2) (w 0xfd40218407090e 0x5ec009800707f2 0x17ac0ea82cf02d6 0x2c295850700fa)))) (q (q (q (w 0x9fc13e823d003a 0x1e1cd829704ce 0x138c2478267001d 0x1c1cd82970c76) (w 0xc06d80fb01fe 0x13ac2088401011e 0x18ec271848f07d2 0x99c0f0827c800f)) (q (w 0x138424c8287000e 0x14000843f0752 0x123c13380110036 0xa5c006863b09c6) (w 0x74c26e40058736 0x16a40bf80090026 0x9fc002816900fe 0x741f4801104fa))) (q (q (w 0x10042478499050e 0x10fc27584e309c2 0xe6c133800d0c76 0x400182970752) (w 0xb640ee84908003 0x118c2ac40038ba6 0xd5c18f40058a96 0x42ac400786d6)) (q (w 0xd7c2e540098c6a 0x26004854a8017 0x362e984590bd5 0x164a007c0e30129) (w 0x9aa008c0e303d6 0x12c42c5401385ea 0x126c200858e802b 0x16142cb801503f2)))))) (q (q (q (q (q (w 0x1ec0b483b100be 0xa040e9858e802b 0xb2c0f281e9089a 0xbcc2c985c50842) (w 0x3a00bc0ef0c42 0x193c2a6400f80ea 0xe9413380168033 0x1ec00a805f0762)) (q (w 0x110c2618140802b 0x42418c84c10976 0x155200bc169061a 0xcf42a483450c66) (w 0x131408581408037 0x117c23084bd07e2 0x5a4084830d0742 0xb8c1398394803b))) (q (q (w 0xe52010c3c707b6 0x841b682ef058e 0xa0c13a83c707b6 0xae40db402185fa) (w 0x15fa012c3b9076e 0x11ac1a08029856a 0x100425f800f0512 0x9f424b8493084a)) (q (w 0x13941ed83650592 0xedc291805f078e 0x941d282670312 0x152c2f2835d0042) (w 0x7600e85c0801f 0x99c1ea80470375 0x11c0bd4021874a 0xc3418c84c10802)))) (q (q (q (w 0x7241b285570682 0xf5a015c109074a 0x42401583c70042 0x2bc00982288043) (w 0x6b4010857b0a3e 0x4e1ae82830772 0x12fc010c3410045 0x5ec0dd845706ca)) (q (w 0xa42aa83a50212 0x182429183c700be 0x7242f282670026 0xd74012400f801e) (w 0x191c2ac854b001e 0x108a007c5490ab2 0x13ba009c02701da 0xe942014023853a))) (q (q (w 0xe1cf8002804b 0x5a008c0730021 0x7a00bc3a30682 0x62400285b5013e) (w 0x5dc1dd819b03ea 0x160078283034e 0x107c27985910331 0x154c00fc07b0c42)) (q (w 0x153407a85570236 0x179400285490a2e 0x9e15c83ba800b 0x3c00280298366) (w 0xce200cc019000b 0x154c07785c3042e 0x145c00283510032 0x22015c005036a))))) (q (q (q (q (w 0x542b7801f0652 0x145c2a980ef0b86 0x6400281b50056 0xd8c1dc80050016) (w 0x160028635000a 0x156400282930c11 0x16dc1ba8238800b 0x145c02d85288013)) (q (w 0x1402984fb002b 0x2e200cc295001e 0x3c00280190366 0x3d42a98559052a) (w 0x17c2a5400f8ab2 0x3c31f80050a2e 0x3c1af800f0b56 0xcfc2b240058ab2))) (q (q (w 0x42f283430ac6 0xcf418f400f800a 0x3c1b580050002 0x6619f8556801f) (w 0x17942aa80050002 0x1600780070003 0x1632007c0190aa9 0x1c00740198746)) (q (w 0x43400c40078036 0x8426084430802 0xe8c1a08109002e 0x155a00bc11b02d2) (w 0xacc30140198696 0x153c00dc2e70aa6 0x11541e9401f800a 0xe7c03182d902fe)))) (q (q (q (w 0xb7c2d1402183ba 0xb614e83b48057 0x8e2017c2210aa1 0x131c0aa403185c2) (w 0x7940eb83670b7a 0xc44000801d0ab6 0xd0408483ad0746 0x153a000c54b002e)) (q (w 0x15242a680010566 0x154401381b5035a 0x156400c8029055e 0x15541a983848003) (w 0x145c000c5590002 0x661378394802f 0xea00ec2eb0061 0x9e2a8801f803e))) (q (q (w 0x5a00cc3c70031 0x642ad401f803e 0xba4316401987d2 0x156c1e383ed0aa6) (w 0xa3c11c402987d2 0xab414880290063 0x156a014c5510116 0x96a019c3e909e6)) (q (w 0x156c2a982a901ee 0x15440fb83e907da 0x145c00b801f0052 0x22014c0170066) (w 0x156c2a982a90056 0x154401483e907da 0x2628b8017003e 0x17c00a84fb0a95))))))) (q (q (q (q (q (w 0x8e200bc08f00a6 0xa00fc2e505ba 0x82001c38b071e 0xa74001800d0712) (w 0x361c9828c8007 0xf22010c25f0c61 0x16ec00f402984e2 0x153c12e826f0606)) (q (w 0xa6c14e85530aa2 0x9a015c293053e 0x87c00640198032 0xa94181801d06ea) (w 0x18bc13e400d84ba 0xe5401482650472 0x138c24780050aa2 0x5c2ff8007005a))) (q (q (w 0xe6c1f4855b078e 0xe9c01580190a9e 0x1e00480c90aae 0x4a00bc39b0059) (w 0x1401d401382ca 0x16002855a8033 0x9200ec2b50041 0x114c31b402180be)) (q (w 0x6c42a54025812a 0x9bc15085ba804f 0xdea00fc3af003e 0x92014c3090096) (w 0x1914010402580f6 0x86275840100be 0xc2015c3d104f5 0xea016c2a50bbe)))) (q (q (q (w 0x85412e82a50b5a 0xaac2ac4031803e 0xb2427640318062 0xc0c06d801500d6) (w 0x82430d800d005a 0xa74047825d054a 0x84c30f85590012 0x2600f854f0062)) (q (w 0x182400ac0070ab1 0xd642ac401f8562 0x154400f854f0032 0x12c115402d8012) (w 0xdf4111830b02ce 0x8dc12282470016 0x85412e82b506ba 0x642ac834b005a))) (q (q (w 0x242a8801f0a9e 0x154c2ce86068013 0x85412382450012 0xcf4017800e8017) (w 0x7e1f58552801f 0xacc2ac40098012 0x2e005802d800e 0xd4c31980090ab5)) (q (w 0x52004c0150016 0x153c00285510556 0xa2002c55b0036 0xd7c2a4400b84c6) (w 0xa61ab85488037 0x1522017c34f0a91 0x9c2a440318356 0xce0938034804f))))) (q (q (q (q (w 0x201ac3eb0009 0x17342a94001800e 0x15641d38016806f 0x145c22684e30556) (w 0xd0408486570002 0x428b805f000a 0xee1a983208073 0x2401c8555002a)) (q (w 0xf618b85568073 0xa419040398072 0x3a014c0390012 0xbc26d400f8506) (w 0x145c00b83a70aae 0xe4014800f0002 0xbe1d3803c802f 0x8418a802b0045))) (q (q (w 0x138c247829d00be 0xf9c00685528043 0xbc01080030a52 0x145c002800f002e) (w 0xe01485550002 0xe400d8035006d 0x153a001c0030ab2 0x541ae80030546)) (q (w 0x3b400e85048007 0x17c00880250a72 0xd2c2ab83ad0532 0x154c0eb80030aa2) (w 0x145c016854f07d6 0xef2006c0050002 0x154c006854d0062 0x1542006c00507d6)))) (q (q (w 0xb42a780030032 0x8b412b800a801f 0x154c282825d056a 0xd041ae83eb0026) (w 0x155c01d85550212 0x3c2ac834b001a 0xb42a7805f0532 0x2400280030aa2)) (q (w 0xca001c0010a2e 0x9c11682570016 0xd741de825d056a 0xd2c00180010012) (w 0x1564002801f0506 0x182c15385528003 0x1c2ac80010aa2 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h32 h64 h81 h100 h111 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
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
  have good : Claims4 f s1882677 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 (R u32 Z1621 32) 64),Z3339,(R u1 Z3 1)⟩,⟨Z530,Z2143,Z3651,Z530⟩,⟨(R Z824 u96 96),Z2476,Z3896,(R Z824 u96 96)⟩,⟨(R Z1312 u28 28),(R u57 Z2917 57),Z4138,(R Z1312 u28 28)⟩⟩,⟨⟨Z141,(R u100 Z1799 100),Z3433,Z141⟩,⟨Z606,(R u100 Z2251 100),Z3742,Z606⟩,⟨(R Z959 u17 17),(R (R (R Z2591 u82 82) u113 113) u122 122),Z3933,(R Z959 u17 17)⟩,⟨(R (R (R Z1393 u83 83) u89 89) u123 123),(R u57 Z2954 57),(R (R (R Z1393 u83 83) u89 89) u123 123),(R (R (R Z1393 u83 83) u89 89) u123 123)⟩⟩,⟨⟨(R Z323 u5 5),(R u37 Z1912 37),Z3512,(R Z323 u5 5)⟩,⟨Z684,(R u37 Z2287 37),Z3783,Z684⟩,⟨(R u21 Z1078 21),Z2651,Z3972,(R u21 Z1078 21)⟩,⟨(R u21 Z1458 21),(R u57 Z3112 57),(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩,⟨⟨Z477,(R u120 (R u100 Z2056 100) 120),Z3577,Z477⟩,⟨Z782,Z2359,Z3858,Z782⟩,⟨Z1194,(R u120 (R u100 Z2692 100) 120),Z4025,Z1194⟩,⟨Z1545,(R (R u127 (R Z3259 u123 123) 127) u128 128),Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1712,Z3353,(R u1 Z37 1)⟩,⟨Z544,Z2193,Z3666,Z544⟩,⟨Z898,(R (R Z2486 u111 111) u128 128),Z3901,Z898⟩,⟨Z1341,(R u57 Z2924 57),Z4152,Z1341⟩⟩,⟨⟨(R Z163 u36 36),(R u100 Z1868 100),Z3449,(R Z163 u36 36)⟩,⟨Z616,Z2256,Z3747,Z616⟩,⟨Z990,Z2604,(R u81 Z3942 81),Z990⟩,⟨Z1428,(R u57 Z3002 57),Z1428,Z1428⟩⟩,⟨⟨Z378,Z1958,Z3521,Z378⟩,⟨Z695,Z2329,Z3810,Z695⟩,⟨(R u21 Z1085 21),(R u100 Z2676 100),(R u81 Z3982 81),(R u21 Z1085 21)⟩,⟨Z1500,(R u121 Z3137 121),Z1500,Z1500⟩⟩,⟨⟨Z497,(R u57 Z2070 57),Z3606,Z497⟩,⟨(R u32 Z789 32),Z2369,Z3863,(R u32 Z789 32)⟩,⟨(R u57 Z1239 57),(R (R Z2777 u53 53) u56 56),Z4034,(R u57 Z1239 57)⟩,⟨(R u32 Z1558 32),(R u64 (R u32 Z3277 32) 64),(R u32 Z1558 32),(R u32 Z1558 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1735 u33 33) u36 36),Z3399,(R u1 Z44 1)⟩,⟨Z566,(R (R Z2221 u111 111) u123 123),Z3710,Z566⟩,⟨(R Z906 u17 17),Z2541,Z3916,(R Z906 u17 17)⟩,⟨(R Z1362 u28 28),(R u57 Z2929 57),(R Z1362 u28 28),(R Z1362 u28 28)⟩⟩,⟨⟨(R u100 Z186 100),(R u37 Z1875 37),Z3495,(R u100 Z186 100)⟩,⟨Z622,(R u100 Z2260 100),Z3756,Z622⟩,⟨(R Z1014 u28 28),Z2618,Z3952,(R Z1014 u28 28)⟩,⟨Z1435,(R u57 Z3015 57),Z1435,Z1435⟩⟩,⟨⟨Z429,(R u37 Z1971 37),Z3560,Z429⟩,⟨Z741,Z2340,Z3821,Z741⟩,⟨(R u21 Z1140 21),Z2682,(R u81 Z3998 81),(R u21 Z1140 21)⟩,⟨Z1510,Z3178,Z1510,Z1510⟩⟩,⟨⟨Z516,(R u121 Z2102 121),Z3632,Z516⟩,⟨Z804,Z2383,Z3868,Z804⟩,⟨(R u57 Z1251 57),(R (R (R Z2830 u53 53) u56 56) u63 63),Z4048,(R u57 Z1251 57)⟩,⟨Z1570,Z3318,Z1570,Z1570⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1782,Z3425,(R u1 Z92 1)⟩,⟨(R Z590 u28 28),Z2227,Z3716,(R Z590 u28 28)⟩,⟨Z944,Z2563,Z3923,Z944⟩,⟨(R Z1366 u28 28),(R u57 Z2948 57),(R Z1366 u28 28),(R Z1366 u28 28)⟩⟩,⟨⟨(R Z270 u5 5),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3503,(R Z270 u5 5)⟩,⟨Z677,(R u100 Z2269 100),Z3774,Z677⟩,⟨(R u21 Z1046 21),(R (R (R Z2644 u83 83) u113 113) u123 123),(R u81 Z3962 81),(R u21 Z1046 21)⟩,⟨(R Z1446 u96 96),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨Z469,(R u120 Z2045 120),Z3569,Z469⟩,⟨(R Z775 u111 111),Z2348,Z3833,(R Z775 u111 111)⟩,⟨(R u32 Z1187 32),(R u100 Z2687 100),(R u81 Z4012 81),(R u32 Z1187 32)⟩,⟨(R u32 Z1514 32),(R (R Z3206 u122 122) u128 128),(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨Z521,Z2138,Z3641,Z521⟩,⟨Z812,Z2400,Z3875,Z812⟩,⟨Z1294,(R u120 Z2897 120),Z4063,Z1294⟩,⟨(R u32 Z1609 32),Z3325,(R u32 Z1609 32),(R u32 Z1609 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u32 Z1622 32) 64),Z3341,(R u1 Z5 1)⟩,⟨Z531,Z2170,Z3661,Z531⟩,⟨Z894,(R (R Z2482 u111 111) u128 128),Z3897,Z894⟩,⟨(R Z1314 u28 28),(R u57 Z2918 57),Z4139,(R Z1314 u28 28)⟩⟩,⟨⟨Z149,(R (R Z1817 u67 67) u97 97),Z3436,Z149⟩,⟨Z612,Z2252,Z3743,Z612⟩,⟨(R Z960 u17 17),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3937,(R Z960 u17 17)⟩,⟨Z1422,(R u57 Z2955 57),Z1422,Z1422⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),(R u37 Z1913 37),Z3515,(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨Z689,(R u37 Z2290 37),Z3784,Z689⟩,⟨(R u21 Z1080 21),Z2656,Z3973,(R u21 Z1080 21)⟩,⟨(R u21 Z1461 21),(R u57 Z3124 57),(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩,⟨⟨Z478,(R u120 Z2057 120),Z3579,Z478⟩,⟨(R u32 Z783 32),Z2365,Z3859,(R u32 Z783 32)⟩,⟨(R u32 Z1196 32),(R u100 Z2693 100),Z4026,(R u32 Z1196 32)⟩,⟨Z1553,(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1729,Z3359,(R u1 Z39 1)⟩,⟨Z548,Z2194,Z3668,Z548⟩,⟨Z899,(R Z2487 u128 128),Z3909,Z899⟩,⟨Z1353,(R u57 Z2925 57),Z1353,Z1353⟩⟩,⟨⟨(R Z164 u36 36),(R u100 Z1869 100),Z3458,(R Z164 u36 36)⟩,⟨Z617,(R u100 Z2257 100),Z3749,Z617⟩,⟨Z1001,Z2610,Z3943,Z1001⟩,⟨Z1429,(R u57 Z3003 57),Z1429,Z1429⟩⟩,⟨⟨Z396,(R u37 Z1959 37),Z3524,Z396⟩,⟨Z724,Z2330,Z3816,Z724⟩,⟨(R u21 Z1130 21),(R u120 Z2678 120),(R u81 Z3984 81),(R u21 Z1130 21)⟩,⟨(R u32 Z1501 32),Z3158,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨Z512,(R u57 Z2074 57),Z3613,Z512⟩,⟨(R u32 Z791 32),Z2370,Z3864,(R u32 Z791 32)⟩,⟨(R u57 Z1242 57),(R u120 Z2790 120),Z4041,(R u57 Z1242 57)⟩,⟨(R u32 Z1559 32),(R u64 (R u32 Z3280 32) 64),(R u32 Z1559 32),(R u32 Z1559 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u100 Z1750 100),Z3408,(R u1 Z45 1)⟩,⟨Z567,Z2223,Z3712,Z567⟩,⟨(R Z908 u17 17),Z2551,Z3918,(R Z908 u17 17)⟩,⟨(R Z1363 u28 28),(R u121 Z2940 121),(R Z1363 u28 28),(R Z1363 u28 28)⟩⟩,⟨⟨(R u100 Z187 100),(R u37 Z1879 37),Z3496,(R u100 Z187 100)⟩,⟨(R Z642 u5 5),(R u100 Z2263 100),Z3757,(R Z642 u5 5)⟩,⟨(R Z1015 u28 28),Z2619,Z3953,(R Z1015 u28 28)⟩,⟨Z1436,Z3052,Z1436,Z1436⟩⟩,⟨⟨Z459,(R u37 Z1972 37),Z3564,Z459⟩,⟨Z743,Z2341,Z3823,Z743⟩,⟨(R u21 Z1141 21),(R u120 Z2684 120),(R u81 Z4000 81),(R u21 Z1141 21)⟩,⟨(R u32 Z1511 32),Z3183,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨Z518,(R (R Z2112 u73 73) u97 97),Z3635,Z518⟩,⟨Z807,Z2387,Z3871,Z807⟩,⟨(R u57 Z1254 57),(R u127 (R u120 Z2837 120) 127),Z4056,(R u57 Z1254 57)⟩,⟨(R Z1579 u63 63),Z3319,(R Z1579 u63 63),(R Z1579 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1785,Z3427,(R u1 Z102 1)⟩,⟨(R Z591 u28 28),Z2233,Z3724,(R Z591 u28 28)⟩,⟨Z945,Z2565,Z3924,Z945⟩,⟨(R (R (R Z1389 u83 83) u89 89) u123 123),(R u57 Z2949 57),(R (R (R Z1389 u83 83) u89 89) u123 123),(R (R (R Z1389 u83 83) u89 89) u123 123)⟩⟩,⟨⟨(R Z272 u5 5),(R u37 Z1906 37),Z3505,(R Z272 u5 5)⟩,⟨Z678,Z2272,Z3775,Z678⟩,⟨(R u21 Z1050 21),(R (R Z2645 u83 83) u123 123),Z3963,(R u21 Z1050 21)⟩,⟨(R u21 Z1449 21),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z472,(R u100 Z2048 100),Z3570,Z472⟩,⟨Z777,Z2353,Z3835,Z777⟩,⟨Z1188,(R u100 Z2689 100),(R u81 Z4014 81),Z1188⟩,⟨Z1517,(R (R Z3207 u122 122) u128 128),Z1517,Z1517⟩⟩,⟨⟨Z522,Z2139,Z3642,Z522⟩,⟨Z816,(R Z2406 u63 63),Z3876,Z816⟩,⟨(R Z1309 u28 28),(R (R u120 Z2910 120) u128 128),Z4125,(R Z1309 u28 28)⟩,⟨(R u32 Z1614 32),Z3326,(R u32 Z1614 32),(R u32 Z1614 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R u32 Z1626 32) 64),Z3351,(R u1 Z9 1)⟩,⟨Z532,Z2188,Z3663,Z532⟩,⟨Z896,(R (R Z2484 u111 111) u128 128),(R u81 Z3899 81),Z896⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),(R u57 Z2922 57),Z4141,(R (R (R Z1338 u82 82) u89 89) u122 122)⟩⟩,⟨⟨Z155,(R u100 Z1865 100),Z3439,Z155⟩,⟨Z613,(R u100 Z2254 100),Z3745,Z613⟩,⟨(R Z962 u17 17),(R (R Z2593 u82 82) u122 122),Z3938,(R Z962 u17 17)⟩,⟨Z1423,(R u57 Z2956 57),Z1423,Z1423⟩⟩,⟨⟨Z353,(R u101 Z1936 101),Z3517,Z353⟩,⟨Z690,Z2299,Z3789,Z690⟩,⟨(R u21 Z1081 21),Z2662,Z3974,(R u21 Z1081 21)⟩,⟨(R u21 Z1462 21),(R (R Z3129 u53 53) u63 63),(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩,⟨⟨Z479,Z2064,Z3601,Z479⟩,⟨(R u32 Z785 32),Z2366,Z3861,(R u32 Z785 32)⟩,⟨(R u32 Z1199 32),Z2753,Z4027,(R u32 Z1199 32)⟩,⟨(R u32 Z1554 32),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128),(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1732,Z3375,(R u1 Z42 1)⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z2217 u111 111) u123 123),Z3670,(R (R Z560 u67 67) u73 73)⟩,⟨Z901,(R u57 Z2490 57),Z3910,Z901⟩,⟨Z1355,(R u57 Z2927 57),Z1355,Z1355⟩⟩,⟨⟨(R Z165 u36 36),(R u100 Z1870 100),Z3467,(R Z165 u36 36)⟩,⟨Z619,(R u100 Z2258 100),Z3750,Z619⟩,⟨(R Z1011 u28 28),Z2615,Z3944,(R Z1011 u28 28)⟩,⟨Z1430,(R u57 Z3013 57),Z1430,Z1430⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1969 37),Z3525,(R u1 Z408 1)⟩,⟨Z734,Z2335,Z3817,Z734⟩,⟨(R u21 Z1131 21),(R u120 (R u100 Z2679 100) 120),(R u81 Z3986 81),(R u21 Z1131 21)⟩,⟨(R u32 Z1503 32),Z3166,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨Z513,(R u57 Z2083 57),Z3619,Z513⟩,⟨(R u32 Z794 32),Z2371,Z3865,(R u32 Z794 32)⟩,⟨(R u57 Z1245 57),(R u120 Z2793 120),Z4042,(R u57 Z1245 57)⟩,⟨(R u32 Z1561 32),(R u64 (R u32 Z3283 32) 64),(R u32 Z1561 32),(R u32 Z1561 32)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z1763 u66 66) u97 97),Z3412,(R u1 Z90 1)⟩,⟨(R Z588 u28 28),Z2224,Z3713,(R Z588 u28 28)⟩,⟨Z941,Z2560,Z3919,Z941⟩,⟨(R Z1364 u28 28),(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123),(R Z1364 u28 28),(R Z1364 u28 28)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3498,(R (R Z188 u66 66) u67 67)⟩,⟨(R Z644 u5 5),(R u100 Z2266 100),Z3763,(R Z644 u5 5)⟩,⟨(R (R Z1039 u82 82) u83 83),(R (R Z2641 u113 113) u123 123),Z3954,(R (R Z1039 u82 82) u83 83)⟩,⟨Z1440,(R Z3076 u28 28),Z1440,Z1440⟩⟩,⟨⟨Z463,(R u37 Z1973 37),Z3566,Z463⟩,⟨Z745,Z2346,Z3825,Z745⟩,⟨(R u21 Z1144 21),(R u120 (R u100 Z2685 100) 120),(R u81 Z4002 81),(R u21 Z1144 21)⟩,⟨(R u32 Z1512 32),Z3204,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨Z519,Z2117,Z3637,Z519⟩,⟨Z808,Z2389,Z3872,Z808⟩,⟨(R Z1256 u17 17),(R u127 (R u120 Z2840 120) 127),Z4057,(R Z1256 u17 17)⟩,⟨(R u127 Z1598 127),Z3321,(R u127 Z1598 127),(R u127 Z1598 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1788 u33 33) u36 36),Z3428,(R u1 Z103 1)⟩,⟨Z592,Z2239,Z3733,Z592⟩,⟨Z946,Z2567,Z3931,Z946⟩,⟨(R (R Z1390 u89 89) u123 123),(R u57 Z2950 57),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨Z308,(R u37 Z1910 37),Z3508,Z308⟩,⟨Z681,(R u37 Z2278 37),Z3776,Z681⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2647,Z3964,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u21 Z1452 21),(R (R Z3104 u122 122) u128 128),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨Z474,(R u120 (R u100 Z2054 100) 120),Z3572,Z474⟩,⟨Z778,Z2356,Z3841,Z778⟩,⟨(R u32 Z1190 32),(R u120 (R u100 Z2690 100) 120),Z4017,(R u32 Z1190 32)⟩,⟨Z1519,(R (R Z3210 u122 122) u128 128),Z1519,Z1519⟩⟩,⟨⟨Z525,Z2140,Z3644,Z525⟩,⟨Z818,Z2435,Z3881,Z818⟩,⟨(R Z1310 u28 28),(R (R u120 Z2911 120) u128 128),Z4133,(R Z1310 u28 28)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z3327,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u32 (R Z1627 u28 28) 32),Z3352,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z533,Z2191,Z3665,Z533⟩,⟨Z897,(R (R Z2485 u111 111) u128 128),Z3900,Z897⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R u57 Z2923 57),Z4146,(R (R (R Z1339 u82 82) u89 89) u122 122)⟩⟩,⟨⟨Z158,(R u100 Z1867 100),Z3445,Z158⟩,⟨Z615,Z2255,Z3746,Z615⟩,⟨Z989,Z2594,Z3940,Z989⟩,⟨Z1424,(R u57 Z3001 57),Z1424,Z1424⟩⟩,⟨⟨Z377,(R u101 Z1937 101),Z3519,Z377⟩,⟨Z692,(R u101 Z2307 101),Z3792,Z692⟩,⟨(R u21 Z1082 21),(R u120 Z2674 120),Z3979,(R u21 Z1082 21)⟩,⟨(R u21 Z1464 21),(R u127 (R u121 Z3132 121) 127),(R u21 Z1464 21),(R u21 Z1464 21)⟩⟩,⟨⟨Z480,(R u57 Z2067 57),Z3603,Z480⟩,⟨Z788,Z2367,Z3862,Z788⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z2771,Z4032,(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R u32 Z1556 32),(R u64 Z3276 64),(R u32 Z1556 32),(R u32 Z1556 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1734 u33 33) u36 36),Z3390,(R u1 Z43 1)⟩,⟨Z565,(R (R Z2219 u111 111) u123 123),Z3708,Z565⟩,⟨Z903,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3911,Z903⟩,⟨Z1358,(R u57 Z2928 57),Z1358,Z1358⟩⟩,⟨⟨(R u100 Z185 100),(R u37 Z1873 37),Z3488,(R u100 Z185 100)⟩,⟨Z621,Z2259,Z3752,Z621⟩,⟨(R Z1013 u28 28),Z2616,Z3945,(R Z1013 u28 28)⟩,⟨Z1434,(R u57 Z3014 57),Z1434,Z1434⟩⟩,⟨⟨(R u1 Z420 1),(R u37 Z1970 37),Z3543,(R u1 Z420 1)⟩,⟨Z736,Z2336,Z3820,Z736⟩,⟨(R u21 Z1133 21),(R u120 Z2680 120),(R u81 Z3996 81),(R u21 Z1133 21)⟩,⟨Z1506,(R u64 Z3174 64),Z1506,Z1506⟩⟩,⟨⟨Z515,(R u121 Z2093 121),Z3620,Z515⟩,⟨(R u32 Z796 32),Z2377,Z3866,(R u32 Z796 32)⟩,⟨(R u57 Z1248 57),Z2806,Z4043,(R u57 Z1248 57)⟩,⟨Z1565,Z3317,Z1565,Z1565⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1765,Z3424,(R u1 Z91 1)⟩,⟨(R Z589 u28 28),Z2226,Z3715,(R Z589 u28 28)⟩,⟨Z943,Z2562,(R u81 Z3921 81),Z943⟩,⟨(R Z1365 u28 28),(R u57 Z2947 57),(R Z1365 u28 28),(R Z1365 u28 28)⟩⟩,⟨⟨Z261,(R u101 Z1889 101),Z3500,Z261⟩,⟨Z671,(R u100 Z2267 100),Z3773,Z671⟩,⟨(R u21 Z1044 21),(R (R (R Z2642 u83 83) u113 113) u123 123),Z3959,(R u21 Z1044 21)⟩,⟨(R Z1441 u96 96),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨Z466,(R u101 Z1996 101),Z3568,Z466⟩,⟨Z748,Z2347,Z3830,Z748⟩,⟨Z1154,(R u120 Z2686 120),(R u81 Z4004 81),Z1154⟩,⟨(R u32 Z1513 32),(R (R Z3205 u122 122) u128 128),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨Z520,Z2135,Z3639,Z520⟩,⟨Z810,Z2395,Z3874,Z810⟩,⟨Z1288,(R u120 Z2888 120),Z4058,Z1288⟩,⟨(R (R (R Z1600 u87 87) u93 93) u96 96),Z3322,(R (R (R Z1600 u87 87) u93 93) u96 96),(R (R (R Z1600 u87 87) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u100 Z1796 100),Z3432,(R u1 Z104 1)⟩,⟨Z595,Z2242,Z3735,Z595⟩,⟨Z954,(R (R (R Z2589 u82 82) u113 113) u122 122),Z3932,Z954⟩,⟨(R (R (R Z1391 u83 83) u89 89) u123 123),(R u57 Z2953 57),(R (R (R Z1391 u83 83) u89 89) u123 123),(R (R (R Z1391 u83 83) u89 89) u123 123)⟩⟩,⟨⟨Z317,(R u37 Z1911 37),Z3509,Z317⟩,⟨Z683,(R u37 Z2284 37),Z3780,Z683⟩,⟨(R u21 Z1077 21),Z2649,Z3965,(R u21 Z1077 21)⟩,⟨(R u21 Z1456 21),(R u57 Z3111 57),(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩,⟨⟨Z475,(R u100 Z2055 100),Z3574,Z475⟩,⟨(R u32 Z780 32),Z2358,Z3854,(R u32 Z780 32)⟩,⟨(R u32 Z1193 32),(R u120 Z2691 120),Z4018,(R u32 Z1193 32)⟩,⟨Z1525,(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128),Z1525,Z1525⟩⟩,⟨⟨Z528,Z2141,Z3645,Z528⟩,⟨Z821,(R u64 Z2438 64),Z3895,Z821⟩,⟨(R Z1311 u28 28),(R u57 Z2916 57),Z4134,(R Z1311 u28 28)⟩,⟨(R u32 Z1620 32),Z3328,(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
