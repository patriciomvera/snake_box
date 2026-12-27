import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 169328817643540) (lf 17114710206) (lf 9518817198302440767492)) (node (lf 7674566190327676371080) (lf 56630151028807) (lf 3219847) (lf 7674566190327676371080)) (node (lf 7969822190145161576584) (lf 14564384981) (lf 14362001443) (lf 7969822190145161576584)) (node (lf 99517413499013) (lf 15638241481) (lf 117661971955796) (lf 99517413499013))) (node (node (lf 13221601413) (lf 136901614297269) (lf 3375385) (lf 13221601413)) (node (lf 86321931657363) (lf 12175328519692063703106) (lf 10939990040) (lf 86321931657363)) (node (lf 85837127663781805736280084) (lf 51133398294557) (lf 117659019165736) (lf 85837127663781805736280084)) (node (lf 10920688686960707141640) (lf 9298226494919463764140) (lf 136354877866086) (lf 10920688686960707141640))) (node (node (lf 22541666164741) (lf 8389107741) (lf 3309867) (lf 22541666164741)) (node (lf 30238650343447) (lf 8707854109071898083468) (lf 100066027552796) (lf 30238650343447)) (node (lf 105014031999119) (lf 14832771233) (lf 13087719478) (lf 105014031999119)) (node (lf 1433763) (lf 2040037) (lf 1433763) (lf 1433763))) (node (node (lf 7379454317793297612932) (lf 140200551833759) (lf 3244363) (lf 7379454317793297612932)) (node (lf 118209782210711) (lf 14027399313) (lf 117658348077086) (lf 118209782210711)) (node (lf 10805813401) (lf 130857454854310) (lf 15302418532) (lf 10805813401)) (node (lf 12819226791) (lf 843831) (lf 12819226791) (lf 12819226791)))) (node (node (node (lf 1597573) (lf 1499191) (lf 1024121) (lf 1597573)) (node (lf 7674638256168252833928) (lf 118210990497927) (lf 85771570872336) (lf 7674638256168252833928)) (node (lf 32437673631771) (lf 136903762043081) (lf 15435874339) (lf 32437673631771)) (node (lf 56628003282983) (lf 15638012073) (lf 138552693194836) (lf 56628003282983))) (node (node (lf 79187223900077411688054791) (lf 101716973658265) (lf 3490077) (lf 79187223900077411688054791)) (node (lf 99516339658901) (lf 1794255) (lf 10201096216) (lf 99516339658901)) (node (lf 103914654638221) (lf 16980353243) (lf 139649252048936) (lf 103914654638221)) (node (lf 10920940892388331913224) (lf 17114718415) (lf 16644923512) (lf 10920940892388331913224))) (node (node (lf 40134926016521) (lf 103915996946589) (lf 3473717) (lf 40134926016521)) (node (lf 100615582834835) (lf 16040714439) (lf 117658213859356) (lf 100615582834835)) (node (lf 1318945) (lf 14497218720) (lf 125356540198966) (lf 1318945)) (node (lf 11879686309) (lf 2072789) (lf 11879686309) (lf 11879686309))) (node (node (lf 95118293082253) (lf 1597507) (lf 3490133) (lf 95118293082253)) (node (lf 1253401) (lf 186923151433748) (lf 139648580960286) (lf 1253401)) (node (lf 303139) (lf 57731273498697) (lf 16644595832) (lf 303139)) (node (lf 16040452239) (lf 16711884985) (lf 16040452239) (lf 16040452239)))) (node (node (node (lf 1335443) (lf 101717107859607) (lf 3195139) (lf 1335443)) (node (lf 1220629) (lf 8486430125394151096454) (lf 13087408144) (lf 1220629)) (node (lf 120407194837147) (lf 16711885001) (lf 16644333688) (lf 120407194837147)) (node (lf 100617059377319) (lf 1958123) (lf 136353804124246) (lf 100617059377319))) (node (node (lf 10134610055) (lf 1116994424628641944) (lf 3227941) (lf 10134610055)) (node (lf 117110136316053) (lf 14027432133) (lf 117657945423896) (lf 117110136316053)) (node (lf 1302559) (lf 14832803997) (lf 109963242962996) (lf 1302559)) (node (lf 8560081976655523119240) (lf 16040927441) (lf 139654620758136) (lf 8560081976655523119240))) (node (node (lf 84122371432581) (lf 1564735) (lf 3408193) (lf 84122371432581)) (node (lf 100615582834823) (lf 14027448521) (lf 138548935098396) (lf 100615582834823)) (node (lf 2214830105) (lf 1603340847951945764) (lf 139650191573046) (lf 2214830105)) (node (lf 12684992653) (lf 1040505) (lf 12684992653) (lf 12684992653))) (node (node (lf 87420906365063) (lf 1630403) (lf 3391845) (lf 87420906365063)) (node (lf 1261025489527685128) (lf 1761367) (lf 12214255651) (lf 1261025489527685128)) (node (lf 1351717) (lf 57731139051561) (lf 17047249022) (lf 1351717)) (node (lf 11879702697) (lf 8389500989) (lf 11879702697) (lf 11879702697)))) (node (node (node (lf 9463472261) (lf 101167352037526) (lf 3416479) (lf 9463472261)) (node (lf 46731190542357) (lf 8560262142083443769540) (lf 136349106503696) (lf 46731190542357)) (node (lf 981886983952629915) (lf 9150562459341049888920) (lf 17046986878) (lf 981886983952629915)) (node (lf 6715398561535624495238) (lf 15906676941) (lf 15772450916) (lf 6715398561535624495238))) (node (node (lf 13356032135) (lf 8389107771) (lf 3457321) (lf 13356032135)) (node (lf 1237015) (lf 15906480325) (lf 139648178307096) (lf 1237015)) (node (lf 105014166282391) (lf 139103053652125) (lf 136351522422836) (lf 105014166282391)) (node (lf 10994736881380318609442) (lf 130857723101360) (lf 10994736881380318609442) (lf 10994736881380318609442))) (node (node (lf 110512261111941) (lf 140200551866551) (lf 3547567) (lf 110512261111941)) (node (lf 118208171532435) (lf 14027432137) (lf 98966650126366) (lf 118208171532435)) (node (lf 10805829789) (lf 131407277777095) (lf 14228676692) (lf 10805829789)) (node (lf 3288719375) (lf 1040487) (lf 3288719375) (lf 3288719375))) (node (node (lf 927837191354310790) (lf 7822338331541218279556) (lf 3482023) (lf 927837191354310790)) (node (lf 119307280490633) (lf 14497276054) (lf 13422362659) (lf 119307280490633)) (node (lf 99517413531813) (lf 15638257833) (lf 126457259802696) (lf 99517413531813)) (node (lf 11879653521) (lf 2089198) (lf 11879653521) (lf 11879653521))))) (node (node (node (node (lf 1106053) (lf 169328347742228) (lf 8523849849) (lf 1106053)) (node (lf 7674638247921714299016) (lf 118211393167559) (lf 3416479) (lf 7674638247921714299016)) (node (lf 7969822190145161560200) (lf 14564384969) (lf 14362632278) (lf 7969822190145161560200)) (node (lf 125905692565637) (lf 15638241449) (lf 125358553464916) (lf 125905692565637))) (node (node (lf 13221666949) (lf 101717107875993) (lf 3408153) (lf 13221666949)) (node (lf 99516071190675) (lf 1695949) (lf 92369177608216) (lf 99516071190675)) (node (lf 85837127663781805736230924) (lf 51132995575837) (lf 126455112319016) (lf 85837127663781805736230924)) (node (lf 10920940892388331929636) (lf 17114718439) (lf 138553901154406) (lf 10920940892388331929636))) (node (node (lf 40133852209157) (lf 68723570810909) (lf 3375413) (lf 40133852209157)) (node (lf 47830836387863) (lf 1695823) (lf 10469531676) (lf 47830836387863)) (node (lf 855771900802187414) (lf 14765719760) (lf 109963377180726) (lf 855771900802187414)) (node (lf 1053944579064430754) (lf 2040021) (lf 1053944579064430754) (lf 1053944579064430754))) (node (node (lf 1155085) (lf 140200551768223) (lf 3375445) (lf 1155085)) (node (lf 118209782145159) (lf 1712273) (lf 126454441230366) (lf 118209782145159)) (node (lf 10805813393) (lf 1071984270166769830) (lf 15436636262) (lf 10805813393)) (node (lf 11745419407) (lf 712759) (lf 11745419407) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 1396149973036613654) (lf 211114689265784) (lf 1204359)) (node (lf 10134659219) (lf 127008023109831) (lf 86871082516496) (lf 10134659219)) (node (lf 50029859676187) (lf 119311441666201) (lf 15436374118) (lf 50029859676187)) (node (lf 56628540153895) (lf 136904835670185) (lf 139652204838996) (lf 56628540153895))) (node (node (lf 10134560903) (lf 136901614280857) (lf 3522845) (lf 10134560903)) (node (lf 117108525703317) (lf 1925327) (lf 13087473688) (lf 117108525703317)) (node (lf 6936696433977169445004) (lf 14832853149) (lf 100067638165556) (lf 6936696433977169445004)) (node (lf 101716705222823) (lf 17114718383) (lf 16913358972) (lf 101716705222823))) (node (node (lf 40134926082057) (lf 139100905906333) (lf 3506485) (lf 40134926082057)) (node (lf 118207768879251) (lf 13893165199) (lf 125354795368476) (lf 118207768879251)) (node (lf 2214846493) (lf 120960776274080) (lf 126456051843126) (lf 2214846493)) (node (lf 12685025453) (lf 2072757) (lf 12685025453) (lf 12685025453))) (node (node (lf 918828892453707908) (lf 565315) (lf 3539285) (lf 918828892453707908)) (node (lf 10330320810210796666888) (lf 186922681532436) (lf 11275624488) (lf 10330320810210796666888)) (node (lf 319523) (lf 57731273498665) (lf 16912449603) (lf 319523)) (node (lf 1450033) (lf 136904768684216) (lf 1450033) (lf 1450033)))) (node (node (node (lf 1597587) (lf 105015642742935) (lf 3227907) (lf 1597587)) (node (lf 46730922074131) (lf 8486466157489704943750) (lf 116557896908816) (lf 46730922074131)) (node (lf 120407060603027) (lf 14564270233) (lf 16912449571) (lf 120407060603027)) (node (lf 100616656707719) (lf 1941613) (lf 138552827412566) (lf 100616656707719))) (node (node (lf 11208351879) (lf 12819325083) (lf 3211559) (lf 11208351879)) (node (lf 99516339626117) (lf 14832771277) (lf 126454038577176) (lf 99516339626117)) (node (lf 86441664369572614550798350) (lf 16980353229) (lf 116560312827956) (lf 86441664369572614550798350)) (node (lf 8560118005452542083208) (lf 15906709713) (lf 139654889193596) (lf 8560118005452542083208))) (node (node (lf 110510650499205) (lf 4228309023) (lf 3440961) (lf 110510650499205)) (node (lf 118207768879239) (lf 1712335) (lf 139648446742556) (lf 118207768879239)) (node (lf 2214830097) (lf 1603338648727093284) (lf 13422362691) (lf 2214830097)) (node (lf 15906218125) (lf 991335) (lf 15906218125) (lf 15906218125))) (node (node (lf 113809185431687) (lf 1613893) (lf 3457381) (lf 113809185431687)) (node (lf 1261025489527668744) (lf 119311441649815) (lf 12215148598) (lf 1261025489527668744)) (node (lf 55528894308389) (lf 15638257893) (lf 116561655005256) (lf 55528894308389)) (node (lf 11879702673) (lf 8389369917) (lf 11879702673) (lf 11879702673)))) (node (node (node (lf 10000343173) (lf 104465886920854) (lf 3514795) (lf 10000343173)) (node (lf 46732801155093) (lf 8560262138234951729288) (lf 138548129792016) (lf 46732801155093)) (node (lf 981886983952621714) (lf 14832853147) (lf 11274838056) (lf 981886983952621714)) (node (lf 8486285992611741450374) (lf 15906676909) (lf 136354743648356) (lf 8486285992611741450374))) (node (node (lf 1122313) (lf 4094074925) (lf 3506473) (lf 1122313)) (node (lf 17044108140563) (lf 13758931085) (lf 86871887822876) (lf 17044108140563)) (node (lf 87421577519247) (lf 9298154428528259072156) (lf 138550545711156) (lf 87421577519247)) (node (lf 1433773) (lf 130857454665904) (lf 1433773) (lf 1433773))) (node (node (lf 92919001391241) (lf 140200551866527) (lf 3408201) (lf 92919001391241)) (node (lf 118209782145171) (lf 1712333) (lf 100066161770526) (lf 118209782145171)) (node (lf 10805829785) (lf 128108608413863) (lf 14362001475) (lf 10805829785)) (node (lf 11879702695) (lf 1040471) (lf 11879702695) (lf 11879702695))) (node (node (lf 26939175837705) (lf 8412670170696942895236) (lf 3252619) (lf 26939175837705)) (node (lf 6789122479188201341064) (lf 118761685827734) (lf 13423108168) (lf 6789122479188201341064)) (node (lf 95119098552453) (lf 136904835915977) (lf 136352864600136) (lf 95119098552453)) (node (lf 797232803100295312) (lf 17114710206) (lf 797232803100295312) (lf 797232803100295312))))) (node (node (node (node (lf 1204357) (lf 1387141674136010772) (lf 1040509) (lf 1204357)) (node (lf 7674638256168252850316) (lf 127007486189767) (lf 3383707) (lf 7674638256168252850316)) (node (lf 1269787) (lf 16711885015) (lf 15301640227) (lf 1269787)) (node (lf 8412526040113556504708) (lf 16712016073) (lf 126458065109076) (lf 8412526040113556504708))) (node (node (lf 13221798021) (lf 136901614297257) (lf 3490073) (lf 13221798021)) (node (lf 99516339626131) (lf 1679555) (lf 98966247473176) (lf 99516339626131)) (node (lf 103914654638235) (lf 68725718556701) (lf 136350717116456) (lf 103914654638235)) (node (lf 10920940888539839889416) (lf 16040911055) (lf 139653412798566) (lf 10920940888539839889416))) (node (node (lf 22541666230281) (lf 103916399665309) (lf 3391797) (lf 22541666230281)) (node (lf 30238247673863) (lf 14027448519) (lf 13087506460) (lf 30238247673863)) (node (lf 855771900802187406) (lf 14765719712) (lf 116560447045686) (lf 855771900802187406)) (node (lf 1417261) (lf 2039989) (lf 1417261) (lf 1417261))) (node (node (lf 86321394720901) (lf 860289795624386718) (lf 3391829) (lf 86321394720901)) (node (lf 6715326495144419672198) (lf 1744981) (lf 136350046027806) (lf 6715326495144419672198)) (node (lf 10805780625) (lf 127558852591782) (lf 1925187) (lf 10805780625)) (node (lf 16040452263) (lf 2039929) (lf 16040452263) (lf 16040452263)))) (node (node (node (lf 1335431) (lf 105015777091751) (lf 3162371) (lf 1335431)) (node (lf 10403111059) (lf 118211393151111) (lf 10939924496) (lf 10403111059)) (node (lf 87421711769747) (lf 136903762043033) (lf 1925283) (lf 87421711769747)) (node (lf 56627600613383) (lf 9150634525732254580904) (lf 125358687682646) (lf 56627600613383))) (node (node (lf 11208302727) (lf 136901614182553) (lf 3408159) (lf 11208302727)) (node (lf 99516071190661) (lf 1794243) (lf 109961363914776) (lf 99516071190661)) (node (lf 8117414157133615939724) (lf 139103053766813) (lf 12080144436) (lf 8117414157133615939724)) (node (lf 101716705222793) (lf 9372022478413690945710) (lf 17047576702) (lf 101716705222793))) (node (node (lf 84122371432583) (lf 1135011022429913244) (lf 3522869) (lf 84122371432583)) (node (lf 100615985504407) (lf 16040714383) (lf 126454307012636) (lf 100615985504407)) (node (lf 2214846489) (lf 1876069) (lf 136351656640566) (lf 2214846489)) (node (lf 15906250925) (lf 1876149) (lf 15906250925) (lf 15906250925))) (node (node (lf 1171471) (lf 581699) (lf 3318163) (lf 1171471)) (node (lf 10330320810210796666888) (lf 1531274456545656852) (lf 12080021539) (lf 10330320810210796666888)) (node (lf 1351843) (lf 57731273269289) (lf 16913031292) (lf 1351843)) (node (lf 3288670225) (lf 2072701) (lf 3288670225) (lf 3288670225)))) (node (node (node (lf 873787397950718084) (lf 104465954168998) (lf 3252619) (lf 873787397950718084)) (node (lf 46732801122323) (lf 1646665) (lf 117657408552976) (lf 46732801122323)) (node (lf 120409073885339) (lf 16711884953) (lf 16912769148) (lf 120409073885339)) (node (lf 127005875314855) (lf 68726792429645) (lf 139652339056726) (lf 127005875314855))) (node (node (lf 11208417415) (lf 1548349) (lf 3408169) (lf 11208417415)) (node (lf 7822122132367603810436) (lf 15906513101) (lf 136349643374616) (lf 7822122132367603810436)) (node (lf 88521357615255) (lf 14832738461) (lf 117659824472116) (lf 88521357615255)) (node (lf 8560118009301034123400) (lf 130857723298000) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 92919001325701) (lf 8523341855) (lf 3506497) (lf 92919001325701)) (node (lf 118209782161559) (lf 14027448465) (lf 10940039198) (lf 118209782161559)) (node (lf 2214797329) (lf 1062977070777794724) (lf 13423370312) (lf 2214797329)) (node (lf 8707709976289488437388) (lf 991319) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 96217938927759) (lf 55531042054213) (lf 3506533) (lf 96217938927759)) (node (lf 101715631349911) (lf 14497276102) (lf 1335363) (lf 101715631349911)) (node (lf 55528088969221) (lf 16712016103) (lf 117661166649416) (lf 55528088969221)) (node (lf 11879686313) (lf 139104060407996) (lf 11879686313) (lf 11879686313)))) (node (node (node (lf 11074084997) (lf 101717107974313) (lf 3547567) (lf 11074084997)) (node (lf 46732801187861) (lf 8560262142083443769480) (lf 139647641436176) (lf 46732801187861)) (node (lf 1286173) (lf 14765744282) (lf 13087604776) (lf 1286173)) (node (lf 8486322024707295297670) (lf 16980484301) (lf 138553766936676) (lf 8486322024707295297670))) (node (node (lf 40133852209159) (lf 4094074909) (lf 3522857) (lf 40133852209159)) (node (lf 30238247673875) (lf 15906611405) (lf 10940022812) (lf 30238247673875)) (node (lf 105014032031895) (lf 69825364353055) (lf 139650057355316) (lf 105014032031895)) (node (lf 1417379) (lf 129757943038128) (lf 1417379) (lf 1417379))) (node (node (lf 110512261177481) (lf 105015642808479) (lf 3490121) (lf 110512261177481)) (node (lf 100615985488007) (lf 14027432081) (lf 13087522846) (lf 100615985488007)) (node (lf 10805829777) (lf 131407143297191) (lf 14362894422) (lf 10805829777)) (node (lf 12819243183) (lf 1040439) (lf 12819243183) (lf 12819243183))) (node (node (lf 97317584773257) (lf 8412670172895966150788) (lf 3449251) (lf 97317584773257)) (node (lf 7969822190145161576596) (lf 118761685827734) (lf 14227767331) (lf 7969822190145161576596)) (node (lf 125905692598437) (lf 136904835915945) (lf 138551887888456) (lf 125905692598437)) (node (lf 1482805) (lf 2089150) (lf 1482805) (lf 1482805))))) (node (node (node (node (lf 1335429) (lf 846777897163456660) (lf 1040505) (lf 1335429)) (node (lf 7674638256168252850312) (lf 127008023060679) (lf 3244417) (lf 7674638256168252850312)) (node (lf 17044376608787) (lf 14564384921) (lf 15302156388) (lf 17044376608787)) (node (lf 1368103) (lf 16712016041) (lf 136353669906516) (lf 1368103))) (node (node (lf 4765048839) (lf 136901614297241) (lf 3522841) (lf 4765048839)) (node (lf 86321931657349) (lf 1695939) (lf 100065759117336) (lf 86321931657349)) (node (lf 103914386186381) (lf 14832853205) (lf 138549740404776) (lf 103914386186381)) (node (lf 10920940892388331929608) (lf 16040911023) (lf 16643981419) (lf 10920940892388331929608))) (node (node (lf 40133852274697) (lf 139100906021021) (lf 3424565) (lf 40133852274697)) (node (lf 47832447000599) (lf 16040730831) (lf 116558702215196) (lf 47832447000599)) (node (lf 855771900802154638) (lf 14765654176) (lf 117659958689846) (lf 855771900802154638)) (node (lf 7315234853) (lf 2072805) (lf 7315234853) (lf 7315234853))) (node (node (lf 95117487743109) (lf 1441185969645944864) (lf 3473749) (lf 95117487743109)) (node (lf 7895918115861830975622) (lf 186923151433796) (lf 138549069316126) (lf 7895918115861830975622)) (node (lf 725166411895472272) (lf 1908841) (lf 16643981379) (lf 725166411895472272)) (node (lf 12819226767) (lf 16712016057) (lf 12819226767) (lf 12819226767)))) (node (node (node (lf 1597575) (lf 105015777091735) (lf 3187075) (lf 1597575)) (node (lf 84672462880915) (lf 7896134315035445444742) (lf 100065222246416) (lf 84672462880915)) (node (lf 102815008792731) (lf 14564368585) (lf 16643981347) (lf 102815008792731)) (node (lf 88859811120685952352403462) (lf 1941739) (lf 126458199326806) (lf 88859811120685952352403462))) (node (node (lf 13355786375) (lf 833265998702641304) (lf 3178789) (lf 13355786375)) (node (lf 117108257235077) (lf 1053962173398220994) (lf 116558433779736) (lf 117108257235077)) (node (lf 8117414157133615890572) (lf 14832804045) (lf 13087703092) (lf 8117414157133615890572)) (node (lf 6789194545579406164104) (lf 16040960209) (lf 138555109113976) (lf 6789194545579406164104))) (node (node (lf 110510650499207) (lf 1135011022027194524) (lf 3359031) (lf 110510650499207)) (node (lf 118208171548823) (lf 14027448521) (lf 136349911810076) (lf 118208171548823)) (node (lf 2214846481) (lf 1603340847951945796) (lf 138550679928886) (lf 2214846481)) (node (lf 15906218149) (lf 1745077) (lf 15906218149) (lf 15906218149))) (node (node (lf 43433863667727) (lf 1614019) (lf 3514795) (lf 43433863667727)) (node (lf 1261025489527685140) (lf 1531274456545656852) (lf 12080930868) (lf 1261025489527685140)) (node (lf 1368227) (lf 66527500738633) (lf 17046683715) (lf 1368227)) (node (lf 97318524493969) (lf 8389501021) (lf 97318524493969) (lf 97318524493969)))) (node (node (node (lf 1089541) (lf 104465954168982) (lf 3293443) (lf 1089541)) (node (lf 29139004497941) (lf 12101532526851584983048) (lf 125353990062096) (lf 29139004497941)) (node (lf 837756402579759250) (lf 136903761928345) (lf 17046683683) (lf 837756402579759250)) (node (lf 127005875364007) (lf 16980484325) (lf 126459138850916) (lf 127005875364007))) (node (node (lf 13355901063) (lf 4094124085) (lf 3424553) (lf 13355901063)) (node (lf 7822230220957683957892) (lf 14832738501) (lf 138548666662936) (lf 7822230220957683957892)) (node (lf 105014166282395) (lf 16980353181) (lf 126455917625396) (lf 105014166282395)) (node (lf 8560118009301034107016) (lf 130857723297968) (lf 8560118009301034107016) (lf 8560118009301034107016))) (node (node (lf 110511187370117) (lf 105015911309471) (lf 3522881) (lf 110511187370117)) (node (lf 100615985488019) (lf 14027448465) (lf 92369580261406) (lf 100615985488019)) (node (lf 88521357631633) (lf 1892455) (lf 14227767363) (lf 88521357631633)) (node (lf 3288719399) (lf 991287) (lf 3288719399) (lf 3288719399))) (node (node (lf 113810124972175) (lf 125907571875973) (lf 3539301) (lf 113810124972175)) (node (lf 119307280507017) (lf 118761685827734) (lf 1597603) (lf 119307280507017)) (node (lf 88253503491431971867082756) (lf 15638257865) (lf 125357748158536) (lf 88253503491431971867082756)) (node (lf 11879686289) (lf 2089087) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 13221568645) (lf 101717107974297) (lf 3358983) (lf 13221568645)) (node (lf 46732801122309) (lf 8560262142083443753096) (lf 85772107743256) (lf 46732801122309)) (node (lf 85835946946058649289785356) (lf 1810525) (lf 116559507521576) (lf 85835946946058649289785356)) (node (lf 1384489) (lf 16980484269) (lf 139653278580836) (lf 1384489))) (node (node (lf 40134925950983) (lf 8389107765) (lf 3244331) (lf 40134925950983)) (node (lf 17044108140551) (lf 15906480269) (lf 98966515908636) (lf 17044108140551)) (node (lf 105014032031887) (lf 14832836817) (lf 12214362166) (lf 105014032031887)) (node (lf 1532077) (lf 2072825) (lf 1532077) (lf 1532077))) (node (node (lf 110512261243017) (lf 140200551833775) (lf 3162443) (lf 110512261243017)) (node (lf 118208171532423) (lf 1712329) (lf 116558836432926) (lf 118208171532423)) (node (lf 88521223381137) (lf 130857454854342) (lf 15301640259) (lf 88521223381137)) (node (lf 16040468655) (lf 843863) (lf 16040468655) (lf 16040468655))) (node (node (lf 6493974569610265067656) (lf 1630279) (lf 3187075) (lf 6493974569610265067656)) (node (lf 7969822186296669536392) (lf 14430027926) (lf 14228414548) (lf 7969822186296669536392)) (node (lf 99517145063557) (lf 16712016101) (lf 139651399532616) (lf 99517145063557)) (node (lf 169328817643556) (lf 17114710206) (lf 169328817643556) (lf 169328817643556))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc0c08249040d 0x11c624184708303 0x113a2dac09b0401 0x1086210844f890a) (w 0xbe22dbc0c701dd 0x8340ce45b9819e 0xefc29d45bb83c2 0xf141e585ae8b7b)) (q (w 0xc54189857a8b7f 0x12d418884ac8627 0x120c22843138626 0x170e16f83428b83) (w 0x111a1c5c38b07d5 0x98410b444788fa 0x171e24184648b8b 0x170613385c10889))) (q (q (w 0xbf22e4c28705f5 0x111c10242fd8512 0xfaa223c26708a6 0xf142de45cb870a) (w 0x106e20d84288b7b 0x10a61df83c90b0d 0x81a2e6c2890029 0xf6c2d845cf82f2)) (q (w 0xa6c158829c8ba3 0x174e0e481c28563 0x522eac4830889 0xfd22b4c5110ad2) (w 0xce619c85d7873a 0x11a42ecc46f0895 0x177617582030bb7 0x11a22efc2590385)))) (q (q (q (w 0x9c42e645e188de 0x112c20d811e8b9b 0x178e1998342823f 0xd2a220c4410371) (w 0x56c1a445e5863e 0x17a616483ac8bcf 0xc722f5c2b90769 0x137400a41138226)) (q (w 0x86427944dd89aa 0x32400a45ed82de 0x17be2b8855101a2 0x129a2f8c03b053d) (w 0x14aa2f9c4a50442 0x8ae2f982270456 0x17ce22284830869 0x114a2fac0a70205))) (q (q (w 0x104a2fbc43708fa 0x17e6000843f08f6 0x70a21bc47d086d 0xd4a23ec2470496) (w 0x119417345fb82e6 0x8fc2da45fd8832 0xeec0e683b48bff 0x662300c3b50742)) (q (w 0x11720d5c1db0356 0x10ee21d845d88de 0xb9a213c41d084d 0x26425f42e784ea) (w 0x10542098000897f 0xeec15a83a08827 0xdc414b42b5876e 0x10560878142876f))))) (q (q (q (q (w 0x150a1dbc04b076d 0x10f22a4c54904ea 0x26c101443d883a 0x107620e844c8407) (w 0x6e2226c5f90371 0x118415041b9887e 0x92412281c2887f 0x11861df85b2848b)) (q (w 0x17e622284830845 0x12fa301c4710869 0x171c21144bf8136 0x103c20680008c0b) (w 0x16f40b9859c881b 0x1194174440f8782 0x11e421c44198832 0x119630280ee8873))) (q (q (w 0x1814174460785d2 0x6ae0b781aa8c13 0x692200c2610801 0x802305c17306e2) (w 0x2122ecc4250bb2 0x12c305460d83ee 0xedc21d860a8c1f 0x43404743b78096)) (q (w 0xc5e18b83ea8877 0xad60cc81bb0569 0x1fa305c09101f9 0x6fc127407f83c6) (w 0xf0415a424d849a 0x89c11681ab077e 0x5bc2d6831507d6 0xfe20d5c03907f2)))) (q (q (q (w 0xf8c2ca424f86ba 0x11a417542b5850e 0x8fc2da844b08de 0x167c2c582750136) (w 0xefc1e083c30b66 0x14f215ac2b50afe 0x12e42a882b5078a 0xd6c1ae81ab049e)) (q (w 0x15fc13a83b6856b 0xf0c188859f0b16 0x6821dbc3eb0782 0x18040f582b90be2) (w 0x68616f83bb076a 0x10d40d0860f0afd 0x26c10284450906 0x167c2c5823f02e6))) (q (q (w 0xf041e183e90b66 0x14f41db85ad077e 0xad40ca8529078a 0x61c0d5824f0972) (w 0x6861ae835b04fe 0x69a0d5c1e300f1 0xc94174424f8096 0x3b630280ec84ff)) (q (w 0x15a215ac0db05f5 0xe410c435d81b6 0xc7c1a143b7806e 0x11160f0819a87d3) (w 0x1112234c02d0201 0xbec10c8217076e 0xc94176444581aa 0x42c0904483813a)))))) (q (q (q (q (q (w 0x17c616983488217 0x111622280d50bd9 0xd12307c3350695 0xe142b946118656) (w 0x185602b85f48c27 0x86230bc5db05d9 0x11ca1adc2fb06b6 0x6c07e447388f2)) (q (w 0xdd41f544798202 0x186e18082f88c33 0x7600d801d040d 0x174a30ec3070201) (w 0xbc1b241dd83ba 0x187e03a81468ba7 0x8541d583a30335 0x97c2ef462187f6))) (q (q (w 0x188e20285b08bbf 0x189610b81e10431 0x85a22bc45908ad 0x3b417746278bbe) (w 0x18a61e2851081db 0x172a315c09d04fd 0xf542e845cb8622 0x18b612883fc8ba3)) (q (w 0xff2317c0cd0b89 0x1672318c1c304b6 0x6aa319c57d04ea 0xe441d641ab8066) (w 0xa4e1388292875b 0xa3a148c2710521 0x9bc13e428f84e2 0x9e6137827884fb)))) (q (q (q (w 0x66213dc26f04f5 0x5bc0ce419982de 0x66e0b7819a833b 0x6121c7c38f0741) (w 0x5bc2dd418582da 0x16ee1c885e88743 0x18ba207c3bf081d 0x5b40ee45e9843e)) (q (w 0x63e0b5818e83bb 0xbf20bbc16902ed 0x14642f742fd81be 0x111610484448bdf) (w 0x220bc4170001 0x107c01440018822 0xa8622f82a08053 0x1092014c4850051))) (q (q (w 0x1164215441188de 0xa8623f82a0883f 0x10c2000c4810001 0x11b420b442588f6) (w 0xa9e1538014882f 0x52137c26f0029 0x9c400a426984d2 0xa96152801484e3)) (q (w 0x52156c2ad0029 0x158400a442b8a3a 0x11662aa80148863 0x5222fc5590029) (w 0x15c400a446d8ada 0x11ee2ae801488df 0x5223fc5410029 0x12ac00a44818ac6))))) (q (q (q (q (w 0x12ae2978014890b 0x52248c4910029 0x4c1574015898a 0x131627b82ae8027) (w 0xaba004c009055d 0x1434262400f801e 0x9a627a8268855f 0x10c2215c4eb0855)) (q (w 0x13ec22c44318a0e 0x117e27f845e88b3 0x11ba236c51508d9 0x140c23d446f8a32) (w 0x11fe279847e88f7 0x1212240c50b0901 0x13bc25544858942 0x123624684908957))) (q (q (w 0x7fa00ac4bd0029 0x8fc268449182e6 0x175424844c5847a 0x3c009856889d7) (w 0xd4227ac5a90012 0x3242b444f788e2 0x6541b244fb81a2 0x167c13a857e8a0f)) (q (w 0x15fc1b7859e8a1b 0x102420385b286df 0x14be16983428a3b 0x6cc10a825903b9) (w 0x7760ca8379036a 0x150606880c90955 0x15561d1819506c1 0x26417745598706)))) (q (q (q (w 0x158630282ee8abb 0x171c175456381e6 0x6240c6844c8adb 0x6360c381a28313) (w 0x29408680d9011d 0x24c05d80ee811f 0x1ae15d806a8347 0x11ba226c28305e9)) (q (w 0x15c62d68009001e 0xd72302c0e308dd 0xe8c1fc435d81c6 0x18d613083fc8c5f) (w 0xe8c1bb828706bd 0x96012826e8c6f 0x10c231cc04b01e5 0x18ee0048013001e))) (q (q (w 0x1060ba80410351 0xfe2012c16d0049 0xb5c042416d8752 0x4c13842d780ee) (w 0x18fe1d183608c7b 0x65e1d3819706c1 0xe9e14480e305f5 0x692320c5df07f9)) (q (w 0x180e0c583530c06 0x82a321c2870539 0x99a210c0f10842 0x4c2b845f78bee) (w 0x30421045718b5a 0x1044075442184a6 0x191e07085c48c8b 0x19261c883f90b59))))))) (q (q (q (q (q (q (w 0x18f614182890c79 0xa6a325c1f30109 0x662158c2b104fa 0x6661b2835f03ca) (w 0x7e14e801f0531 0x1802326c27d0531 0x1d4042464f8752 0x98c1fd465183e6)) (q (w 0x6404246538756 0x71c0bb4019810e 0x5de1bc8554810b 0xfdc1af81a106c1) (w 0xd6416482908343 0xd661df8526838f 0x14922aac38f0771 0xd6c2224655880e))) (q (q (w 0x1784176435b81aa 0x16e2222c34f08ea 0xb42e945b9860e 0xe661cc83bc8ba7) (w 0x195e10c802d01fd 0xbea32cc0510205 0xac081465b81aa 0x9d42ae402b81fa)) (q (w 0x197616f83bc8abb 0xc0c32fc2df0691 0x198e2b080ee8cc3 0x3a407281350689) (w 0x199618d82f9011a 0xff4333c4050add 0x47608e81170466 0x130c334c1610689)))) (q (q (q (w 0xc6c1df856b023a 0x23433284a9019e 0x17d2067c30505f2 0xf8c2ad411d80aa) (w 0x19961df856a8beb 0x33e29f80cf0be9 0xd0a335c5db0401 0xd1a336c2df0606)) (q (w 0xc1c17c466f85c6 0x19ce1eb853e8ce3 0x15aa067c0cf0ace 0xea41ff46758812) (w 0x4c00482688cef 0x185c100467985a6 0x19f604e82008cf7 0x193233cc2db0cf1))) (q (q (w 0x8cc1fe464d803e 0x19fe13585fa8467 0x1a0633983bf0acd 0xbe2341c41d08ed) (w 0x27433d4685860a 0xa2c17a467b84d6 0x39409e83fc8d0f 0x1a26202856a827b)) (q (w 0x46233cc5650cf1 0xd242f381610466 0x19cc2b383150cf2 0x1a042b58667019e) (w 0x4663408688819f 0x17d417c808d0279 0x4642b780cf0a7e 0x46618285f4819f))))) (q (q (q (q (w 0x19cc2b3853f019e 0xbd401b82f8819f 0x8ce1c3851a827b 0x4f228dc41d0bfd) (w 0xbea067c0cf060a 0xd1217dc0350612 0xe8c0d0456f82b2 0xe8c1fd41a186ea)) (q (w 0x3c602380f08bcf 0x33e29f80cf0be9 0x159a146c28d05fd 0x33e29f80cf07ae) (w 0x19e22fac3c70ce9 0x15961698565001e 0xbaa333c15101dd 0xb6c1a1466b8cd6))) (q (q (w 0x130c121867a8ceb 0xb3e16783428cf3 0x19e618f832b0cf1 0x8041df823f0ad5) (w 0x26c176846b083a 0x9ac25483c30aae 0x14b418f86730ace 0x8f433d8556883b)) (q (w 0x10740b084c30786 0x14b418f86730ace 0x159c1a18349078a 0x19e42ab441d8ce6) (w 0xf141e1831d0a5a 0x19cc2b380cf0aca 0x19cc2b38665083a 0x15961c383ea819f)))) (q (q (q (w 0x46420e82db019d 0x33e29f86730ace 0xd9208cc23f03fd 0xdec143819905f6) (w 0x7fe16883ba8333 0xbd2168c19f0719 0x65410c42fb8522 0xe3616f829e86f7)) (q (w 0x10762fa83c10acd 0xfaa29fc0d10cad 0xc5417c45f5862a 0xbaa332c0d50caf) (w 0x19fc119467384d6 0x130a119c3670abe 0x24404e80fd02c2 0xc5406782270ce6))) (q (q (w 0xec14b85528abf 0x9b40b081030c2a 0x9ac241426d84d6 0x130c053826c84d7) (w 0x344064826904d6 0x11d422e85e10abe 0x15ac18a83670466 0x10740678227077e)) (q (w 0xf0c2ab83c50a5a 0x33c113831507d6 0x9a60f681a88467 0x156c135c0d50ce1) (w 0x8cc2b380cf07aa 0x9b6017865a8467 0x86a20ec16101f5 0xf7c2cb445d84c2)))))) (q (q (q (q (q (w 0x26c2db44838b1a 0xa8c169864e8987 0xfee2ef83fa8a5b 0x154e05080a708bd) (w 0xa7c164802f0525 0x8941c545578532 0x157e194831c8ab7 0x15ae06a830705ed)) (q (w 0xd4a08cc1690231 0x5a60b485b784ea 0x21a327c4070a1d 0x1422338c2e302ca) (w 0x114079467387a6 0x10241e585128cf3 0x8c233dc3c50a1e 0x101428b4231833e))) (q (q (w 0x13de27b84348cff 0x1a061b082c9051d 0x13b20ffc3a903fd 0x143a344c67b0232) (w 0xf6c28b83d50342 0x13c2284c3df0a12 0x2e410782510416 0xc1417c83eb07fa)) (q (w 0x113c284850102d6 0x19ec27681190886 0x1a2208cc3bf0a26 0xe1427c81690d06) (w 0x14141e184fd06ce 0x4641df85130782 0x4661df85130cfe 0x193a0b4c39f07e9)))) (q (q (q (w 0xe8c339416b8232 0x145c08c850f07f2 0xb8c1a4411982d6 0x8cc254416b82ca) (w 0x8ce155852c8417 0xac2155c36b0c05 0x812011c29b0046 0xb7c18c429b8bb6)) (q (w 0x1682158c345068e 0x113e1ea844387be 0xd0a254c5990c75 0x5aa187c2df061e) (w 0xc05b416b860e 0x2b432c40b78016 0xf441eb855089db 0xf541eb854689e3))) (q (q (w 0x15341f1859089f3 0xcd41a344f989f2 0xe417b44fd85b6 0x36417c42f7806a) (w 0x140614382f481b3 0x141616e82d50011 0x10320c4c1190311 0x464000440d8232)) (q (w 0x104e08c84128003 0x110220bc119082d 0x4640dc44418232 0x16340b985208233) (w 0x142606d82f88373 0x143e1e883d30b49 0xd52289c21f0c49 0x8f433e41838306))))) (q (q (q (q (w 0x14b60b981a88a2f 0x192201ac03508d1 0xefc2d54469880e 0xe441fc4599880a) (w 0x11a42cc85a88723 0xbea1c8c3910b5a 0x9d42fd4469827a 0x16a6239834e8b33)) (q (w 0xd3a2d5c09b0ad9 0x15b2042c353010a 0x85a1a9c09b04ea 0x6140d845ad843a) (w 0xcc0f1819a8c07 0x56422e8261028e 0x134c22e84ba83c7 0xe8c20046258982))) (q (q (w 0x6a40eb818e8803 0x8f4102418f834a 0x101c26941d782e6 0x12941e584b68c77) (w 0xddc16f82988c93 0x196610f82188c9f 0x63a339c1630cdd 0xcc0cd418f8866)) (q (w 0x10ce0b782148067 0x11f20e1c3910385 0xe44122447d8722 0x18061c88600848b) (w 0x18c22efc3910bbd 0xe4431346318722 0x7761c881dc8c4f 0x3a004c3910011)))) (q (q (q (w 0xe44009400f8722 0x18f61c8863c8027 0xfea320c3910c81 0xe4428243fb8722) (w 0x141600484aa8723 0x98e1fe82630c61 0x1416009800f0a09 0x10aa33dc39b06a9)) (q (w 0x110233ec0090026 0x122211bc2370476 0xe5c1aa423b82aa 0x127c04e84a4872f) (w 0x11f41fa4441897e 0x12fe1c4865c893f 0x97c2ef82450b9d 0x3440c986588b9f))) (q (q (w 0x7c40fa81c28cff 0x97412b81c28d13 0x1a2e16483f884af 0xeac24f468d8526) (w 0x7fa347c3af093f 0x18bc28541ff8d12 0x19f6007867c8d13 0x70a1a3c2d3068d)) (q (w 0x3f220ac257082a 0x13ba348c0cd02b6 0x35c2b444ef8c52 0x1a041b2462981ba) (w 0x26425a468186fa 0xc441c54693899e 0x58418a80fc8717 0x6bc0e585de8d2b)))))))) (q (q (q (q (q (q (q (w 0x26425c41cb842a 0x34405a469789a6 0x13d205ac08b0006 0x13f416986998656) (w 0x1a6e0b18349068a 0x9fa34ec0a50875 0xd2a13fc15108ca 0x914103446585c6)) (q (w 0xc0c2469f8152 0x6cc0da81c90d02 0xcac19a8012830b 0xcac1d484f4836b) (w 0x72615884fd07fe 0x113a2b7c3370add 0xf5420285b102ee 0x5de1ea854d0b7e))) (q (q (w 0x5da350c3150ac9 0x18bc2d04177878a 0x5de1f181768d47 0x7fa34cc3350d31) (w 0xac40e4869904b6 0x7261c4851102b2 0x14da0ffc3ef069d 0x14f40d0825b87be)) (q (w 0x14ec1ea8539080a 0xf5429c83bf02ee 0xccc282417782ee 0xf6c2d942b18652) (w 0x436086856887b7 0x110a340c1950d01 0x176c28b46a5832a 0x1a9e0ed819c8a2f)))) (q (q (q (w 0xf54354c4050b5d 0x1540ee844e8d57 0x88c35585b109f6 0x1a920eec3d5096a) (w 0x774111821907aa 0x13e20eec3d5096a 0x188a0eec1dd05e2 0x15642d0422387aa)) (q (w 0x108c1a9859b07be 0x1a6c24c815501de 0xc6404d827f099e 0xb9407482f1052a) (w 0x13ee31a84e48633 0xf8c2a683190186 0xc661ea822302ee 0x5342acc5d901dd))) (q (q (w 0x133c0e484e50bb3 0x8fc17882e504fe 0x7262bd809b01d2 0x31c06184fb0a99) (w 0x88c0bb83190392 0xf540ee85af07aa 0x7262f0862a818f 0x12e20eec2d90779)) (q (w 0x8fc3354223880a 0x101404d83c10a1a 0xe2c2b283150446 0x88e0638177044a) (w 0x154213fc22d0d41 0x88e111840507c6 0x9fc31a83e3094d 0x19aa16cc223018e))))) (q (q (q (q (w 0xf0414a809b0a92 0x5dc06383e30c6a 0x129e188865e8633 0xc6427dc3e30a85) (w 0x129c0bb8635047e 0xb6611182d9018e 0x68418cc3df0965 0x152611180c704fe)) (q (w 0x19aa34dc14d01dd 0x26c178848304ea 0xf7c2bc4483847e 0x6840bb84830d43) (w 0x120e11283c10716 0x1a962a480c70446 0xf8c26d80c30bb1 0x1a9411f84db8136))) (q (q (w 0xb660bb82d90a92 0xff403d825104cd 0x109c20f80f30246 0x18ac192846b08ae) (w 0x8fc04d84c1091e 0x130c2fc85b480f7 0x5640ae823f00f6 0x31a03dc1490c6a)) (q (w 0xfa430344578906 0x8fc22b84da87d3 0x88c2a4807b02ee 0x153a03dc17705b2) (w 0xb6631a822387c6 0x8941e0838b0c65 0x108c2e382eb0446 0x139c061814d01de)))) (q (q (q (w 0x12dc04d83db05b2 0x31c0bb827f00f6 0xf7c1f1854a80f7 0x1a042e98184818f) (w 0xf041be8225032a 0xb660d08550830b 0x68425c43db8a96 0xccc27a4457880a)) (q (w 0xe8c22744838652 0x130e2e8848f87f2 0xdea26dc3c70b35 0xefc03d437b844a) (w 0xc541a4407b8986 0x1526061869a8987 0x17722e9c09d09a5 0x165a2ecc17304ea))) (q (q (w 0xd8a1bfc37506fe 0xc442a14363874a 0x17e62fc82048bbb 0x15c2142c28506c5) (w 0x17421b1c3a3074a 0xfea303c62f077e 0x92e23e824b0756 0x113a1a8c36b06a1)) (q (w 0x85a1d5c3bf0c0e 0x33408043fb84ae 0x5841a5447d844e 0x840354607862a) (w 0x2ae055855280d7 0xa12280c3030a01 0xdac2fd428586ee 0x17ee0ae866e8aa7)))))) (q (q (q (q (q (w 0x173a2ccc3710b31 0x9d417545cf843a 0x55402380f28c57 0x1a6e11685f48cdf) (w 0x105612b861f0829 0x12f625080990979 0x14f230fc09d0999 0x37423746a5880e)) (q (w 0x1ab600984dc8d57 0x117a357c161016d 0x5bc10c46b18786 0x4ec1c880808d67) (w 0x1dc0a340818222 0x1a0401b85068277 0x564040403786fa 0x8dc100408180ca))) (q (q (w 0xb86170829e846f 0x3c2000c001031d 0x92c19c40f182aa 0xdf62f98204831f) (w 0xe4624c80470af5 0x9960dd81bf04c9 0x25c283c5f901e5 0x68428545f3847a)) (q (w 0x1ad634182048d03 0x17ca035c06b0105 0x9a22f9c15102e6 0x7cc0e142698092) (w 0x35e06b86aa83e7 0xbe14f802f0531 0x1a7c0f7807f035d 0x57c003806502fe)))) (q (q (q (w 0xbd203fc22900b6 0x83c1fe415f8606 0x71a0d7c30507d6 0xfe417a813d0b96) (w 0xbd20f7c30507d6 0xe941af420f8602 0xbcc1db828e8d57 0xd841b28219074a)) (q (w 0xb9c1b881fe851f 0x4d417c41ff84ea 0xd141d585910abe 0x1652173c3bf0652) (w 0x4dc17c83d107fa 0xb9c1d5831d026a 0x170a09ac329068a 0x35427841378652))) (q (q (w 0xaa4234862f05f2 0xf4c2c742e7826e 0x101c2ca862f05e7 0xe96203859486cb) (w 0xd921dbc3cb0a69 0x70a173c3ab05ce 0xa441b0819702de 0xbe417a813d01ca)) (q (w 0xfd41cf83b3075e 0xaa42af8115024a 0x44c09a8343068a 0x1a3c1fc41138652) (w 0x44c1d58503074a 0x4dc09a834502ce 0xca41a182e305ce 0xd141718166822b))))) (q (q (q (q (w 0x44c09a83290686 0x4961df85908227 0xb7c08a83ab0226 0x1532089c3290686) (w 0x3d430c85b107ba 0x11a431782f901aa 0x4540898137024a 0xca41a282a90756)) (q (w 0x5540a6848a8227 0x4961d58590822b 0xee209ac275069d 0xc0c22641378592) (w 0x65e1f0848082df 0xb9e06580d308fe 0xbd2044c1f70111 0x101c237434f84e2))) (q (q (w 0xebe18a861886c3 0x9442fb43b3844e 0x160c0b986210352 0x7b4202858b0782) (w 0x15cc1b68493029e 0x185428f803b00a2 0x161427f811d0206 0x117c06684df0766)) (q (w 0x34426380ab0192 0xc541df8589047e 0x5841e28533044e 0x17dc0d440ab898e) (w 0x22208ec1ed0092 0xb8c0b2805100ce 0x9442ef811d0926 0xd9c30981730c42)))) (q (q (q (w 0x13fc2b283eb0a3e 0x8f406480d108be 0x2ac0a583c50a66 0xf042c180cd09be) (w 0x1622044c315044e 0x162c1df80ab880a 0x1abc01a40898112 0x8640f0819b0a7e)) (q (w 0x89c18a827f042e 0xf141d9808903c3 0xece1e285328113 0xe8c17181f70775) (w 0x53408e849306ea 0x13fc12885df047e 0x5cc1b88089095e 0x16242f3840109be))) (q (q (w 0x6121d9c3b30756 0xecc28f4185878a 0xa541ef8585030a 0x15920c2c2f10b06) (w 0xeac05542f1844a 0x1592055c1850b16 0xcac1574185860a 0x13f42f883450767)) (q (w 0xc5e1c2831687a3 0x1452200c4050a29 0x6640cb4493877e 0x44116822708fe) (w 0x65e18b800d000e 0x124427f86830b6d 0x10c41e1836b02e6 0x15941e086810856))))))) (q (q (q (q (q (q (w 0x8fc00680070022 0xefc1e284ab0a2a 0x44186819708b2 0x1a020cbc00d000e) (w 0x65c113847f07c2 0x65e00680070022 0x124c0cb84050a31 0x65c1ef8502832f)) (q (w 0x14641d584008333 0x65c28181990d02 0x14620cbc4a10a22 0x10061d18199880e) (w 0x11ba1d9c3350765 0x34003840707f2 0x100628584010022 0x10ae20483c90a29))) (q (q (w 0x65e0cb83d30801 0xa42200c29105fd 0x2440814491858a 0x128604d862a8927) (w 0x5cc25085db0405 0xace15983448407 0x19e222ec0e108b9 0xc9c15744a182aa)) (q (w 0xc1417a42af865e 0x131e1d585ae8957 0x137e05180ad08f5 0x13c606480d108f5) (w 0x11ea20ec0a90839 0x162a026c051009a 0xa2c35544ff8786 0x145606d86048a17)))) (q (q (q (w 0x22e045808d0255 0x193a046c31b0235 0xefc26d411b850e 0x7be1f381ee8637) (w 0x7bc28cc1af05f1 0x14ea29fc30503df 0xa0c00445b78812 0x101429e45c38c7a)) (q (w 0x179e1d5853a8bb7 0x17de2de81a10bb5 0x1982302c3e30a69 0x12ac17c829101ea) (w 0x7a403c4613862a 0x8cc309860483d3 0xc5407483eb0456 0xfb42fb80030782))) (q (q (w 0xf9c302c5bd0bb6 0x71c17a85348c27 0xc18a83f907be 0x71e1d785370c0a) (w 0x14f230ac4050b79 0xe143098615038e 0xdd412d41c78c0a 0x184e0b284648c0b)) (q (w 0xb9a31ec0f505f1 0x181429a82f90a82 0xc541f583af038e 0x18bc1f08536838f) (w 0x8ae07481c70456 0x8ac29e84050bcd 0xc5431e84a68457 0x4f4119829085cf))))) (q (q (q (q (w 0xf9e1f382f50c5e 0xfb4202853d05ce 0x71c11585350b7a 0x14120e3c3c1062a) (w 0xf9a115c2d305b6 0x16f41f682e78782 0xa542a0c5bd0bb6 0x5d427b80408bcf)) (q (w 0x5d616681e88083 0xac416383f90d49 0x185429c41e98b6e 0x152426c42b183d2) (w 0x12941f1852b04c2 0xba42358427038e 0x14e41a084a6858f 0x110416342cd83d2))) (q (q (w 0xc9c19583fd0a66 0xac429e81c7063e 0x8ae11581e90a72 0xb1e14a81a10921) (w 0xbd416382cd0a61 0x14f41158535027a 0x7a429c833f0562 0x8ae203853883d3)) (q (w 0xd12158c3730a15 0x8aa0f4c34903d2 0x79c03c422b8c2a 0xb1e1e1853883cf) (w 0x8601082bb04f1 0x104a13cc5d10749 0x11ba05dc0bb017e 0x12c215dc5690806)))) (q (q (q (w 0xeac29042cd8756 0xd0c22683b2867f 0x1a221a0c2df0606 0xc5423e434587a6) (w 0xa6c175415b82b6 0x43e08781448537 0x13c213cc3e504f1 0x57409d42eb81aa)) (q (w 0xdce19b86728277 0x46a167c303059d 0x55c20a411b8606 0xece20284b6874b) (w 0x104e25b809b0a75 0x180220ac4070971 0x196c23f44278bd6 0xb4c254447d84e2))) (q (q (w 0x36c200449185b6 0xcac334400b8016 0x89c1d781e08803 0x1296159834883c3) (w 0x108a26cc2e30c95 0x13de13a84f18b56 0x168a285c3c30b11 0xbd4143852b87c2)) (q (w 0xa2c2954533860a 0x14ac0d082908a57 0x14cc2558305027a 0x12ae322844a8523) (w 0xc140f782910a9d 0xa46182851883df 0x16ca295c3df0b25 0x14ae29581ef07b2)))))) (q (q (q (q (q (w 0x164a2dbc3110ab5 0x17461e1858900f6 0x174429985b70a9d 0x7bc1ee85b28b6f) (w 0x1744178854e8ba3 0xdc11142f1860a 0x168c2db82f10b26 0xde34285270a56)) (q (w 0x149c1e1807b0b11 0x14b201bc0370b26 0x63410a42f186e2 0x11242a782510872) (w 0x13140eb83e3088e 0x134424d809d03da 0x6360a4816102ca 0xfe41f583b10985))) (q (q (w 0x16741b3818d062a 0xdc1e083eb081e 0x7bc2c983150b7a 0x88a1d8c3c30b12) (w 0x7bc2c983b1044e 0xec61f185928447 0x1672223c3750b45 0x162401b83c10bb2)) (q (w 0x13162e5857d0786 0x13142ce818d0c15 0x164c2de83c1081e 0xf0c2c480370cae) (w 0x14ae18a83eb06ce 0x164c1ef83af0b45 0x18cc15584468a5b 0xf04207854f0b3a)))) (q (q (q (w 0xec295852d01aa 0xfac1e18589006e 0x111a155c5cb062a 0x67c1ad854f07c2) (w 0xd6e18a83eb006e 0x13142ce818d0925 0x164c2de83c1081e 0x16241b382ab06b6)) (q (w 0xc5401b83c307d6 0x89c1ee854e831b 0x63611185b3031a 0x88e14c82b70c99) (w 0x1672155c5330761 0x15f41e085bd0406 0x12dc1e185890556 0x16f2155c037031a))) (q (q (w 0x12dc01b857d0406 0xf04285859d031a 0x5642f282e886b7 0x17cc21184d10b8e) (w 0xb7c01b80450942 0x16741e284130a76 0xf0c2c483110782 0x1160c684b706b6)) (q (w 0x11424d815d094d 0xf642d1404586b6 0x7c236415d850e 0xe9c2d9815d056a) (w 0x153c18882df03de 0x5761ad83850556 0x5742c980c307d1 0x104c02284e7029a))))) (q (q (q (q (w 0xf0c16f83c50b12 0xd6c188818d096e 0x444195831c808b 0x3541eb854e8223) (w 0x16ba0aec3d50b26 0x164a0c6c04507aa 0xc1c0ae818d05f2 0x16ba0aec18d0b26)) (q (w 0xbe20aec15d078a 0x5442b141ef8196 0xf1420485908557 0xeda15ac2030a6a) (w 0xad615a85930406 0x74e0e982bf071d 0xafe18285e70c31 0x7ca0d6c1ad097d))) (q (q (w 0x185429e41f383ee 0x96e2fb825a863b 0x18021adc1590c1d 0x5b429e42c98592) (w 0xd0c19585050c2a 0xec612d8535060a 0xf9415482c70675 0xc141a185bd07da)) (q (w 0xb1e1d8825b0a6a 0x4f429882bf05f5 0x4f612d8535060a 0xe1411781af0bb5) (w 0x71c2de813d0b96 0x12fa0d7c25b0a6a 0x9940b3838f03f2 0x14f41fe83e70272)))) (q (q (q (w 0x6141e08225080a 0xec434282c7035e 0x71c2de83ed03d2 0x6be12d8535060a) (w 0xadc15e81ad0719 0x6bc1828343035b 0x96c29a8185070e 0x14d418281850a82)) (q (w 0xa8c09e41e984b6 0x14fc18e41af835e 0x7a40d785cb045e 0x6be12d8535038e) (w 0x6bc16f82d30279 0xaa40d082fa827b 0x71e034860c835f 0x7a6317822b0a79))) (q (q (w 0x14e40f483d30a6d 0x840ea413d827a 0x8f42e082008043 0xf2c09e41d5813a) (w 0x8ae15a858083d3 0x55c0a281270ca1 0xaf41c7412780ea 0xddc143801e828b)) (q (w 0xb3c107833a803f 0x55e15182a90506 0x1652107c3d505e5 0xf54264425b87aa) (w 0xad61c0865c8507 0x15ca15fc4050b15 0xb741a540ab8156 0xb3e0fe822e858f))))))))) (q (q (q (q (q (q (q (q (w 0x15d216ec3c50279 0x163416685810406 0xefc02242cd867e 0xc9404c82aa85e7) (w 0x236046812a85f7 0x160218ec4050089 0xd6c00440ab8156 0xa1400f80e70222)) (q (w 0xc00282df0622 0xcd41958008803f 0x27430b820481cf 0x27619281730486) (w 0xb64142c40505e5 0x18642e5828e85b3 0x6842948225032a 0xb64142828f86ea))) (q (q (w 0x15fc10184b8867f 0x134a1d8c59f06b7 0x81400f844b0392 0x26c101823f0afe) (w 0x162c11382110972 0x4f40b983c30342 0x172c1ad401f878a 0x167c2c5801f075e)) (q (w 0xcfc1df81a1008a 0xa1416c83c5027a 0x152200fc3c30782 0x26c11f81c98bf2) (w 0x5cc2ca84b909d2 0x162c28a85ef01ae 0xa3c0d080450b3e 0x7c1e183c1077e)))) (q (q (q (w 0x14a200fc3c5027a 0x7c1ed40d78762 0xb3200fc28506ae 0x35a166c13d0756) (w 0x2ac0d0837b050a 0x7c0f08619060a 0xf1409e85cb0786 0x101406b433f8782)) (q (w 0xf040d080d686b7 0x11420283c5027a 0x7841e080ab059a 0x8941e283c3003e) (w 0x52423242cd867e 0xba4079849d063e 0x10442f0803b0942 0x814139844b053e))) (q (q (w 0x5cc04d823f0536 0xa14147859f0b16 0xefc18880450342 0xf0c1e082cd05be) (w 0xa3e1ba83c5027a 0x1142e4835b057d 0xa3c1828291077e 0xf0c00f81e10782)) (q (w 0x8941ba83c5027a 0x115c022428f867e 0x7c0f0828f077e 0x7e16c83c50786) (w 0xa3e16d83350c0d 0x7e2ca83e3003d 0x15c214dc3c10b3d 0x5843438611051e))))) (q (q (q (q (w 0x274269801f061a 0x15fc1a6827501ae 0x35e230829b033e 0xc94232816309a5) (w 0x19bc177849d063e 0xd4c22584230bc2 0xdc04d823f0b6a 0x167c28684b9077e)) (q (w 0x14a41e0827f060a 0xb742bf801f01ae 0x101427f801f0a02 0x130a00fc2f30342) (w 0x9c201bc3150566 0x163206bc0e7036a 0x58c16341a18456 0x6861e081a0836b))) (q (q (w 0xbb417c82730aad 0x19740a282650272 0xc7c128826703d6 0xd0c1fe83f90292) (w 0xfb4112801f094e 0xf041e2813d047e 0xb9a0a2c31105be 0x11440a28575060a)) (q (w 0x16d422585d50bc2 0x26c1f183ed047e 0x16120a2c3c5027a 0xefc022814507c2) (w 0x180a0a2c3c3003e 0x994002805d03f2 0x4e407283a102ce 0xbe433683fd01ae)))) (q (q (q (w 0x35e17a86610512 0x6b413e80030d19 0xfe41a185570446 0xefc11980d705be) (w 0x177427980d78782 0x1a6c00f81450a86 0x39611283c50786 0xc4c0cb80d70959)) (q (w 0x7c1f2822501ca 0x35e1e283c30d36 0xe2c2b9807b0ae9 0x1ee1e180d7030a) (w 0x35e17a868b08d1 0x154203dc38700f5 0xe3c32e40e58ab6 0x18042dd81df0376))) (q (q (w 0xc7209cc2df0c9a 0x15fc18285750756 0x6162b2814580f6 0x6160c2822509f5) (w 0x11a415182d30591 0x15d41c383bf05ea 0xd340a2801f030a 0xd240b0833a828b)) (q (w 0x61615482a30686 0x5160a283c10aed 0x1ec00f83e10b49 0x514188807b01ca) (w 0x8ea03dc3bf063a 0xf7c29140e582a2 0xcd40da4145803e 0x60e0e68182835b)))))) (q (q (q (q (q (w 0x35a0dac1f30031 0x1820efc01f060a 0x4f200cc0870032 0x5142904061879e) (w 0x7c18b80d7010f 0xdc33e41f3862a 0x148406985f1035e 0xc540f980f5028a)) (q (w 0xc540f980f50cbe 0x30c0a683e8806f 0xa4431a852109ae 0x147c09e822f0136) (w 0xf0c1c282df078a 0x21a061c4a30b96 0x101429480c303be 0x30e18283bf0a4e))) (q (q (w 0x1014294803705f1 0xd6404383050186 0x21e16d85e2806f 0x148a061c0370ca9) (w 0x14a41fc83a307a6 0xde01b85250186 0x11a2054c0a90279 0x92409e40c38552)) (q (w 0x3d60bc813c81a7 0x4f20a2c1810279 0x2c409e41798442 0x606103813c8163) (w 0x4f2059c0b30279 0x28c09e40a5814a 0x2b6056813c8147 0x4f20d7c3cd0279)))) (q (q (q (w 0x5fc09e41f38452 0x81e10e813c82ff 0x93210ec21f0279 0x16fc09e421f83fa) (w 0x8a6122813c8443 0x4f200ec01d0279 0x23c09e422b8bd2 0x8be276813c811f)) (q (w 0x4f205bc1fd016d 0x16b409e42338a26 0x91632c813c8477 0x4f2124c1fd0881) (w 0x173c09e424d8d3a 0xa6e34f813c851f 0x4f203fc07f0279 0x19fc09e429f883a))) (q (q (w 0x7860fe81e08567 0x4f20aec15d0279 0xc1c061413d89be 0x5060a081e683fb) (w 0x1ab205bc0b70055 0x190a0f3c00f0012 0x41c20642bf8606 0x18e42bd42c7885e)) (q (w 0xb3619586728593 0xb660cb847d0909 0xcbc193816f0025 0x66428842e7861e) (w 0x24138815e8333 0xb9c0b7800f055e 0x57e1878327065e 0x170a138c30305f1))))) (q (q (q (q (w 0x13f2157c3290666 0x7cc0c042e782b2 0xeac0c642e9815a 0xa0e14184ce831b) (w 0x62046c08d025d 0x120c1a5401985c6 0xefc2c942ed8be2 0x27613a809c85e7)) (q (w 0xb742ba83c30b02 0x13241df85930b96 0x148418a810302c2 0xf842a3430f84fe) (w 0xc3c18ec2270627 0x1632187c01f0b1e 0x15d2187c30f0782 0x11cc11385990b96))) (q (q (w 0x75c1f084490a8e 0x13242c083c10b1a 0x24405380af027a 0x163c13f8521061e) (w 0x1652053c003003e 0x47412882550c42 0x13840dc823f029e 0xefc34882dd0b26)) (q (w 0x6c00183150a06 0xf04002804d092a 0x148402b857506da 0x7c2c780a700aa) (w 0xc7400f858f0626 0x782001c01f0b1e 0xf842a382eb0786 0x1644001801f0b1e)))) (q (q (q (w 0xd94001c59105ba 0x6e04d866e800b 0x13603280b3025d 0x63202bc30508d1) (w 0xaa402b40a7880a 0x170c17a4057803e 0xcdc24f83f8815f 0x4be19985d6823b)) (q (w 0x18aa0dcc3650b21 0x26604c84750bc2 0x4d20f0c0030961 0x314206413586d2) (w 0x26c2ac40bd817a 0x9e0138296818b 0x12620dbc1b7006d 0xc340f7427f845e))) (q (q (w 0x5cc1be82f083df 0xaa61cd83b8852f 0x189a0d9c1b3006d 0x432178c0d5043a) (w 0x4360a3814300e2 0x50e0a6863509c1 0xf8427c801f0b1d 0x644114430f8412)) (q (w 0xc4e1038433042a 0xc76259822b09c5 0x12d2193c2dd09c9 0x1924204832f85ba) (w 0x1a4045808c8677 0x1872045c1bf01a6 0x5dc264808d81aa 0x23427041bf843a))))))) (q (q (q (q (q (q (w 0xa6c0df814b02ee 0x8740a481bb01ea 0xf7c270408d80b6 0xbc40a5831d02ef) (w 0xcec0cb822b011a 0xa6e16e8282837f 0x6ac338407f80fe 0x1fc02d82a703f2)) (q (w 0x189c10a80c9037e 0x65c04685df05e2 0xcec159821d0456 0x84c189828280b7) (w 0x3ec16e81cb01aa 0x2b40bf805505d2 0x137202ac21d0292 0xa6a03fc48d029e))) (q (q (w 0x3f4183823b051e 0x15403f80c90146 0xacc10e822b0292 0x54c0a5848a80ab) (w 0x8ac0cb805b00aa 0xf5427240558676 0xc5403fc4e100b7 0x66c01c80350ad6)) (q (w 0x8741158233048a 0x8bc18a805a811b 0x34406484e109ba 0x52c245808d01aa) (w 0x874115814902a6 0x5da0d5c0550676 0x8ac18e808d01aa 0x5de13f8568811b)))) (q (q (q (w 0xf5424a822f08f5 0x35410e82dd02ee 0x120dfc0c901a2 0x83a0e5c33b01aa) (w 0xc540e5844301aa 0x154046814f037e 0xa0a046c33b0292 0x3ec054856b062a)) (q (w 0x66c0168039006a 0x6ac0468233048a 0x52419d821d00aa 0x8ec03a803280ab) (w 0x12ec3128261028e 0xfdc0a4820901ca 0xce02a8151029a 0x66c12f81e507fd))) (q (q (w 0x71c16582fe811b 0x79c16a83d509c2 0x1394339832b066a 0x86410d81790bbe) (w 0x135408a8149011a 0x1540a6803303c6 0xb54039860c811b 0x1a41958335001e)) (q (w 0x78c26a85df0ce6 0x78c08a808d07fa 0xcc02a814d0292 0x51405284dc80e7) (w 0x864313828f0326 0x81c11d85c50d66 0x1540a6803300e6 0x138416e805a8067))))) (q (q (q (q (w 0x19cc33b80e680b7 0x1374059808b0bbe 0x135402d80db01c6 0x5340198635022a) (w 0x12ea019c14900aa 0x5340a880330c6a 0x1372019c62f00aa 0x2b405180150296)) (q (w 0x16e1ea84e080ab 0xc1c141814b00fd 0x1442454073862a 0x1fe25d84dd02a6) (w 0x53c00a80510911 0x40c064807f0296 0xae0a480fd0056 0x15405a80350431))) (q (q (w 0x524039802b0162 0xf5424c402b843a 0xb410c4035892a 0x87401580cd005b) (w 0x161ea800480ab 0x1ce2d881250d51 0x16e402a815b000a 0x4f2002c02b0066)) (q (w 0x28c183856907aa 0x3ec080815b015a 0x13d202ac0cd043a 0xab416e813d07aa) (w 0x3e415282a705b2 0x65c10480ad0146 0xc1c13c407f81d2 0x1a4418a830700e6)))) (q (q (q (w 0xac002805500fe 0x1610e80330292 0x1a44183803304f1 0xae00280a9043a) (w 0xb42b4814507f5 0x1a5414f843b0056 0x3a40cb821d019a 0x96a015c0050152)) (q (w 0x3f418386230806 0x87401981490d2a 0x140f4815d0152 0x13940a78176805b) (w 0xf5417540558292 0xd40a7805a80e7 0xb7402a807300a2 0x35406880c901ee))) (q (q (w 0xae015821d005a 0xb60f480330a39 0xac08183150c46 0x140f480a902ba) (w 0x1610e80330292 0x13a2015c0330829 0x2040954035880e 0x136200ec065003a)) (q (w 0x62028c07500ca 0x76c02886290b96 0x85403a80dd0322 0x2cc00e401984ba) (w 0x7416e8628803b 0x6600c84ef0452 0xcbc016814d064d 0x140a4802d0032)))))) (q (q (q (q (q (w 0x13940a684b48033 0xb4002832e803b 0x55416e849880a3 0xb400c805580a2) (w 0x15601680548033 0x144403881c70749 0x9342b4405b85c6 0x16c10b8257028a)) (q (w 0x53416e84e50a22 0xb400c805500a2 0x54425a40198292 0x54431d402d899e) (w 0x105400c80558066 0xb202dc0050066 0x1400c805b05ba 0x5e402a802c8033))) (q (q (w 0xb401580050032 0xae002801902f2 0x4341d280d30099 0x4b202ac13b0d32) (w 0x71c16b813f0d32 0x95c114806903ee 0x15202dc2e304ba 0x13602d804d0c52)) (q (w 0x15617181270451 0x1dc314810f0369 0x13417186990276 0x147424c805b00aa) (w 0x640bc80330292 0x7a402881550056 0x640bc80330332 0x1440a680348057)))) (q (q (q (w 0x640bc802b003a 0x9ea002c033000a 0x11ba00cc3c10786 0xc7c331402b880a) (w 0xd0c0a484bd0172 0x9cc330834104e2 0x65c07482df0606 0xce137815f08be)) (q (w 0x9ba01ac3c10575 0x1361e08569068a 0x1341e3803508d9 0x642158568806b) (w 0xcc01a827b04de 0x10241e185108033 0x6423d83ab08da 0x1f414e403384de))) (q (q (w 0xef4149834b03f6 0xa8c15b82b900f6 0xa5416f8311070a 0x7c01a827b04fa) (w 0x11ec01983d50a22 0x9bc0e081bd0032 0xce1a283608033 0xce01983bf0a21)) (q (w 0x11b201ac3d30ad1 0xe2401b40338066 0x18bc1e98480809b 0xefc27a405186c2) (w 0xa9423682ad00a2 0xc3a02ac033054e 0xc40a0405b87c6 0xce00880328063))))) (q (q (q (q (w 0x19610485ed0c4d 0xfac034c22d006d 0x1ce1c3803680e3 0xda03ac1f5006d) (w 0x3d401b407782f6 0x1f61c1803680f7 0xda03fc379006d 0x7e401b4081844a)) (q (w 0x2360f880368117 0xda02ec05d006d 0x5fc01b405f80be 0x2c610380368153) (w 0xda05ac191006d 0x5f401b40c9832a 0x16602c8036819b 0xda068c193006d))) (q (q (w 0x6c401b40d383e6 0x36e0cf819a806f 0x15a206ec19f059d 0xf042b440e580a2) (w 0x1cc2fa40e780a2 0xc542b4406980d2 0xf7c24040f580a2 0x1442b480f7803e)) (q (w 0xc1f0847c81f3 0x65c24080f501f2 0x3a40288569003e 0xe14148802a8007) (w 0x11fc01a845900aa 0xc242820307c2 0xd607384308057 0x46c22c402b8056)))) (q (q (q (w 0xac24080190406 0x6601a8003090a 0x1204064807f0c7d 0x11bc1eb83d308fe) (w 0x6600c80550806 0x199c0a483d10029 0x104405c834f018a 0x8fc2ff844b0d0a)) (q (w 0x121404d8055060a 0x1ac400c85690006 0x11ea00ac0e50007 0x11ea00cc01501ee) (w 0x15a200ac01507aa 0x15a416e80150032 0xb7c15f401580a2 0x133c349810a8033))) (q (q (w 0x1d404681c28057 0xfc01381a4806b 0xa72013c45b086a 0x111201fc05f009a) (w 0x13d2028c32504ea 0xef42d7839d0abe 0xc142974055880a 0x9b40508014818b)) (q (w 0x11e406a810101fa 0x1c603980708143 0x6ca064c2f70339 0x4da072c1b70d4e) (w 0x3401940e7858a 0x1dc01b4033800e 0x3d602681dc80ef 0x2400780130029)))))))) (q (q (q (q (q (q (q (w 0x3e19983290013 0x4e1e983d70a95 0xb0207bc3d30b09 0x9cc13a84a90922) (w 0x8d40e8855f0cd6 0x4741fa8249022e 0x18d412c800b073e 0xf1c1fe80130c82)) (q (w 0xcc234830703d2 0x3c336862f07da 0x4e1d5836502da 0x3dc00983d30af1) (w 0x5b4317800f0cda 0x15c2009c3ab06ca 0xd941838113010e 0x16a2019c4070756))) (q (q (w 0x18ac1de84670726 0x19bc24e82e30116 0x101c04d85ab0846 0xc1c297803281ef) (w 0x1fc0f480f70972 0xce1d58365080e 0x5840f485d3052d 0x4bc16d82350696)) (q (w 0x12742b8804903da 0xd9418386130226 0x7a207bc4070756 0x3dc07cc4b90406) (w 0x3e207bc4070afe 0x3dc1698343060e 0x15fc1d583650066 0x1fc1af4033880e)))) (q (q (q (w 0xc1c17a40f78516 0x12c15540f98516 0x3dc07c84b90d2e 0xca400784d306c6) (w 0xcc18f8333066e 0x15fc286836f0a1e 0x101c2cf83ab06ca 0xed404683ac801f)) (q (w 0x143a019c04d01ea 0x21c326408d8026 0xb7c0468377050e 0x162c1e3800f0606) (w 0xeac1b284070026 0x4e0b48640801f 0xef2007c3c9001d 0x23603e839b00ea))) (q (q (w 0x3c20483d30b45 0x3ee169818481ef 0x3c28e862f01ed 0x3de1f78134801f) (w 0xea41dd82a905a1 0xb4c00440fd85a6 0x7340e781b68203 0x34407182188217)) (q (w 0x21c00440d18162 0x584252800881c7 0x3ee18381fd01f6 0x52086c3a90771) (w 0x1e0088007001a 0x92c004832d0025 0x2ba006c16d031e 0xc0c00383350656))))) (q (q (q (q (w 0xe407240118cda 0x44c07140138366 0xe6c15a403982da 0x13f407e8008815f) (w 0x7dc0088163059a 0x37e06f828c81c7 0xc040af862f01ad 0x3f603e839881cb)) (q (w 0x43e2bf85990b3d 0x9cc0b8807d072d 0xd4c2b682050b36 0xd5208ac5d50136) (w 0x1d41cd80cd0042 0x5cc35a85528043 0x15ec101831a819b 0xc3411380a0822f))) (q (q (w 0x15e33680568143 0x31402b86750011 0x1c202bc31f060a 0xf2435440c5861a) (w 0x11a208dc0570b0e 0x4762d8852f0c5e 0xc040af831f0236 0x114208dc0570b0e)) (q (w 0xb0413382730b56 0xbb424c812903da 0xe7416d81ad046a 0x7427a82550672) (w 0x15bc089852f09ca 0xd1c0044125896a 0x136a093c15905ce 0xc0c08b41298406)))) (q (q (q (w 0x6a08bc4b5024a 0x166c2bd83530846 0x126401a80fd01ea 0xe7416d81ad048e) (w 0x44c29784f50672 0xdcc24c4035800e 0x13c407ac4b50036 0x15ec1e3859b04ea)) (q (w 0x12d408b80350606 0x1aa402b811b063e 0x444093403580ae 0x99a08bc31f01fb) (w 0xf1c2d7823f0c5a 0x115410181ed0b36 0x19cc24c801b0822 0x19ea092c0110af6))) (q (q (w 0x166c0b8827300fa 0x8fc1a985070b56 0x153400686410b5e 0x49431785a107c2) (w 0x12641c8801b0846 0x26c00886730af6 0x45c00e8007096a 0xc7c08d80350b62)) (q (w 0xc1c334400d80ae 0x16ba006c31f001a 0x15ec192820309b6 0x12d418083030b0e) (w 0xd602b800d099e 0x21c089852f0011 0x57c202811c810f 0x21c2d783250b0e)))))) (q (q (q (q (q (w 0x3426780350227 0x133a01ac31f00ae 0x15c089c00d0226 0x18c08f4117863e) (w 0x1b40ec8083046e 0x1682036c23d0266 0x41402a807f07b2 0x95419e826700da)) (q (w 0xb8c01d842d08a2 0x105c00d84990116 0x10fc161803d0346 0x199c07980430176) (w 0x8f42d781150846 0x102c2d38567012e 0x17ec27280bb090e 0x6c07984990086))) (q (q (w 0x16bc08a84230cce 0x15ec1908323064a 0x45c18083030b0e 0xb411e8567006a) (w 0x3426784b5012e 0x21a006c31f00ae 0x18bc0614035860e 0x14bc16f82db0012)) (q (w 0xc1c08940558686 0x3618f8057001a 0x1da02bc4f701e5 0x4a42c3406d80b2) (w 0x12ac10040778792 0x8a2043c243012e 0x1c31840bb800e 0x3ce00382628187)))) (q (q (q (w 0xaba082c0070c81 0x1c2e64113800e 0x6dc012838c800f 0x96026801500b2) (w 0x39620280e50b61 0x168408ac3e10a99 0x16c43178105022f 0x87c0728021080a)) (q (w 0x8603e83c70b5e 0x12d42bd85170ab9 0x10a407285ae8237 0x842cd811b0b0e) (w 0x188a010c00d099e 0x396180833100aa 0x22c1dd83a90d31 0x6c24c82e30ce6))) (q (q (w 0x106420284230b62 0x16bc07285870136 0x12d4006807d078e 0x3d203ec0210af6) (w 0x161c04d82750ac2 0x3d625a800d0792 0x111434c83930219 0xb8c339808b06d2)) (q (w 0x6c31784990b42 0xd4c20284230b62 0x3942c3809b04ea 0x1f42cd80f50b5e) (w 0x15ec25a800d0042 0x161c30482c88037 0x186c05c80868043 0x25c01083c90b5e))))) (q (q (q (q (w 0x12c00684cf005a 0x1f625a857b0036 0x6c2bd80770969 0x2415880e280ef) (w 0x44432980c30932 0x52400e815509fa 0x1014010859b0b62 0x3942c3809b0406)) (q (w 0x6c03e80770b5e 0x6e25a800d0af6 0xf1c33681130445 0xc0c0af82df009a) (w 0x41408a401d8036 0x168420285b1011a 0x7416f85af0a02 0x7435440218036))) (q (q (w 0x16c43178116803b 0x8440364077803a 0x1d400a802504e2 0xa2403b81050a12) (w 0x742d880550446 0xc0c16f804d0042 0x19b200ec01b02be 0x8600d816f0906)) (q (w 0xf842d040258d52 0x1f600d850100ef 0x2bc00a82770305 0x153408283a70a12) (w 0x6c181838100fa 0x20a03ec0250b62 0x1e401d808783ee 0x2e407080eb02ce)))) (q (q (q (w 0x48c0dd806305f2 0x104420d8105074e 0x75c1f0844b0a9a 0x1f431b859b0b42) (w 0x942d8866102ae 0xb411e82df0042 0x26c181800d099e 0x12d400d815f0b0e)) (q (w 0x6e00d8011003a 0x6c03b826b0a99 0xd407c8482803b 0x6e354801d0036) (w 0x7400d862f0b61 0x7604485448037 0x11aa010c05d05c1 0x26c28682ef0a36))) (q (q (w 0xefc02284050b16 0x12e2012c3c10786 0x3400d8025050a 0xca006c01b03be) (w 0xd0c09c82bd02de 0x7c1e182df0782 0x961848385077e 0xe4c0d481eb0cb9)) (q (w 0x11cc1c683510076 0x33422482730872 0x5cc1b5809b040a 0x10142d2859f0b16) (w 0x11411f815f0782 0xe141df801f004a 0x9600d800d0612 0xefc01283b30971))))))) (q (q (q (q (q (q (w 0x1d403640258036 0x36406480dd0006 0x3cc17e86530a32 0xc241c283eb003e) (w 0x22c03580208067 0x374018826500ba 0xa4417c83fd02ce 0xfac00882df0cc2)) (q (w 0xcc184844d070a 0x3600d800d004a 0x28405b84790005 0x15440b280d5044e) (w 0x10f413483e1093a 0x43c2cf847702e6 0x15fc2c5836d0782 0x3141e182850b4a))) (q (q (w 0xe0f7830d003e 0x3ec022809d0999 0x15e42c285970072 0x1c400f83c10786) (w 0x9440ea4025861a 0xff4265815303da 0x160c0b580fb092e 0xc341e080710786)) (q (w 0x1302018c3bf003e 0x742a1809d01f6 0xefc022803107c2 0x1c433283c3004a) (w 0xe186801f0006 0xc18b863d0cc1 0xe00d800d061a 0x3600184c70b21)))) (q (q (q (w 0x6e00183df0b21 0x101400d86a30b61 0x8341fe400d801a 0x19740e7810b006e) (w 0x6e082804d00ea 0x32010c04d0041 0x7425740258786 0x3420282f2803b)) (q (w 0xf0c2c040318006 0x163a019c003001a 0x34001801f07c2 0x19408583bc806b) (w 0x125405c82e30116 0x108c01d804701de 0x16340a1835300ae 0xd42a380810782))) (q (q (w 0x1cc04d80310b2a 0xc600680030066 0x172c040805b0a8d 0xc00680310aea) (w 0xcc17281a10063 0x165201ac003001a 0x101414c802f0d1a 0xf042c680cd04e6)) (q (w 0x15d41c2831105be 0x26c018823f006a 0xc2c782f30066 0x31a017c00d003e) (w 0xc6006802f003e 0xf041e183110155 0xc018808107d6 0xba019c00d00e6))))) (q (q (q (q (w 0xf7c2d24035814e 0x165c27b8548806f 0x18d41ef809b09c6 0x172c350801f006e) (w 0xbc019801f006a 0x3401880810782 0xd6142800c8067 0x3400f83c30b09)) (q (w 0xc201cc02f07be 0x7c01b40318c6a 0xc40178035001a 0x7240b985968063) (w 0xf7c00f84e30782 0x63404d823f0062 0x34019802f0072 0xbc1ef81e0805f))) (q (q (w 0x5b400440318006 0xbc1f181e08013 0xf8c00e40338006 0xbc0f0800d004a) (w 0x1a418c401d8006 0xc01781e1003e 0xc42594025801a 0xd6017800d003e)) (q (w 0x10d4081803b0001 0x187c275802702c2 0x5cc0488095013e 0xd9c1bf85d904ea) (w 0x7c2a5822707d6 0x63411f80250416 0xc5401981e1003a 0xc017800d006a)))) (q (q (q (w 0xc01781e107be 0x89c019854a8003 0x400f8579062e 0x3c0188035001a) (w 0xe05a82148003 0x62006c2db0201 0xb7200cc07f00be 0x40d7401d8002)) (q (w 0x960008060803f 0x9e02780530029 0x512017c00f0b0d 0x40c040318002) (w 0xd600080a28067 0x7a201bc0010159 0x411040398002 0x11600080ba8077))) (q (q (w 0x212023c001011d 0x4052404f8002 0x15e00080b280a7 0x2a202dc00101a5) (w 0x400240618002 0x18e00080b0800b 0x342034c00100f5 0x3c2d840018002)) (q (w 0x15e02b801480d7 0xd401b80070045 0xc2c026805f01fe 0x18400a4023803e) (w 0xde0298056806b 0xd2029c00f0b35 0x8c14480130196 0xb7c01f804d00be)))))) (q (q (q (q (q (w 0x6402d830702be 0x3c202803a8027 0xc9413a85628033 0x133c07485870d26) (w 0xc9413a80ec8047 0x133c07485870d26 0xfe00f8052806b 0x35a01dc00f0075)) (q (w 0x12d42c883070026 0x641ab800f0b62 0x14e0af85908027 0x15e00780110b21) (w 0xef40ba81d30105 0x174010808b084e 0x7c16f804d02ce 0x1d40ce806c8043))) (q (q (w 0x3640798653000e 0x88c33082890042 0xc0c02682df00aa 0xd5c0298057003e) (w 0x4c074803b07da 0x6400785910b62 0x11c407b85fc800f 0x30413a80f10846)) (q (w 0xea413285548043 0x19cc27e869907fa 0x12640b182e30116 0xfb401f81310042) (w 0x15ec009803b0a9a 0x16c4012802f000e 0x8600c801f001e 0x139408882e70011)))) (q (q (q (w 0x6400785b10042 0x13c05e842e8013 0x26419280430cc6 0x133c01680230d26) (w 0x9401782750012 0x1534003857b06d2 0x33c00980e9001e 0xd5c227803f0076)) (q (w 0x18c12f8002800f 0x1c13584b48007 0xd740324009801e 0x16c4031806900c2) (w 0x11401940138032 0x39c0054021806e 0x1441c982ff00ea 0x194138857b06d2))) (q (q (w 0x1a4c2cd835d002a 0x84267800901d2 0x16bc03180010026 0xbc00181b90072) (w 0x1c00785b1004a 0x2e00f801906ae 0x16c400580590035 0x6e00c8007001e)) (q (w 0xa0405f803d0051 0x464150840d00de 0x41c084842f084a 0x11cc0158121009e) (w 0x118c2338395083e 0x9d42ae805108d6 0x71400d857b06d2 0x1410c8065030e))))) (q (q (q (w 0x13942cd85670b4e 0x2407486930c8e 0x8426783250482 0x16bc03180010026) (w 0xbc00181b90072 0x1c00785b1004a 0x7c00c800b002e 0x484163804e8053)) (q (w 0x119c01e841f08e6 0x9d42ae803508d6 0x2e400d857b06d2 0xc9400580170052) (w 0x8426786930482 0x16bc00480e90026 0x191c00084e50072 0x159c00280630372))) (w 0x16c4012802f0006 0x64007859b000e 0x16c435183df003e 0x600e8019001e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,40),(2,1499169),(6,1786065),(7,121),(8,14430052509),(10,9798992004),(12,127),(14,249),(15,229),(17,41210368126443441830722980003178553352),(18,213),(19,110510717673609),(23,16644735060),(24,101166680875141),(28,253),(29,124),(32,32644834507252272698957829),(35,118208171581587),(53,17047683198),(67,7674624737122832187528),(109,1035923583015108649),(111,118211392823431),(113,631424381922830690151956619305),(121,17114169503),(126,14765252765),(130,17114259628),(139,136354878374008),(171,1135025317490532508),(181,14429659281),(196,2150190453584585897409895756611588),(220,16644751446),(255,107606942294677603507314729),(280,1116994424628510761),(295,89464347903039054343880729),(309,14429905049),(381,4612068861781056102408),(467,972895730502393991),(512,120411020042393),(528,2029313002488157380616),(539,3449129),(558,1148536114761744543),(568,3416421),(583,17114792023),(640,15503909065),(644,118761685704851),(689,27808430103891370167140360),(732,14429708441),(739,3416405),(766,229254349103172),(791,2089191),(795,140203236450505),(816,14430052512),(844,1117014217448464504),(849,140204376522854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0xe012801d005d 0x21a003c01900d5 0x59c03c8067004e 0x6ec33080db08ba) (w 0x1404008810502ae 0x5413582df0072 0xc0c00383a70a12 0x341a440098002)) (q (w 0x2e18381610802 0x3c0048637022d 0x62c3514009800e 0x114c21b81a7001b) (w 0x166c1b8825304ce 0x242bd80490a9a 0x5ac24c815303da 0x3c00584cf0482))) (q (q (w 0x7c00080070076 0x2c2dc84e48017 0x34210400b801e 0x4025800f029a) (w 0x1a6406f8014801b 0x3cc02380fd0062 0xbec267800d09ca 0x2c25a82310096)) (q (w 0x242bd82750a9a 0x1c01d800f0b36 0x2e00f80010006 0x24c21a8189049d) (w 0xfc42b185fd0082 0xdc413a83f30472 0x3600180010096 0x11442e3847103fd)))) (q (q (w 0x12640f6800d04ce 0x159c2d385a101c6 0x166c0258023038a 0x4001803b001e) (w 0x944317801f004a 0x9ac08284b507fa 0x242bd800b000a 0x6e2000c007001e)) (w 0x740038001091e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h41 h44 h59 h64 h111 h112 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R u1 Z18 1) u5 5)⟩,⟨Z401,Z1771,Z3868,Z401⟩,⟨Z616,(R u112 Z2250 112),Z3997,Z616⟩,⟨Z926,(R u120 Z2685 120),Z4114,Z926⟩⟩,⟨⟨(R u65 Z68 65),Z1424,Z3432,(R u65 Z68 65)⟩,⟨Z486,(R u37 (R Z1888 u5 5) 37),Z3921,Z486⟩,⟨Z694,Z2336,Z4024,Z694⟩,⟨(R Z1010 u28 28),Z2804,Z4151,(R Z1010 u28 28)⟩⟩,⟨⟨Z155,(R u32 Z1516 32),Z3524,Z155⟩,⟨Z518,Z1957,Z3945,Z518⟩,⟨Z767,(R u112 Z2476 112),Z4052,Z767⟩,⟨(R u85 Z1065 85),(R u122 (R u121 Z2974 121) 122),(R u85 Z1065 85),(R u85 Z1065 85)⟩⟩,⟨⟨Z191,Z1598,Z3665,Z191⟩,⟨Z557,(R u112 Z2055 112),Z3971,Z557⟩,⟨(R u112 Z816 112),(R (R Z2642 u113 113) u123 123),Z4088,(R u112 Z816 112)⟩,⟨(R u85 Z1166 85),(R u59 (R u57 Z3014 57) 59),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1341,(R u64 (R u32 Z3277 32) 64),(R u65 Z23 65)⟩,⟨Z405,Z1800,Z3896,Z405⟩,⟨Z621,Z2257,Z4003,Z621⟩,⟨Z943,(R u120 Z2692 120),Z4122,Z943⟩⟩,⟨⟨Z113,Z1434,Z3456,Z113⟩,⟨Z497,(R u101 Z1895 101),Z3926,Z497⟩,⟨Z711,(R u112 Z2358 112),Z4033,Z711⟩,⟨(R Z1015 u28 28),(R u120 Z2840 120),Z4157,(R Z1015 u28 28)⟩⟩,⟨⟨Z160,Z1543,Z3568,Z160⟩,⟨Z541,(R u101 Z1996 101),Z3951,Z541⟩,⟨Z777,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z4057,Z777⟩,⟨(R u85 Z1103 85),(R u122 (R u121 Z2978 121) 122),(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨Z287,Z1659,Z3713,Z287⟩,⟨Z565,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3980,Z565⟩,⟨(R u21 (R u1 Z836 1) 21),Z2650,Z4098,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1171 85),(R u122 Z3094 122),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1375,Z3319,(R u65 Z31 65)⟩,⟨Z459,Z1814,Z3905,Z459⟩,⟨Z648,(R u112 Z2266 112),Z4012,Z648⟩,⟨Z967,(R u101 (R u85 Z2742 85) 101),Z4130,Z967⟩⟩,⟨⟨(R u65 Z125 65),(R Z1445 u96 96),Z3491,(R u65 Z125 65)⟩,⟨Z501,(R u101 Z1932 101),Z3930,Z501⟩,⟨Z724,(R u112 Z2368 112),Z4038,Z724⟩,⟨Z1038,(R u120 Z2891 120),Z4166,Z1038⟩⟩,⟨⟨Z178,Z1553,Z3615,Z178⟩,⟨Z546,(R u120 Z2043 120),Z3959,Z546⟩,⟨(R u32 Z789 32),(R (R Z2563 u49 49) u58 58),Z4064,(R u32 Z789 32)⟩,⟨(R u85 Z1110 85),(R u59 (R u57 Z3000 57) 59),(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨Z331,(R u101 (R u65 Z1698 65) 101),Z3776,Z331⟩,⟨(R (R Z590 u28 28) u44 44),Z2170,Z3985,(R (R Z590 u28 28) u44 44)⟩,⟨Z883,Z2663,Z4102,Z883⟩,⟨(R u120 Z1215 120),(R u64 Z3173 64),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1391 u89 89) u123 123),Z3331,(R u65 Z62 65)⟩,⟨Z472,Z1865,Z3915,Z472⟩,⟨(R Z668 u69 69),Z2273,Z4016,(R Z668 u69 69)⟩,⟨Z983,(R u120 Z2791 120),Z4143,Z983⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1504 32),Z3512,(R u65 Z130 65)⟩,⟨Z512,(R u101 Z1937 101),Z3939,Z512⟩,⟨Z756,Z2375,Z4047,Z756⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R u120 Z2909 120) u128 128),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z183,Z1592,Z3620,Z183⟩,⟨Z551,(R u120 Z2049 120),Z3964,Z551⟩,⟨(R u112 Z807 112),Z2626,Z4082,(R u112 Z807 112)⟩,⟨(R u21 Z1132 21),(R u59 (R u57 Z3010 57) 59),(R u21 Z1132 21),(R u21 Z1132 21)⟩⟩,⟨⟨(R Z352 u69 69),Z1760,Z3830,(R Z352 u69 69)⟩,⟨Z606,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3993,Z606⟩,⟨Z920,(R u120 Z2680 120),Z4107,Z920⟩,⟨(R u120 Z1227 120),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1312 u25 25) u28 28) u58 58),(R u64 Z3265 64),(R u65 Z19 65)⟩,⟨Z402,Z1796,Z3875,Z402⟩,⟨Z617,(R u112 Z2254 112),Z3998,Z617⟩,⟨Z928,(R u120 Z2686 120),Z4116,Z928⟩⟩,⟨⟨(R u65 Z70 65),Z1428,Z3433,(R u65 Z70 65)⟩,⟨Z488,(R u101 Z1889 101),Z3922,Z488⟩,⟨Z697,Z2347,Z4027,Z697⟩,⟨(R Z1011 u28 28),(R u120 Z2837 120),Z4152,(R Z1011 u28 28)⟩⟩,⟨⟨Z156,Z1519,Z3563,Z156⟩,⟨Z519,Z1958,Z3947,Z519⟩,⟨(R Z773 u111 111),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4053,(R Z773 u111 111)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u122 (R u121 Z2975 121) 122),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z247,Z1599,Z3707,Z247⟩,⟨Z558,(R u120 (R u112 Z2057 112) 120),Z3974,Z558⟩,⟨(R u112 Z818 112),(R Z2643 u113 113),Z4090,(R u112 Z818 112)⟩,⟨(R u85 Z1167 85),(R u59 (R u57 Z3015 57) 59),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1362 u25 25) u28 28),(R u64 (R (R Z3285 u48 48) u56 56) 64),(R u65 Z25 65)⟩,⟨(R u65 Z434 65),Z1808,Z3897,(R u65 Z434 65)⟩,⟨Z622,Z2258,Z4004,Z622⟩,⟨Z945,Z2693,Z4123,Z945⟩⟩,⟨⟨(R u65 Z116 65),Z1436,Z3458,(R u65 Z116 65)⟩,⟨Z498,(R u101 Z1896 101),Z3927,Z498⟩,⟨Z718,(R u112 Z2359 112),Z4034,Z718⟩,⟨Z1020,(R u120 Z2841 120),Z4159,Z1020⟩⟩,⟨⟨Z161,Z1546,Z3569,Z161⟩,⟨Z542,(R u101 Z1997 101),Z3953,Z542⟩,⟨(R u32 Z780 32),(R (R u112 Z2487 112) u128 128),Z4058,(R u32 Z780 32)⟩,⟨(R u85 Z1104 85),(R u122 (R u121 Z2979 121) 122),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u37 (R u1 Z1666 1) 37),Z3715,(R Z298 u69 69)⟩,⟨(R Z586 u28 28),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3982,(R Z586 u28 28)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2651,Z4099,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1182,(R (R Z3103 u123 123) u128 128),Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1384,Z3321,(R u65 Z32 65)⟩,⟨Z463,Z1817,Z3907,Z463⟩,⟨Z651,(R u112 Z2267 112),Z4013,Z651⟩,⟨Z970,Z2753,Z4131,Z970⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1487 85),Z3500,(R u65 Z126 65)⟩,⟨Z502,(R u101 Z1933 101),Z3933,Z502⟩,⟨Z748,(R u112 Z2369 112),Z4039,Z748⟩,⟨Z1039,(R u120 Z2897 120),Z4167,Z1039⟩⟩,⟨⟨Z180,(R u32 Z1559 32),Z3616,Z180⟩,⟨Z547,(R u120 (R u112 Z2045 112) 120),Z3960,Z547⟩,⟨(R u32 Z791 32),(R (R Z2565 u49 49) u58 58),Z4079,(R u32 Z791 32)⟩,⟨(R u85 Z1112 85),(R u59 (R u57 Z3001 57) 59),(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨Z333,Z1712,Z3780,Z333⟩,⟨(R (R Z591 u28 28) u44 44),Z2205,Z3986,(R (R Z591 u28 28) u44 44)⟩,⟨Z898,(R u120 Z2674 120),Z4103,Z898⟩,⟨(R u120 Z1218 120),(R u64 Z3174 64),(R u120 Z1218 120),(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1393 u89 89) u123 123),Z3337,(R u65 Z63 65)⟩,⟨Z475,Z1868,Z3916,Z475⟩,⟨(R Z670 u69 69),(R u101 Z2311 101),Z4020,(R Z670 u69 69)⟩,⟨Z985,(R u120 Z2792 120),Z4145,Z985⟩⟩,⟨⟨Z141,(R u32 Z1511 32),Z3514,Z141⟩,⟨Z513,(R u101 Z1938 101),Z3940,Z513⟩,⟨Z761,Z2380,Z4048,Z761⟩,⟨(R u85 Z1060 85),(R (R u120 Z2910 120) u128 128),(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨Z184,Z1595,Z3653,Z184⟩,⟨Z554,(R u120 (R u112 Z2051 112) 120),Z3965,Z554⟩,⟨(R u112 Z810 112),Z2630,Z4083,(R u112 Z810 112)⟩,⟨(R u85 Z1156 85),(R u59 (R u57 Z3011 57) 59),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z365,Z1762,Z3854,Z365⟩,⟨Z612,(R (R Z2220 u105 105) u123 123),Z3994,Z612⟩,⟨Z921,Z2681,Z4111,Z921⟩,⟨(R Z1229 u96 96),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1314 u28 28) u58 58),(R u64 (R u32 Z3268 32) 64),(R u65 Z21 65)⟩,⟨Z403,Z1797,Z3881,Z403⟩,⟨Z618,(R u112 Z2255 112),Z4001,Z618⟩,⟨Z934,(R u120 Z2690 120),Z4117,Z934⟩⟩,⟨⟨(R u65 Z71 65),Z1429,Z3437,(R u65 Z71 65)⟩,⟨Z491,(R u101 Z1890 101),Z3923,Z491⟩,⟨Z700,Z2348,Z4031,Z700⟩,⟨(R Z1013 u28 28),(R u120 Z2838 120),Z4153,(R Z1013 u28 28)⟩⟩,⟨⟨Z158,Z1532,Z3564,Z158⟩,⟨Z520,(R u101 Z1985 101),Z3948,Z520⟩,⟨(R Z774 u111 111),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z4054,(R Z774 u111 111)⟩,⟨Z1076,(R u122 (R u121 Z2976 121) 122),Z1076,Z1076⟩⟩,⟨⟨Z284,(R Z1600 u96 96),Z3708,Z284⟩,⟨Z559,Z2117,Z3978,Z559⟩,⟨(R u112 Z821 112),(R (R Z2644 u113 113) u123 123),Z4092,(R u112 Z821 112)⟩,⟨(R u85 Z1168 85),Z3052,(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1372,Z3317,(R u65 Z26 65)⟩,⟨(R u65 Z443 65),Z1809,Z3899,(R u65 Z443 65)⟩,⟨Z645,Z2259,Z4008,Z645⟩,⟨Z946,Z2697,Z4125,Z946⟩⟩,⟨⟨(R u65 Z117 65),Z1440,Z3462,(R u65 Z117 65)⟩,⟨Z499,(R u101 Z1898 101),Z3928,Z499⟩,⟨Z721,Z2365,Z4036,Z721⟩,⟨Z1032,Z2858,Z4161,Z1032⟩⟩,⟨⟨Z172,(R Z1549 u96 96),Z3570,Z172⟩,⟨Z544,(R u101 Z2000 101),Z3954,Z544⟩,⟨(R u32 Z783 32),Z2541,Z4062,(R u32 Z783 32)⟩,⟨(R u85 Z1106 85),(R u122 (R u121 Z2981 121) 122),(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨Z300,(R u37 (R u1 Z1672 1) 37),Z3756,Z300⟩,⟨(R Z587 u44 44),(R (R Z2142 u41 41) u58 58),Z3983,(R Z587 u44 44)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2657,Z4100,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u32 Z1199 32),Z3158,(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1389 u89 89) u123 123),Z3322,(R (R u65 Z34 65) u69 69)⟩,⟨Z469,Z1818,Z3908,Z469⟩,⟨Z654,(R u112 Z2268 112),Z4014,Z654⟩,⟨Z971,Z2770,Z4132,Z971⟩⟩,⟨⟨(R u65 Z128 65),Z1500,Z3509,(R u65 Z128 65)⟩,⟨Z507,(R u101 Z1934 101),Z3937,Z507⟩,⟨Z751,(R u112 Z2370 112),Z4040,Z751⟩,⟨Z1040,(R (R u120 Z2906 120) u128 128),Z1040,Z1040⟩⟩,⟨⟨Z181,(R u32 Z1563 32),Z3618,Z181⟩,⟨Z548,(R u112 Z2046 112),Z3962,Z548⟩,⟨(R u32 Z794 32),(R Z2590 u113 113),Z4080,(R u32 Z794 32)⟩,⟨Z1128,(R u59 (R u57 Z3002 57) 59),Z1128,Z1128⟩⟩,⟨⟨Z334,Z1726,Z3782,Z334⟩,⟨Z597,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3991,Z597⟩,⟨Z899,(R u120 Z2678 120),Z4104,Z899⟩,⟨(R u120 Z1221 120),(R (R Z3208 u125 125) u128 128),(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1422,Z3339,(R u65 Z64 65)⟩,⟨Z478,Z1869,Z3917,Z478⟩,⟨Z671,(R (R (R Z2325 u105 105) u111 111) u125 125),Z4021,Z671⟩,⟨Z988,(R u120 Z2793 120),Z4146,Z988⟩⟩,⟨⟨Z150,(R u32 Z1512 32),Z3515,Z150⟩,⟨Z515,(R u101 Z1939 101),Z3942,Z515⟩,⟨Z762,Z2402,Z4049,Z762⟩,⟨(R u85 Z1061 85),(R (R u120 Z2911 120) u128 128),(R u85 Z1061 85),(R u85 Z1061 85)⟩⟩,⟨⟨Z186,Z1596,Z3658,Z186⟩,⟨Z555,(R u112 Z2052 112),Z3968,Z555⟩,⟨(R u112 Z812 112),Z2639,Z4084,(R u112 Z812 112)⟩,⟨(R u85 Z1157 85),(R u59 (R u57 Z3012 57) 59),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z396,Z1763,Z3861,Z396⟩,⟨Z614,(R (R Z2221 u111 111) u123 123),Z3995,Z614⟩,⟨Z922,Z2682,Z4112,Z922⟩,⟨Z1288,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z1288,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1335 u89 89),(R u64 (R u32 Z3271 32) 64),(R u65 Z22 65)⟩,⟨Z404,Z1799,Z3889,Z404⟩,⟨Z619,(R u112 Z2256 112),Z4002,Z619⟩,⟨Z936,(R u120 Z2691 120),Z4121,Z936⟩⟩,⟨⟨(R u1 Z104 1),Z1430,Z3439,(R u1 Z104 1)⟩,⟨Z496,(R u101 Z1894 101),Z3924,Z496⟩,⟨Z705,(R u112 Z2356 112),Z4032,Z705⟩,⟨(R Z1014 u28 28),(R u120 Z2839 120),Z4156,(R Z1014 u28 28)⟩⟩,⟨⟨Z159,Z1536,Z3566,Z159⟩,⟨Z522,(R u101 Z1987 101),Z3950,Z522⟩,⟨(R Z775 u111 111),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z4055,(R Z775 u111 111)⟩,⟨(R u21 Z1083 21),(R u122 (R u121 Z2977 121) 122),(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨Z285,(R u32 (R Z1627 u28 28) 32),Z3712,Z285⟩,⟨Z560,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3979,Z560⟩,⟨(R Z824 u96 96),Z2647,Z4097,(R Z824 u96 96)⟩,⟨(R u85 Z1169 85),(R u122 Z3093 122),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1373,Z3318,(R u65 Z27 65)⟩,⟨(R (R Z455 u89 89) u105 105),Z1813,Z3902,(R (R Z455 u89 89) u105 105)⟩,⟨Z647,(R u112 Z2260 112),Z4011,Z647⟩,⟨Z962,(R u101 (R u85 Z2736 85) 101),Z4126,Z962⟩⟩,⟨⟨(R u65 Z118 65),(R Z1441 u96 96),Z3488,(R u65 Z118 65)⟩,⟨Z500,(R u101 (R Z1904 u69 69) 101),Z3929,Z500⟩,⟨Z723,(R u112 Z2366 112),Z4037,Z723⟩,⟨Z1036,(R u120 Z2888 120),Z4165,Z1036⟩⟩,⟨⟨Z174,(R Z1552 u96 96),Z3572,Z174⟩,⟨Z545,(R u112 Z2042 112),Z3958,Z545⟩,⟨(R u32 Z785 32),(R (R Z2562 u49 49) u58 58),Z4063,(R u32 Z785 32)⟩,⟨(R u85 Z1109 85),(R u122 (R u121 Z2982 121) 122),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨Z320,(R u101 (R u65 Z1692 65) 101),Z3763,Z320⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z2143 u44 44) u58 58),Z3984,(R (R Z588 u28 28) u44 44)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2661,Z4101,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1214,(R u64 Z3172 64),Z1214,Z1214⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1390 u89 89) u123 123),Z3325,Z35⟩,⟨Z471,(R Z1842 u44 44),Z3910,Z471⟩,⟨(R Z665 u69 69),Z2269,Z4015,(R Z665 u69 69)⟩,⟨Z980,(R u120 Z2790 120),Z4141,Z980⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1501 32),Z3510,(R u65 Z129 65)⟩,⟨Z510,(R u101 Z1936 101),Z3938,Z510⟩,⟨Z753,(R u112 Z2371 112),Z4043,Z753⟩,⟨Z1041,(R (R u120 Z2907 120) u128 128),Z1041,Z1041⟩⟩,⟨⟨Z182,Z1591,Z3619,Z182⟩,⟨Z550,(R u120 Z2047 120),Z3963,Z550⟩,⟨Z805,Z2594,Z4081,Z805⟩,⟨(R u21 Z1130 21),(R u59 (R u57 Z3003 57) 59),(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨Z335,Z1754,Z3783,Z335⟩,⟨Z600,(R (R Z2218 u105 105) u111 111),Z3992,Z600⟩,⟨Z904,(R u120 Z2679 120),Z4106,Z904⟩,⟨(R u120 Z1224 120),Z3211,(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1423,Z3340,(R u65 Z65 65)⟩,⟨Z479,Z1870,Z3918,Z479⟩,⟨Z692,Z2329,Z4023,Z692⟩,⟨Z989,(R u120 Z2794 120),Z4147,Z989⟩⟩,⟨⟨Z151,(R u32 Z1513 32),Z3521,Z151⟩,⟨Z517,(R u101 Z1941 101),Z3944,Z517⟩,⟨Z764,(R u112 Z2472 112),Z4051,Z764⟩,⟨(R u85 Z1062 85),(R u122 (R u121 Z2973 121) 122),(R u85 Z1062 85),(R u85 Z1062 85)⟩⟩,⟨⟨Z187,Z1597,Z3661,Z187⟩,⟨Z556,(R u120 (R u112 Z2054 112) 120),Z3970,Z556⟩,⟨Z814,(R (R Z2641 u113 113) u123 123),Z4087,Z814⟩,⟨(R u85 Z1159 85),(R u59 (R u57 Z3013 57) 59),(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨Z400,Z1765,Z3866,Z400⟩,⟨Z615,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3996,Z615⟩,⟨Z923,(R u120 Z2684 120),Z4113,Z923⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
