import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1562888 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1335348) (lf 155655) (lf 155655)) (lf 3288719399) (lf 12618104422856248672326) (lf 139104060407996)) (node (node (lf 96217938911367) (lf 14362001475) (lf 96217938911367) (lf 96217938911367)) (lf 9224227824150620029082) (lf 1826911) (lf 3375401)) (node (lf 10404224882845128286226) (lf 8412634141899923931268) (lf 15973761190) (lf 3490139)) (node (lf 811043) (lf 7449731143) (lf 13577312605488242360368) (lf 9664004112))) (node (node (node (lf 4630683653) (lf 1335403) (lf 4630683653) (lf 4630683653)) (lf 62125695688745) (lf 1843401) (lf 1148555359906676926)) (node (node (lf 14161240211) (lf 13422649416) (lf 14161240211) (lf 14161240211)) (lf 16980091037) (lf 140202833862875) (lf 3473717)) (node (lf 85837127663781805736280084) (lf 40136939708425) (lf 1941613) (lf 3342691)) (node (lf 94569074278532) (lf 1712209) (lf 1007699) (lf 426008))) (node (node (node (lf 11208302727) (lf 15301640232) (lf 11208302727) (lf 11208302727)) (lf 3557187603) (lf 53332555817045) (lf 3178761)) (node (node (lf 83417800140907063963435012) (lf 15772336214) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1144019321196232862) (lf 53332689952801) (lf 3227973)) (node (lf 105014166282395) (lf 745549) (lf 139104127590605) (lf 3441009)) (node (lf 26940786647049) (lf 132506252353741) (lf 7852433461) (lf 10940022812))) (node (node (node (lf 40134926016521) (lf 17046683700) (lf 40134926016521) (lf 40134926016521)) (lf 11437512780695877238806) (lf 139103053766869) (lf 3244315)) (node (node (lf 47832446984211) (lf 16108052592) (lf 47832446984211) (lf 47832446984211)) (lf 1613893) (lf 1876069) (lf 3342667)) (node (lf 53328528777233) (lf 7315496973) (lf 16175194319) (lf 3416479)) (node (lf 3288703013) (lf 8043744303020015894674) (lf 9372081034554964132026) (lf 10603528222)))) (node (node (node (node (lf 1335429) (lf 1597603) (lf 1335429) (lf 1335429)) (lf 7449468967) (lf 12618104422856248573974) (lf 14093884496544902529118)) (node (node (lf 6493974569610265067656) (lf 15301640259) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 68723570860061) (lf 53332690001999) (lf 3506473)) (node (lf 87421711769747) (lf 47834058006599) (lf 62129454227529) (lf 3211615)) (node (lf 1859747) (lf 100949364644900102929432590) (lf 132507124990160) (lf 116557896908816))) (node (node (node (lf 13221568645) (lf 16912449571) (lf 13221568645) (lf 13221568645)) (lf 11215841098488869093392) (lf 6376087635) (lf 3227907)) (node (node (lf 46730922074131) (lf 139651399532616) (lf 46730922074131) (lf 46730922074131)) (lf 69823216705591) (lf 140202833862815) (lf 3408183)) (node (lf 6936696433977169445004) (lf 57729796874249) (lf 68727060930637) (lf 3457381)) (node (lf 1368103) (lf 53331750412305) (lf 679987) (lf 13422362648))) (node (node (node (lf 11208417415) (lf 17046683688) (lf 11208417415) (lf 11208417415)) (lf 33538661834773) (lf 51133398294557) (lf 3522835)) (node (node (lf 117108525670533) (lf 125359358771296) (lf 117108525670533) (lf 117108525670533)) (lf 1548465) (lf 1585320401457250336) (lf 3342663)) (node (lf 8191210140627843104918) (lf 1695949) (lf 9298240007368016167116) (lf 3539313)) (node (lf 10920940892388331929608) (lf 123709085524113) (lf 2056315) (lf 10469531676))) (node (node (node (lf 110510650499205) (lf 14227767350) (lf 110510650499205) (lf 110510650499205)) (lf 4094124059) (lf 123709890928797) (lf 3490077)) (node (node (lf 117657878806662) (lf 17047576702) (lf 117657878806662) (lf 117657878806662)) (lf 46734143692805) (lf 107598678076773038304280612) (lf 3391829)) (node (lf 88521357631633) (lf 15906513101) (lf 132507191861423) (lf 3539325)) (node (lf 7315234853) (lf 12544200348022960848916) (lf 14020088513050675347548) (lf 109961766567966)))) (node (node (node (node (lf 1597575) (lf 14228414548) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 14967038151) (lf 14093884494345342271550)) (node (node (lf 7674638256168252850312) (lf 16912449603) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723570745373) (lf 53332689936415) (lf 3244331)) (node (lf 981886983952621714) (lf 13893181639) (lf 893035) (lf 3440993)) (node (lf 29139809902597) (lf 14027448463) (lf 1007733) (lf 131951059927056))) (node (node (node (lf 13221666949) (lf 426024) (lf 13221666949) (lf 13221666949)) (lf 132503030849681) (lf 14967087323) (lf 3326211)) (node (node (lf 29139004497941) (lf 14227955796) (lf 29139004497941) (lf 29139004497941)) (lf 11732696719070832476190) (lf 140202699579599) (lf 3522871)) (node (lf 8117414155484147122316) (lf 12101532530700077023240) (lf 68726792429613) (lf 3244397)) (node (lf 10846928735012479320070) (lf 53331750395921) (lf 1859795) (lf 15301640216))) (node (node (node (lf 22541666164743) (lf 13422362676) (lf 22541666164743) (lf 22541666164743)) (lf 11363716799950764785684) (lf 68725987057741) (lf 3211543)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 565315) (lf 15101321377) (lf 3457353)) (node (lf 1318945) (lf 1679437) (lf 9298226494919463764140) (lf 3506547)) (node (lf 1433773) (lf 1728595) (lf 8523833435) (lf 117658213859356))) (node (node (node (lf 95118293082253) (lf 876598) (lf 95118293082253) (lf 95118293082253)) (lf 94905178124558541550665754) (lf 139103053717709) (lf 3522847)) (node (lf 18143619751945) (lf 97926090784102505085681668) (lf 130307497435301) (lf 3539285)) (node (lf 15100813471) (lf 15906611405) (lf 140203773255855) (lf 3441023)) (node (lf 15906250925) (lf 14295916741) (lf 114852565098911132447113276) (lf 125354929586206)))) (node (node (node (node (lf 872488965) (lf 15033720928) (lf 872488965) (lf 872488965)) (lf 16040583343) (lf 1843415) (lf 140204511707358)) (node (node (lf 5570224147) (lf 116561655005256) (lf 5570224147) (lf 5570224147)) (lf 16980091067) (lf 69825364418639) (lf 3178801)) (node (lf 33537051025429) (lf 14430036103) (lf 1941739) (lf 3539297)) (node (lf 55528894275589) (lf 16040845519) (lf 974947) (lf 10603446296))) (node (node (node (lf 2617319431) (lf 13422362664) (lf 2617319431) (lf 2617319431)) (lf 16174686353) (lf 14698569883) (lf 3482023)) (node (node (lf 46732801155093) (lf 139652204838996) (lf 46732801155093) (lf 46732801155093)) (lf 17114325167) (lf 9371954918371161194702) (lf 3277119)) (node (lf 52231030431771) (lf 13490512009) (lf 132507057823949) (lf 3285391)) (node (lf 22542605918217) (lf 62128917192721) (lf 8389566549) (lf 16912449560))) (node (node (node (lf 40133852209157) (lf 15301640244) (lf 40133852209157) (lf 40133852209157)) (lf 34638307581975) (lf 105180088500219139439820828) (lf 3473689)) (node (node (lf 47830836387863) (lf 131956697071716) (lf 47830836387863) (lf 47830836387863)) (lf 1614019) (lf 1013431976714698912) (lf 3195211)) (node (lf 53328528793625) (lf 6241755205) (lf 69826438094895) (lf 3187075)) (node (lf 1532079) (lf 6107619411) (lf 16980598971) (lf 131951865233436))) (node (node (node (lf 1171471) (lf 13422362691) (lf 1171471) (lf 1171471)) (lf 12819325107) (lf 9298167940976811344076) (lf 3227941)) (node (lf 1261025489527685128) (lf 125908377215173) (lf 129757741613220) (lf 3473751)) (node (lf 1335331) (lf 5436465223) (lf 62129722499121) (lf 9663873040)) (node (lf 15906349229) (lf 1761367) (lf 139105000063196) (lf 139648580960286))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 442403) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228259887) (lf 12617996332616565440534) (lf 2089087)) (node (node (lf 113811198828687) (lf 14362894422) (lf 113811198828687) (lf 113811198828687)) (lf 1548349) (lf 53332690034775) (lf 3408169)) (node (lf 10404368998033204142098) (lf 8412670170696942895236) (lf 15168225446) (lf 3178845)) (node (lf 1351843) (lf 5302181903) (lf 13577312604388730732592) (lf 9664102416))) (node (node (node (lf 4630814725) (lf 1925283) (lf 4630814725) (lf 4630814725)) (lf 26941055115281) (lf 123159665344712) (lf 3162371)) (node (node (lf 1220629) (lf 15772221512) (lf 1220629) (lf 1220629)) (lf 139100905906333) (lf 123710025195679) (lf 3506485)) (node (lf 85837127663780156267462668) (lf 44535120453641) (lf 68727060930661) (lf 3375461)) (node (lf 125355869642914) (lf 53331750412361) (lf 1007667) (lf 442392))) (node (node (node (lf 13355786375) (lf 876584) (lf 13355786375) (lf 13355786375)) (lf 3959873587) (lf 68725987057755) (lf 3244301)) (node (node (lf 83418980732527781374738436) (lf 131955757547606) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1564861) (lf 1585320401457348688) (lf 3342661)) (node (lf 105014032031887) (lf 876621) (lf 139104127590573) (lf 3457393)) (node (lf 10920688686960707141640) (lf 123709085556881) (lf 8523800663) (lf 10469310492))) (node (node (node (lf 40134926082057) (lf 548918) (lf 40134926082057) (lf 40134926082057)) (lf 11437512784544503480342) (lf 121510733455517) (lf 3277083)) (node (node (lf 47832447049751) (lf 16912449643) (lf 47832447049751) (lf 47832447049751)) (lf 46734412161093) (lf 55531981545509) (lf 3391821)) (node (lf 53328528744465) (lf 100344827939109294114897932) (lf 16175194287) (lf 3441021)) (node (lf 4094042157) (lf 1744981) (lf 2072701) (lf 10603626526)))) (node (node (node (node (lf 1597573) (lf 13422362659) (lf 1597573) (lf 1597573)) (lf 7449600047) (lf 103367511432038389123694614) (lf 14093884496544902529086)) (node (node (lf 7674566190327676371080) (lf 15302418532) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33538661785629) (lf 69825498701911) (lf 3522857)) (node (lf 102815008792731) (lf 47833655336967) (lf 62129454227497) (lf 3318163)) (node (lf 1351717) (lf 14027448519) (lf 132507124990128) (lf 117657408552976))) (node (node (node (lf 11074117765) (lf 16912769148) (lf 11074117765) (lf 11074117765)) (lf 11216124826914795126800) (lf 6376087579) (lf 3252619)) (node (node (lf 29139004465171) (lf 117661971955796) (lf 29139004465171) (lf 29139004465171)) (lf 34638307647519) (lf 140202699612375) (lf 3424567)) (node (lf 8117288054694580748428) (lf 12101532530700077023300) (lf 68727060930605) (lf 3506533)) (node (lf 30239724216359) (lf 53331750395977) (lf 111830139851395718072385586) (lf 14227767320))) (node (node (node (lf 13355901063) (lf 442420) (lf 13355901063) (lf 13355901063)) (lf 33538661720085) (lf 53332555767885) (lf 3178773)) (node (node (lf 116558702747794) (lf 15033262176) (lf 116558702747794) (lf 116558702747794)) (lf 1548449) (lf 1585320401323032608) (lf 3375433)) (node (lf 8191210140627843104910) (lf 1794253) (lf 9298240007368016167084) (lf 3359091)) (node (lf 10920940892388331913224) (lf 132505178546321) (lf 8523849851) (lf 13087506460))) (node (node (node (lf 109960357789828) (lf 14362001462) (lf 109960357789828) (lf 109960357789828)) (lf 8254890043) (lf 139103322218701) (lf 3408159)) (node (node (lf 18143619768341) (lf 138554572243056) (lf 18143619768341) (lf 18143619768341)) (lf 55530236715013) (lf 107598678058756990325784612) (lf 3424597)) (node (lf 10805829789) (lf 14832738501) (lf 17114718415) (lf 3359103)) (node (lf 7315365933) (lf 12544308438262509879316) (lf 14020088513050675347516) (lf 116558836432926)))) (node (node (node (node (lf 1335443) (lf 14362001443) (lf 1335443) (lf 1335443)) (lf 11745419407) (lf 14430036119) (lf 115457101795695841518534718)) (node (node (lf 7674638256168252833928) (lf 16913031292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11658617006051033448476) (lf 69825498701855) (lf 3260715)) (node (lf 1286173) (lf 14430052551) (lf 909419) (lf 3473761)) (node (lf 55528894308389) (lf 14966972615) (lf 958547) (lf 138548129792016))) (node (node (node (lf 13221798021) (lf 442408) (lf 13221798021) (lf 13221798021)) (lf 11879686289) (lf 14832853203) (lf 3350935)) (node (node (lf 46731190542357) (lf 15772319828) (lf 46731190542357) (lf 46731190542357)) (lf 12819325087) (lf 122609976598687) (lf 3440955)) (node (lf 8117414157133615890572) (lf 12101532530700077006856) (lf 110016382146554406048989228) (lf 3309933)) (node (lf 11745419399) (lf 62128917192777) (lf 1859763) (lf 876568))) (node (node (node (lf 40133852209159) (lf 14227767348) (lf 40133852209159) (lf 40133852209159)) (lf 11363716796102272647188) (lf 68725987057693) (lf 3375385)) (node (node (lf 30238247673875) (lf 139653010145376) (lf 30238247673875) (lf 30238247673875)) (lf 581699) (lf 15101305041) (lf 3490121)) (node (lf 18144022470681) (lf 5436448837) (lf 1957999) (lf 3539315)) (node (lf 1417379) (lf 5839167571) (lf 8523833403) (lf 123155772080156))) (node (node (node (lf 112710479126669) (lf 16107044918) (lf 112710479126669) (lf 112710479126669)) (lf 12819341499) (lf 121510330736797) (lf 3211553)) (node (lf 10330320810210796666888) (lf 97926681079912863791333380) (lf 129757741859012) (lf 3359063)) (node (lf 10805813393) (lf 15906480269) (lf 9372026984762365821102) (lf 3473791)) (node (lf 12684992677) (lf 14832804037) (lf 14020088509751603462204) (lf 10604077086)))) (node (node (node (node (lf 1409359877) (lf 15301640227) (lf 1409359877) (lf 1409359877)) (lf 16040452239) (lf 1761481) (lf 140204511707326)) (node (node (lf 82814444134824463330082835) (lf 117661166649416) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 139100906021021) (lf 69825364418591) (lf 3375413)) (node (lf 33537319477269) (lf 7896134315035445444742) (lf 1958123) (lf 3195235)) (node (lf 88255274378863047984037892) (lf 14966972559) (lf 974931) (lf 286744))) (node (node (node (lf 4764803079) (lf 14227767336) (lf 4764803079) (lf 4764803079)) (lf 1080961229026328720) (lf 16846119067) (lf 3514795)) (node (node (lf 29139004465157) (lf 123159664394326) (lf 29139004465157) (lf 29139004465157)) (lf 17114325151) (lf 8265145767599913156766) (lf 3350935)) (node (lf 52231030431767) (lf 14027399365) (lf 132507057823917) (lf 3342703)) (node (lf 57727112241189) (lf 132505178595529) (lf 8389566517) (lf 17046683672))) (node (node (node (lf 40134925950981) (lf 876596) (lf 40134925950981) (lf 40134925950981)) (lf 11437260579116744491030) (lf 105181121517887267174711324) (lf 3490073)) (node (node (lf 30238247673863) (lf 138553766936676) (lf 30238247673863) (lf 30238247673863)) (lf 1630403) (lf 1859683) (lf 3244363)) (node (lf 53328528793617) (lf 7315497029) (lf 13503521126143666798638) (lf 3219847)) (node (lf 1925295) (lf 5839151123) (lf 17114816731) (lf 138548935098396))) (node (node (node (lf 87420906365063) (lf 13423370312) (lf 87420906365063) (lf 87420906365063)) (lf 12819325083) (lf 8265136760400524181660) (lf 3211559)) (node (lf 1261025489527668744) (lf 125908377247941) (lf 15235342503) (lf 3490135)) (node (lf 303139) (lf 6376005711) (lf 13577312605488510992464) (lf 85771570872336)) (node (lf 15906218125) (lf 52232641470535) (lf 139105000063164) (lf 327715))))) (node (node (node (node (node (lf 1106053) (lf 1335350) (lf 1106053) (lf 1106053)) (lf 7449485359) (lf 12618104422856248672278) (lf 69827243532351)) (node (node (lf 927837190414786694) (lf 15033172035) (lf 927837190414786694) (lf 927837190414786694)) (lf 33539064504349) (lf 69825498701915) (lf 3424553)) (node (lf 10404369013426501156891) (lf 8412670172895966150788) (lf 15973531814) (lf 3244381)) (node (lf 1368227) (lf 7449862223) (lf 132507192107217) (lf 9664118800))) (node (node (node (lf 10000343173) (lf 16107044899) (lf 10000343173) (lf 10000343173)) (lf 62125695672361) (lf 6376104027) (lf 3187075)) (node (node (lf 15944596496403) (lf 131954818023496) (lf 15944596496403) (lf 15944596496403)) (lf 1564735) (lf 140202833862863) (lf 3522869)) (node (lf 85837127663781805736230924) (lf 57729259986953) (lf 62129722662989) (lf 3391845)) (node (lf 1026915284114751620) (lf 62127843434569) (lf 811091) (lf 548888))) (node (node (node (lf 11208351879) (lf 16107044904) (lf 11208351879) (lf 11208351879)) (lf 3691405331) (lf 53332555816989) (lf 3358995)) (node (node (lf 83418980840616371454885892) (lf 138552827412566) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1564849) (lf 12986944728738600452128) (lf 3211591)) (node (lf 7010483411371519295630) (lf 876635) (lf 130307497500845) (lf 3482023)) (node (lf 10920940892388331929636) (lf 132505178579089) (lf 8523800631) (lf 10469408796))) (node (node (node (lf 79791760533807327459983364) (lf 1597494) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228358203) (lf 139103053766813) (lf 3293467)) (node (node (lf 47832446984199) (lf 16913358972) (lf 47832446984199) (lf 47832446984199)) (lf 55530505183301) (lf 57731139018789) (lf 3359055)) (node (lf 10625473221738958618640) (lf 14027432133) (lf 140203907735759) (lf 3473789)) (node (lf 7315267629) (lf 51132995510293) (lf 68727732019261) (lf 10603642910)))) (node (node (node (node (lf 1204359) (lf 13423108168) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 14967038163) (lf 14093884496544902398014)) (node (node (lf 7674638247921714299016) (lf 16107044931) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723570810925) (lf 53332690001951) (lf 3162411)) (node (lf 120407194837147) (lf 12027628456416746422278) (lf 57731139051561) (lf 3375457)) (node (lf 29140078370853) (lf 14966989007) (lf 132507124760752) (lf 123154966773776))) (node (node (node (lf 13221601413) (lf 17046683683) (lf 13221601413) (lf 13221601413)) (lf 11879702673) (lf 8255135771) (lf 3260675)) (node (node (lf 46732801122323) (lf 123159530176596) (lf 46732801122323) (lf 46732801122323)) (lf 69823216672815) (lf 122610245099679) (lf 3473719)) (node (lf 8117414157133615939732) (lf 12101424440460528091144) (lf 62129722466349) (lf 3539301)) (node (lf 30239321546759) (lf 62127843418185) (lf 2056419) (lf 14362001432))) (node (node (node (lf 13356032135) (lf 548916) (lf 13356032135) (lf 13356032135)) (lf 11363464594523139899412) (lf 68725987057749) (lf 3227925)) (node (node (lf 116558232961156) (lf 15772418144) (lf 116558232961156) (lf 116558232961156)) (lf 1450145) (lf 15101321437) (lf 3408201)) (node (lf 8191210140627843072142) (lf 1925325) (lf 8855504637150434525356) (lf 3391859)) (node (lf 483375) (lf 8855446076609906966728) (lf 8389615707) (lf 109961632350236))) (node (node (node (lf 9887797121270329483268) (lf 15033172022) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228341787) (lf 123709890863261) (lf 3440927)) (node (node (lf 13745439023113) (lf 139654083887216) (lf 13745439023113) (lf 13745439023113)) (lf 55531042086981) (lf 107598678076771388835266596) (lf 3473749)) (node (lf 123705863954589) (lf 15906480325) (lf 17114718383) (lf 3383707)) (node (lf 7315234829) (lf 12544308434414017740820) (lf 14020088513050675216444) (lf 117658348077086)))) (node (node (node (node (lf 1597587) (lf 14362632278) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 999917328870719638) (lf 140204578824415)) (node (node (lf 1204243) (lf 17046683715) (lf 1204243) (lf 1204243)) (lf 11658900734477227884572) (lf 69825364451415) (lf 3309867)) (node (lf 18143888236565) (lf 14430101703) (lf 876643) (lf 3490145)) (node (lf 55528088969221) (lf 16040714439) (lf 958515) (lf 139647641436176))) (node (node (node (lf 1105927) (lf 548904) (lf 1105927) (lf 1105927)) (lf 16174686381) (lf 14967070931) (lf 3416479)) (node (node (lf 29138736029701) (lf 131955623329876) (lf 29138736029701) (lf 29138736029701)) (lf 17114325179) (lf 140202699579551) (lf 3178813)) (node (lf 1302559) (lf 13490512069) (lf 110016824868412175078228012) (lf 3211631)) (node (lf 95668720124038) (lf 53331750363153) (lf 137454121795762) (lf 1925144))) (node (node (node (lf 40134925950983) (lf 14362001460) (lf 40134925950983) (lf 40134925950983)) (lf 11363716799950764670996) (lf 68725718556749) (lf 3408153)) (node (node (lf 47830433718291) (lf 15301697636) (lf 47830433718291) (lf 47830433718291)) (lf 680003) (lf 15101304993) (lf 3539273)) (node (lf 53328528793629) (lf 6241787981) (lf 69826572574799) (lf 3252619)) (node (lf 1532077) (lf 6107603027) (lf 17114833147) (lf 125354795368476))) (node (node (node (lf 112711552966797) (lf 16912449590) (lf 112711552966797) (lf 112711552966797)) (lf 12685107379) (lf 139103053717661) (lf 3244321)) (node (lf 1261025489527685140) (lf 97926681115943859833552900) (lf 129757741858980) (lf 3408215)) (node (lf 15100813469) (lf 8707854109071898083468) (lf 1974385) (lf 3506559)) (node (lf 11611185293) (lf 14295802005) (lf 139105067180253) (lf 131951999451166)))) (node (node (node (node (lf 4630585349) (lf 15302156388) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 1843413) (lf 140204511576254)) (node (node (lf 10403094675) (lf 123158724870216) (lf 10403094675) (lf 10403094675)) (lf 12684992669) (lf 105785658228184424664121374) (lf 3391797)) (node (lf 51129505521685) (lf 1646665) (lf 1925347) (lf 3228003)) (node (lf 88255274414894044026257412) (lf 16040714383) (lf 974899) (lf 1335320))) (node (node (node (lf 2617434119) (lf 14362001448) (lf 2617434119) (lf 2617434119)) (lf 3691421747) (lf 9224371956933029675162) (lf 3547567)) (node (node (lf 46732801187861) (lf 125358687682646) (lf 46732801187861) (lf 46732801187861)) (lf 140200551866527) (lf 1843297) (lf 3547567)) (node (lf 86441664369572614550798358) (lf 13490495625) (lf 139104396091597) (lf 3375473)) (node (lf 26940786663433) (lf 123709085573265) (lf 7852564565) (lf 86871887822876))) (node (node (node (lf 22541666230281) (lf 16107044916) (lf 22541666230281) (lf 22541666230281)) (lf 11437512784544503578662) (lf 139103322218715) (lf 3522841)) (node (node (lf 47830433718279) (lf 139653278580836) (lf 47830433718279) (lf 47830433718279)) (lf 1728707) (lf 13060772240729089523746) (lf 3260747)) (node (lf 18143888220177) (lf 5167947789) (lf 13503584176538449985582) (lf 3375485)) (node (lf 1053944579064430754) (lf 14698586323) (lf 17114816699) (lf 139648446742556))) (node (node (node (lf 96217938927759) (lf 14227767363) (lf 96217938927759) (lf 96217938927759)) (lf 12550824091) (lf 9298167940976811344028) (lf 3227943)) (node (lf 1269787) (lf 125908377182341) (lf 16040648871) (lf 3539287)) (node (lf 319523) (lf 7449747535) (lf 13577312605488510992432) (lf 86871082516496)) (node (lf 8707709976289488437388) (lf 65427317907527) (lf 139104999932092) (lf 1335336))))) (node (node (node (node (node (lf 1204357) (lf 1597475) (lf 1204357) (lf 1204357)) (lf 4228243495) (lf 12618104419007622332438) (lf 69826438225983)) (node (node (lf 927837191354310790) (lf 15033983072) (lf 927837191354310790) (lf 927837191354310790)) (lf 68723570860085) (lf 53332690034719) (lf 3457321)) (node (lf 10404369013426501148690) (lf 1630279) (lf 130857051930790) (lf 3277149)) (node (lf 1466531) (lf 7449731087) (lf 132507192107185) (lf 109960827043856))) (node (node (node (lf 11074084997) (lf 16107462768) (lf 11074084997) (lf 11074084997)) (lf 62125695639569) (lf 6241869907) (lf 3195139)) (node (node (lf 29138736029715) (lf 138551887888456) (lf 29138736029715) (lf 29138736029715)) (lf 34638576148511) (lf 123710025097375) (lf 3359031)) (node (lf 121506572230797) (lf 44535120437257) (lf 62129722662957) (lf 3424613)) (node (lf 125355399856260) (lf 62128917192783) (lf 811059) (lf 1597464))) (node (node (node (lf 13355835527) (lf 16912449576) (lf 13355835527) (lf 13355835527)) (lf 102266595197074) (lf 68725718605909) (lf 3391763)) (node (node (lf 117108525670547) (lf 139652339056726) (lf 117108525670547) (lf 117108525670547)) (lf 1564833) (lf 1585320401457348640) (lf 3227975)) (node (lf 8191075032088930599054) (lf 12175328519692063703106) (lf 139104127393965) (lf 3506545)) (node (lf 10920940888539839889416) (lf 132506252353737) (lf 7986667575) (lf 10469425180))) (node (node (node (lf 110510650499207) (lf 13422362678) (lf 110510650499207) (lf 110510650499207)) (lf 4094124083) (lf 139103322218709) (lf 3326235)) (node (node (lf 84022336846697872777953286) (lf 17046683755) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 55531042054213) (lf 107598678076773038304280644) (lf 3375445)) (node (lf 10625756950164884652048) (lf 14832771277) (lf 140203907735727) (lf 3506557)) (node (lf 4094009381) (lf 12544308438262509879364) (lf 68726792364093) (lf 10603749406)))) (node (node (node (node (lf 1335431) (lf 14227767331) (lf 1335431) (lf 1335431)) (lf 16040468655) (lf 14430134471) (lf 14093884496544365527102)) (node (node (lf 7674638256168252850316) (lf 16107724912) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723570810909) (lf 69825498701903) (lf 3195179)) (node (lf 120409073885339) (lf 12027664488512300269574) (lf 62129453998121) (lf 3408225)) (node (lf 55528357437477) (lf 16040730831) (lf 132506990543024) (lf 125353990062096))) (node (node (node (lf 11074183301) (lf 17046986878) (lf 11074183301) (lf 11074183301)) (lf 16174686383) (lf 104576584825608357357961242) (lf 3293443)) (node (node (lf 15944596496389) (lf 125358553464916) (lf 15944596496389) (lf 15944596496389)) (lf 69823216672799) (lf 140202699612319) (lf 3506487)) (node (lf 8117414157133615939724) (lf 12101532526851584983048) (lf 68726792429645) (lf 3178861)) (node (lf 10846892702916925472774) (lf 62128917192781) (lf 2056403) (lf 15033171992))) (node (node (node (lf 1122313) (lf 1597492) (lf 1122313) (lf 1122313)) (lf 11363716799950764785700) (lf 53332555767837) (lf 3277077)) (node (node (lf 116558702747780) (lf 131956428636256) (lf 116558702747780) (lf 116558702747780)) (lf 104466222547104) (lf 15101321425) (lf 3424585)) (node (lf 8191210140077751713934) (lf 1053962173398220994) (lf 9298240007368015970476) (lf 3424627)) (node (lf 10994736881380318609442) (lf 8265082710607389065360) (lf 8389615675) (lf 116558702215196))) (node (node (node (lf 86321394720901) (lf 15301640246) (lf 86321394720901) (lf 86321394720901)) (lf 8254873627) (lf 139103322218653) (lf 3490079)) (node (node (lf 18143619768329) (lf 139654889193596) (lf 18143619768329) (lf 18143619768329)) (lf 55531042021381) (lf 107598678076773038304034852) (lf 3490133)) (node (lf 10805829777) (lf 13758931085) (lf 16040714415) (lf 3408255)) (node (lf 11879686309) (lf 12544308438262509764628) (lf 14020088513050138345532) (lf 123155906297886)))) (node (node (node (node (lf 873787397950718084) (lf 15033172003) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226767) (lf 1761493) (lf 140203773386943)) (node (node (lf 1543675923) (lf 17047249022) (lf 1543675923) (lf 1543675923)) (lf 12685107357) (lf 52232909938719) (lf 3326251)) (node (lf 15944730714125) (lf 13893165191) (lf 1007723) (lf 3514795)) (node (lf 55528894341157) (lf 13893165199) (lf 1007735) (lf 10469212184))) (node (node (node (lf 1543577607) (lf 1597480) (lf 1543577607) (lf 1543577607)) (lf 132503030833297) (lf 14967070875) (lf 3449251)) (node (node (lf 46730922074117) (lf 138552693194836) (lf 46730922074117) (lf 46730922074117)) (lf 12819226783) (lf 140202699514015) (lf 3277117)) (node (lf 52231030448159) (lf 14027399367) (lf 139104396091621) (lf 3244399)) (node (lf 26940786663461) (lf 62127843385361) (lf 8389566565) (lf 16107044888))) (node (node (node (lf 22541666164741) (lf 15033172020) (lf 22541666164741) (lf 22541666164741)) (lf 34638307680279) (lf 68725718556701) (lf 3424537)) (node (node (lf 30238650343447) (lf 15772450916) (lf 30238650343447) (lf 30238650343447)) (lf 811075) (lf 15101206689) (lf 3162443)) (node (lf 18144022437905) (lf 7315529805) (lf 69826572574767) (lf 3449251)) (node (lf 1433763) (lf 5704933395) (lf 16980599003) (lf 10469859356))) (node (node (node (lf 918828891648401540) (lf 17046683702) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685107355) (lf 139103053652125) (lf 3178789)) (node (lf 1261021641035644936) (lf 125907840344261) (lf 125909249589412) (lf 3424599)) (node (lf 15100813457) (lf 1695823) (lf 62129856946257) (lf 3539327)) (node (lf 15906218149) (lf 990909030104334484) (lf 139104127525053) (lf 138549069316126)))) (node (node (node (node (lf 2483200005) (lf 1925155) (lf 2483200005) (lf 2483200005)) (lf 26941189333009) (lf 1745097) (lf 140203706269886)) (node (node (lf 12013756563) (lf 125357748158536) (lf 12013756563) (lf 12013756563)) (lf 16980091053) (lf 105785658223678075989245982) (lf 3424565)) (node (lf 51131384569877) (lf 44535120453701) (lf 2056427) (lf 3309923)) (node (lf 125905692565637) (lf 8781650092566125265038) (lf 1007715) (lf 327704))) (node (node (node (lf 4765048839) (lf 15033172008) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 1810525) (lf 3383707)) (node (node (lf 46732801122309) (lf 14362173526) (lf 46732801122309) (lf 46732801122309)) (lf 140200551768223) (lf 53332690051105) (lf 3178821)) (node (lf 86441664369572614550765582) (lf 936859236700815496) (lf 139104396091565) (lf 3408241)) (node (lf 57727112241161) (lf 132505178595473) (lf 7852564533) (lf 10469269532))) (node (node (node (lf 40133852274697) (lf 16912449588) (lf 40133852274697) (lf 40133852274697)) (lf 11437512784544503578646) (lf 123709890977949) (lf 3162395)) (node (node (lf 47832447000599) (lf 16107044971) (lf 47832447000599) (lf 47832447000599)) (lf 1859779) (lf 1876195) (lf 3293515)) (node (lf 53328528777241) (lf 7315628109) (lf 17114734831) (lf 3391869)) (node (lf 1417261) (lf 14698602707) (lf 16846119099) (lf 10603487262))) (node (node (node (lf 113810124972175) (lf 14228676692) (lf 113810124972175) (lf 113810124972175)) (lf 16845856923) (lf 9298167940976408625308) (lf 3309863)) (node (lf 50029859676187) (lf 7822338331541218279556) (lf 15973761222) (lf 3440987)) (node (lf 417827) (lf 6375989319) (lf 111225344864161882050265136) (lf 9663963152)) (node (lf 1433647) (lf 52232641372183) (lf 1139548160517701820) (lf 426019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c632b87570e21 0x2e422680f5098e 0x23d62e5860c91e7 0x101247bc5c5055e) (w 0x7d409448f987a6 0x16841f348fb83e6 0xae40ee48fd8bd2 0x168430648ff856a)) (q (w 0x1d8439249018b36 0x10242cd84029207 0x194c31f86f30807 0x2416246840981f2) (w 0x100a03bc36f00ed 0x2e41284907891a 0x242e11e85c11213 0x1b2c486c76d0de5))) (q (q (w 0x1a9a488c403121f 0x245632989138eda 0x245e11e80f504be 0x124c47b49198172) (w 0x24763b0875e9237 0x24862f4891f8e1e 0x14bc2288923898e 0xab40d5825c924b)) (q (w 0x19dc348819b039e 0x188c31486250c56 0x21233bc5c50006 0x37c07a49278436) (w 0x4cc13b81109253 0x243432942778256 0x17c07c84051257 0x18342d1825e925b)))) (q (q (q (w 0x18ec3b886af125f 0x24c637b86fb0c6e 0x128e25384a3069d 0x129e2ce85a90809) (w 0x38c499c23d04bd 0x24de2ea85f8926b 0x1daa49cc3d307d5 0x247439f493b8eda)) (q (w 0x94249ec57b0bd2 0x364483493f8162 0x217c49b8860920f 0x217c29b88589283) (w 0x14dc457494390ba 0x7724a2c8b5116e 0x214a4a3c2b3056e 0x1eaa4a4c851083e))) (q (q (w 0x25363d4894b883e 0x253e3d484210f5d 0x1b9a4a8c5d50bf9 0x1b624a9c6f30eda) (w 0x1db438649558eb6 0x13244acc76b12af 0x25764a983ec92b7 0x1d2e31f874b0b55)) (q (w 0x1a7a4afc5210afd 0x244c34d49618eae 0x25962d284ea92c7 0x1c3c4b3c7610dd1) (w 0x25ae4ab86f292d3 0x41a38ac7170e29 0x94a137c42d04de 0x1baa216c6350d3a))))) (q (q (q (q (w 0x1684304496d8eae 0x1c3a4b8c40112df 0x17542fd49738ec2 0x39e32880e692eb) (w 0x93612a85950499 0x180212ac76d0e79 0x18ec33446518a6e 0x1a5438586de8cd3)) (q (w 0x25c24bbc1cf068e 0xfba1c1c383070e 0x1a5a1c3c3e90b26 0x7721f4c1cf0c66) (w 0x1d8434e46978bb2 0x11dc29e860092e3 0x1bbc38b86a292f3 0xfb44bec25312f7))) (q (q (w 0x1ca43a286ec92ff 0x260e27583ed1303 0x1ec24c2c9690995 0x26141f749878a46) (w 0x262638b86ee930b 0x18024c5c5c112fd 0x1744306498d8a42 0x2646232834e931f)) (q (w 0x73a4c9c5a907d9 0x9543b546958d2a 0x1dae480840484ab 0x91a4cac4530249) (w 0x265e0c281b503b2 0x9444ccc9610ec5 0x2c4229828f0bda 0x1d5c3b1499b8b76)))) (q (q (q (w 0x267e4cc85ec933b 0x1a0a4d0c4530bd9 0x12e24d1c69d0ec2 0x5141c984b9886e) (w 0xbe427b49a5829a 0x114c4cf824e85f3 0x1cd24cfc5bb051e 0x156c4d3c34712aa)) (q (w 0x54404887789353 0x26b63ab86f69357 0x1d5c36749af8ee2 0xcc44d9c7111363) (w 0x18624dbc4c9136b 0x1d5c35549b98baa 0x9744ddc7710d57 0x1844d549bd8c1a))) (q (q (w 0x1c3419884c9009e 0x1b3c19849ab8d96 0x1de438880610c6e 0x5340a8816f0992) (w 0x26fc0718798937f 0x18fc353826101a2 0x122c1d9850f1356 0x187c2c687bb0f6e)) (q (w 0x844106823d0b8e 0x1e7c0da87a10f46 0x1de24d5c1a9030a 0x1d5431449bf80c2) (w 0x270e00186911383 0x153a4c3c4f3130d 0x271627984f703ee 0x1d04342c7570d09)))))) (q (q (q (q (q (w 0xc4e086da938f 0x1d742f449c1868e 0x248426149c98c7e 0x272e48f85ec9243) (w 0x9824abc9570d4d 0x1b6a4e6c63f0d4e 0x167c27449cf8eaa 0xe2c1c989aa93a3)) (q (w 0x105c3d6831b072e 0xc1c16d841f0f52 0x10024d5c4fd009a 0x27562e189d38916) (w 0x275e37487610d99 0x276608684650879 0x13d24edc54109e5 0x8f412e49dd8a82))) (q (q (w 0x2786249879893bf 0xa6e14d82a303b9 0x1b2a151c4771321 0x18cc31849919226) (w 0x18ce2d284e68c63 0x18d4374872507ce 0x2796209814c93c7 0x124c3ba87150985)) (q (w 0x1c3c26349e79236 0x14844c349e98c6a 0x27ae38b86fa930f 0x64c0e249ed8d5e) (w 0x16d24f8c50b13df 0x2f41f549f38bae 0x7724fac5c1089e 0x175c2ec834f0a8e)))) (q (q (q (w 0xa8c14d86010bfa 0xabc0b5879893ef 0x8f4150825d059e 0x27dc108820d0f46) (w 0x27e63da81a9030a 0x14844c385890f6d 0x1ee422685cb0bd2 0xc4419a833713f2)) (q (w 0x13f425e82db0846 0x1abc3ae83f909f6 0x1e5c2e086fb0c76 0x1bcc31f86e713ea) (w 0xc1c24585c30802 0x1e844d587ab07a6 0x11342e585ec93f3 0xa8431f87b90eba))) (q (q (w 0x55412e87970d4e 0x5341418799055e 0x5562e28151059e 0x26f24fdc16b13c9) (w 0x172c2e28493055e 0x132c4b9869c93fb 0x2f414783b504a2 0x27ec0b787970ef2)) (q (w 0x11344fe879913ca 0x17043dd81a90f72 0x62c1294973847a 0x18d43d8869d09ee) (w 0x261438782e105ce 0x2f41da85c10996 0x5bc3cb8779089e 0x27fe3d4814d02d6))))) (q (q (q (q (w 0xb9c0c9850d09dd 0x162c29085370f62 0xecc2644a018b82 0x1c343918a010f6e) (w 0xabc12e86a70c7e 0x25cc4ff87990926 0x84c108820d02aa 0x171411e879f036a)) (q (w 0x13f402681a9030a 0x104c18987a909f6 0x17044fc87ad0822 0x26ac3d587bb0f42) (w 0x247e48f84ca82ab 0x13aa0aac1550f45 0x6d24b9c1930a1a 0x27fe30f89f98422))) (q (q (w 0xf4c3d68a018822 0x2722501c04d030a 0x10043db86f3130e 0xcd419b85c70b1a) (w 0x10442e4831b0f5a 0x187c30d84810726 0x1e8c0da8211041a 0x1340c2830705b6)) (q (w 0x554501844d09f6 0x261e27e89ab0f56 0x27262ea89f90c35 0x261a501c04d030a) (w 0x55450187b90b72 0x55627e89ab0f56 0x261e026818513f1 0x1f924d5c969098d)))) (q (q (q (w 0x58c4f44a038576 0xf4c129878b0d3a 0x2e422685b90b52 0x18dc3b185e893d3) (w 0x27a4502c3eb0dd6 0x6d4109820d011a 0x13cc0c5852106e6 0x11342dc818509ee)) (q (w 0x10044354a078172 0x20ca504c59d047a 0x1f42505c86f0326 0xb3c0a8816b1252) (w 0x2e40c281b5041a 0x944141828f1416 0x19543518a0904a6 0x18fc31a863b0de6))) (q (q (w 0xfac37386e90dde 0x242504c0b90b72 0x8340c989e902de 0x22f40da883d0426) (w 0x6145038a0907a6 0xa0c16749e9889a 0x17b4504c151140f 0x18fc386875d098e)) (q (w 0xf4c2e384010de6 0x11342dc884b10aa 0x12ec4f481b5041a 0x108c19c8335066e) (w 0x17242ed834f0822 0xe4c4c3861b0a3e 0x12f418382db0902 0x13ec27e804d030a))))))) (q (q (q (q (q (q (w 0x132a4c3c3e302aa 0x261c4ff49e98766 0x261e27e804d030a 0x282e2c681f10b11) (w 0x564483896b098d 0xc6c1c989fe941b 0x61416d88ab083e 0x104430f49ff809a)) (q (w 0x28462088618941f 0x284e02681851401 0xe4c50ac2bb0c3d 0x284c4ff4a178636) (w 0x13416d8a1693ff 0x285250bc9ff07f2 0x18ec37d84030902 0x171c0d482630d5e))) (q (q (w 0x8f44294a1581be 0x1bec31d86af04c2 0xa9430f84810806 0x21a42e380df142a) (w 0xc1c50b841f0352 0x100a50ac4fd13fe 0x171c49a4a1793da 0xe4c2ed84ba926b)) (q (w 0x28544fc861f0c36 0x61425e89ff07f2 0x15424ffc4fd009a 0x22d2505c5891416) (w 0x285620f83370b1a 0x27fa50cc20d0369 0x7724c3c155130e 0x6140da49ff8bba)))) (q (q (q (w 0x22f40c988549437 0x1a240e3818b09ea 0xecc19886d30c76 0x230c2a780630a1e) (w 0x744106858d107a 0x226c1a4838b1436 0x22ac460841f0636 0x1340d4830705b6)) (q (w 0x28762f184fb09fa 0x37c0a889a50fc9 0x241c20184c901a2 0x18fc31b86f30e22) (w 0x143c19886cb0d9e 0x12f418383b300c6 0x28864f68260943f 0x288e06f823d0806))) (q (q (w 0x21a4512c41f10cd 0x122c5118833143e 0x1b52513c3070b86 0x143c35883310c7a) (w 0x22a413083b300c6 0x107c2e380df047a 0x289c42488b910ee 0x122c50f4a27860e)) (q (w 0x289c4a4883110c2 0x170c2458a22943f 0x23b4439885d144f 0x285418d838b0b1a) (w 0x84c108820d143e 0x61418382db036a 0x2412514c04d0352 0x247432a490581b2))))) (q (q (q (q (w 0x28b638b86d29457 0x28a2517c3310d12 0x197250eca1d09fa 0x28a607d865d8c7a) (w 0x27ec3e74a318ed2 0x8f44fe899b0fd6 0x21a442982130422 0x104445c85cb036a)) (q (w 0x6a40c28a1d082e 0x28764c38155009a 0x71a519c3b90991 0x2172517c50d145e) (w 0x28d629085230b16 0x1f1251bc2e707cd 0x25b43b14a398166 0xb842f483871477))) (q (q (w 0x16e427a84f70a42 0x17b42d083ea947b 0x18dc31d87630dde 0xa51fc69f0d46) (w 0x242a314c62b0c52 0x16e451f462b8506 0x64c51e88dc947f 0x1bac1f54a418316)) (q (w 0x9443b185a90c6e 0x290e2dc8a3f0bda 0x2372522c23d10ed 0xc4c45482e709e6) (w 0x148417083d3118e 0x1bbc2f483ef07d6 0x1a8c31b863b0ec6 0x291452082530d3e)))) (q (q (q (w 0x16d2520c0b90b72 0x1c2078a45932e 0xcd41b682ff0846 0x64c46e84f509ee) (w 0x18ec35182530316 0x168c2e483eb0dde 0xf8c02682db0b42 0xe1c4eb832c948f)) (q (w 0x292e0b5814c9493 0x12f44248a471481 0x261c22685b909f6 0x290650e81550172) (w 0x21aa523c3370b11 0x1b9c31f86f313a6 0x16742d4823d07d6 0x293622685b9060e))) (q (q (w 0x62c27c89d51179 0x17a412985210a46 0x18ec37987630d46 0x1bac377863f0c6e) (w 0x11342dc83eb0dce 0x13cc45e46eb8b96 0x22f2527c5210a46 0x29460c58193147a)) (q (w 0x1d8c31b869f04a6 0x1bac1e98a4f0bd2 0x1bae2e5844d0b72 0x170c1f5895313a5) (w 0x1bac4614a4f87a6 0xfbc29082e1148e 0x18ec3b186ef0bd2 0x94c34f86a30c6e)))))) (q (q (q (q (q (w 0x13f41898a4d14a2 0xc1c2dc8a4f09f6 0x108a34fc44d0b96 0x1bbe1f186eb897a) (w 0xb3c2f481511461 0x844106858b0a42 0x27e64fc82ce948f 0x1ba412985a907d5)) (q (w 0x8744fc4a4d8d3a 0x61407d81c302a2 0x83416749f98352 0x5cc0da8a518422) (w 0x17403187cd0f0e 0x18d432a868313f2 0x16e40268185149a 0x172c521828f0506))) (q (q (w 0x2e4520869f089a 0x23624fcca1d02aa 0xb8429083b309f2 0x1c441f785e90996) (w 0x18d431b86e90ebe 0x291c07d86550cae 0x54422685b900c6 0x28f444f81b514a2)) (q (w 0x1a7c4fc818b0326 0x1340c28a430506 0x2e422684fb09fa 0x29042e58a1d02aa) (w 0x27f44fd87e087df 0x20cc1098211047a 0x290c14787c3036a 0x293c1f7883d0822)))) (q (q (q (w 0xc1c05c8a410b96 0x16e402681a9030a 0xfbe0aa8a1d089a 0x16343f183a113cd) (w 0xd2c21d89c5029e 0xcc4cb85b50bc2 0x83442581a1000e 0x7640ed82130422)) (q (w 0x178c0c281b503a2 0x16341b485508d3f 0x143419749f98b16 0x87451a84e693f7) (w 0x1a241f381c90b4a 0x18d431d86e90e4a 0x143419786cd0da6 0x2164173883100c6))) (q (q (w 0x1c9622685b90352 0x17a4290869f09e9 0x16e43af88610b96 0xe842c649fd889a) (w 0xb841b6832d0a9e 0x76c10684f509ee 0xc1c0da869f03a2 0x1a7e2f1804d030a)) (q (w 0x218251ac10b0291 0x1b3422680630d3e 0x104420989fd0c6a 0x12f41f18423081e) (w 0xfbc18e83070e4a 0x13ec4c38a1d02aa 0xfbc418804d09fa 0x294414185ec8d3f))))) (q (q (q (q (w 0x18fc0b5875d036a 0x2cc37987e30f8a 0x122c52789d3141a 0xc4c42a83d30b86) (w 0x1340c2830710a2 0x1c962e5844d0b72 0x21824e9c05d01f1 0x28741f7869f0e4a)) (q (w 0x27ea1f7c155130e 0xb9c42c469f80c6 0xfa439d472590a2 0x21bc1738866930f) (w 0xb8427b872493f7 0x28361ad85e893fb 0x1ac2345c63d0d15 0xa9430546b18c7a))) (q (q (w 0xecc2878330943b 0x94a523c0631483 0x772529c0b9047a 0x5243e282130216) (w 0x6140a8815f029a 0x18f631e86a494ab 0x295e17782e9113d 0x17a24e1c9c3039d)) (q (w 0x26cc2654a598a42 0x297605c8a4c94b7 0xe1c0c582e109ed 0x297605c86e914ba) (w 0x16e451fca3f04a1 0x1a4634881ce94bf 0x16e42cb859b1409 0xfac2d085e894c3)))) (q (q (q (w 0x298e2dc86e70eba 0x16e42d185a91409 0x299e2cf84e694cb 0xd1a534c50d11b1) (w 0x16842f646db8db6 0x18d4374875f07ce 0x1d0e3a287428ebf 0x132c2c18a6b8e26)) (q (w 0xb9c284832a94db 0x28462ea8a1094df 0x1632538c8a9114e 0x2182539c1851432) (w 0xa845284a758172 0x5440af87dd13ee 0x3ea4fbc8e9030a 0x1b4431c865914ea))) (q (q (w 0x2124031850d065e 0x23bc46e82e713ee 0x29c4500830705b6 0xc4c27e804d030a) (w 0x284c4774a01862a 0x1c5224a1389fa 0x15041a782ff0bae 0x13416d84f509ee)) (q (w 0x1d8432a4a4591d2 0x29de07d8a758d3a 0x21dc2e080b914a6 0x18c522818b10c2) (w 0x284420789f71092 0xb6c5008a1314e2 0xc4c1f184fb09fa 0x7cc0d049f7862a)))))))) (q (q (q (q (q (q (q (w 0xcc17f836b0c02 0x240c3664a0189e6 0x68c0e881b49423 0x6145008a13830a) (w 0x1c4cb4a0187c6 0xd3c2eb85b50342 0x14640fb8a130a82 0x1340c282db1402)) (q (w 0xc5418984fb081e 0x28064c98252932f 0x94a509c9030d05 0x2462522c5c10172) (w 0x29c62e280d7055e 0x196453cc7450da1 0xb8427b87d494f7 0x29bc265832d089e))) (q (q (w 0x195c31b87110766 0x195e32c86390da2 0x91a51cc0b91471 0x29ec07d409f813e) (w 0x29fe0ac8a7094fb 0x29560ac8a550fc5 0x28e43f181730299 0x295426480fb0926)) (q (w 0x1a240e482270f06 0x18e431d87110cb2 0x1b3c36886d30c6e 0x20c428780631482) (w 0x3ea31bc3b30352 0x17c3c046398cae 0x5ac31c865780c6 0x1f8231cc14d02de)))) (q (q (q (w 0x2902368c83314e2 0x18e4368806314fa 0xa843de46398172 0x57c0ac8a51029a) (w 0x84431b863902a2 0x6d40e881db0426 0x61418384110826 0xfbc4fb84fb009a)) (q (w 0x1fa231bc99702aa 0x18e60a88159029a 0x113c07d88f10995 0x1e1c3e6805d0772) (w 0x1fa40a6816f02d6 0x84c108863914e2 0x21440da88670172 0x1340c284110826))) (q (q (w 0x150c27a4a559072 0x2a063b08a5c94fb 0x2a0e2e280d704c5 0x27dc189863714a9) (w 0x1fa231bc15507de 0x214404f8a71029e 0x14f41a785d70b6a 0x84410686390b16)) (q (w 0x6d443381d90426 0x104c20788a3030a 0x13416d88a50822 0xc5418984fb09fa) (w 0x228e0c886768c73 0x34c06d8193031a 0x9845228251050a 0x5ac353869d0fb2))))) (q (q (q (q (w 0x19540a6863f0c6a 0x29c407d87f50ca6 0x171441288df111a 0x295611e80b90b82) (w 0x5440ac814d0fe9 0x2114031885d14aa 0x29c43f84a5590e6 0x20c24fec2e713fa)) (q (w 0x27f44fd46d18da2 0x54436880631492 0x17dc1518a511472 0x27c21e814f087e) (w 0x76c0ec830705b6 0x6140da82110426 0x175c2da85d7009a 0xe8429e8537069e))) (q (q (w 0x104c52a8a730b16 0x13f40d482db0822 0x84c0ed83150626 0x6140da820d0422) (w 0x265c31b8639009a 0x13ec0aa83ef13ee 0x259c32a42a3881e 0x189431180028bef)) (q (w 0x18960b789e48c47 0xf3c3128a7f0fed 0x162c2c689f90a72 0x7441098211041a) (w 0x21d420881b510be 0x13f40268185097a 0x23944fb83150626 0xabc541420d91d6)))) (q (q (q (w 0x18de0c988a28c4b 0xaa406980db03ce 0x974130890b14a6 0x18fc31a86a70d3a) (w 0x170411e86cb0d9a 0x211c42f80631482 0xc4c45381a9060e 0x834448882911c6)) (q (w 0xa8c4fb88750b8a 0xfaa106c15507de 0xfaa151c6350dd2 0x243434d4639889e) (w 0x37c52984070d3b 0x1b462e083d30b8e 0x1964343c7450d0d 0xc1c36888748dd3))) (q (q (w 0x24a449584068da3 0x228e1e985c701be 0x12fc46d8a810de9 0x288c4518193080e) (w 0x21d442385c701be 0x13ec0d483070da2 0x170410688c507a6 0x1b460aa885f0172)) (q (w 0x8f4472ca21080d 0x29124cbc5c701be 0x29943b489e58c7a 0x147c4ff49f78bd2) (w 0xfac2fb80f493fb 0x5ec0bf8a4493ff 0x2a0617083e694ab 0x1b42541c0db01f1)))))) (q (q (q (q (q (w 0x56448246d187de 0x29340c988bc920b 0x293605c85c114ba 0x186a52ec10d069d) (w 0x61450c4a858baa 0x2a1e1e989d49433 0x96e131859d04b5 0x96c1528a8510c1)) (q (w 0x101c37d863b0d5e 0xf4c06f85c7132e 0x98c4e488c684c7 0x2a12131c1a9030a) (w 0x6140da88770422 0x3643f2426384c6 0x5440b580f51393 0x27d43e382a114a2))) (q (q (w 0x1b9c0da884b0172 0x2a1c379863f0ca6 0x98c0c2886b07a6 0x2a26183804d09fa) (w 0x2a2e150816b14a1 0x2a2c51c86390f89 0x98415785950fc6 0x18ec37386af1262)) (q (w 0x288c37986fb0c7e 0xf4c06f8a870916 0x1e2a31cc5c50352 0x174240814d02de) (w 0x3d407d84c701a2 0x18d43f686550e1e 0x113c0af8a4d14e2 0x54453846358172)))) (q (q (q (w 0xa845458a510fda 0x20f442a86350fa2 0x6d410982110c72 0x1b441318a89030a) (w 0x13f40268307041a 0xc6a106c15509f6 0x29d41294263883e 0x28541c5831a89f7)) (q (w 0x18d616d85750b1a 0x288c4dc848b11d9 0x217418d85c70726 0xc1c16d8a1510e6) (w 0x22aa31cc3f90c6a 0x230a368c313083e 0x18da31ac6390c6a 0x34c06d82a9044a))) (q (q (w 0x98412e81c9038e 0x18fc31d86a70d12 0x171452086cb0da6 0x18de11e80630a1e) (w 0x21ac42a889b118e 0x220440988bf107a 0x105c20f8635143e 0x28ba31aca85060e)) (q (w 0x162c1d089450326 0x18c31b88b514e6 0x22e451386d11132 0x22c441d886910a6) (w 0x2a1431a880f10fa 0x28640da82130422 0x1340d48185060e 0x178c106815509fa))))) (q (q (q (q (w 0x18de2e38a228c6b 0x3e231cc5a9080d 0x2d407d463b80c6 0x64c28681c68c7f) (w 0x8341f788b68da3 0x289c43a420d8c6a 0x42409646d3918a 0x2856038808e928b)) (q (w 0x132232fc7590cbd 0x3e250fc40312d6 0x122c4244a2394f6 0xaec3fb4a27907a) (w 0x23bc31b861f091a 0x23140d486d310ea 0xe4c18a83ef10be 0x18d40aa84fd060e))) (q (q (w 0xb6c20b826282ab 0xfbe514871884c7 0x134106815504c5 0x1a9c3b6868082ab) (w 0x18d6086812c841b 0x28fa353c5c711c9 0x1b4e2dd828f017a 0x2396274898107d5)) (q (w 0x261a517c5230bd1 0x82c2d5855b0302 0x15dc143824906fa 0x182447a851103d6) (w 0x1d442f485ed0986 0x1c5c3ae870d0ee2 0x1bdc37d876d0eae 0xf4c5438a4f0de6)))) (q (q (q (w 0x11342e585bb0b86 0x9fc13e85b486fb 0xdf6245837c8de7 0x1bde295828d0bd5) (w 0x1c2237dc96b0985 0x127e24f834712aa 0x88430482550af9 0x18dc42b49558aae)) (q (w 0x10843d7886d1176 0x187c24083930636 0x6a40da8211141e 0x13416d8307030a) (w 0x261e1e98996836b 0x6d24cbc96304a1 0x22e20dac15509fa 0x106420e88c7130e))) (q (q (w 0x234c43b8861060e 0x5540da81a90f76 0x5241cb8a5c836b 0x128e16d84a3029a) (w 0x13f627b836d09e9 0x1b4a4c3c68b0389 0x115c52146d388ae 0x169c2744a0f851e)) (q (w 0x1c9c526c253147f 0x1d8c35e87570d4a 0xda42c546a58ed2 0xc442114a5d8b1a) (w 0x115c49c4a73862a 0x1f40484a878166 0x2a3622b83ea9513 0x2a3e30482550b01))))))) (q (q (q (q (q (q (w 0x4ca548c4df0a05 0x275c1994a9380e2 0x26764ce8726952b 0x254e47c895307d5) (w 0x2a5e031805d0f0d 0x772543c5b9150d 0x187254cc297053a 0xedc3c14a9b8952)) (q (w 0x2a7e2de83ec953b 0xcba550c3950ae5 0x243c1974a119422 0x2a8e3ab8740921f) (w 0x17c2552c49b11ed 0x1d5c3934aa79476 0x26064c084e68e4f 0xfb2547c5cb151d))) (q (q (w 0x2aa618e83d30e4a 0x17aa555c5a30c25 0xc9c2774aad8a46 0x1ca63a28728955f) (w 0x160c367caa30d9d 0x1d1603083b70666 0x2a8e0d483070a05 0x23e2558c10b0501)) (q (w 0xb8427549af935e 0x2ad629b85fa9567 0x38c24d89af1549 0x10c28149af8b8e) (w 0x2a962d6861a8087 0xb841994ab78a0e 0x2aee1db83329573 0xcca318c6310005)))) (q (q (q (w 0x89c3ca4abd80c2 0x1ec0484abf91da 0x2b0e26786189583 0x2b163bc82270f6d) (w 0x22d2563c9fd0c35 0x222564c789044e 0xfb2565c041008a 0xa640ee4acd8642)) (q (w 0x2f45464acf853e 0x137c27f4ad18b82 0x254e1e9895295a7 0x19c256ac7710c11) (w 0x159c4fe46718d7a 0x141a56bc61f0c3a 0x1b0256cc6190b5a 0x273e1798347139e))) (q (q (w 0x27f40ee82bd0c39 0x229c17388da95b7 0xac0fa81a495bb 0x249e1ce8926834b) (w 0x69203bc02d00ed 0x61c12341a58306 0x147e28f85e0848f 0xf8218dc2db0635)) (q (w 0xb6418243e185ba 0xbfe16c82fe860b 0xc0a180c2d90601 0x146c2b9430385b2) (w 0x152628c85488ae7 0x153a2a6c5190a99 0x14642a5454f8a32 0x146628c85508a97))))) (q (q (q (q (w 0x69a0d0c1830341 0x60c0d141a78306 0x27e13e809e8347 0x14d213ec51b1541) (w 0x144429945358a22 0x6c60be81b08a67 0xbd20d7c17d035d 0xb4417942f585a2)) (q (w 0xc3e169830e85e7 0xbc2186c2d30619 0x144c2ae42f185a2 0x156e289855a8aa3) (w 0x66a26ec51509b9 0x5ec0ce419b82f6 0x15762e08a52833b 0x2a322f0c5bf12e5))) (q (q (w 0x171449849738b72 0x283e05e8a0e9263 0x128a352c5bf0d49 0x16dc49244a382da) (w 0xe0e24c8382924b 0x28124dec5c51379 0x89c3a24a058b72 0x19de0bd86768e8b)) (q (w 0xa317c62f0005 0x18b400146278c4e 0x18b6322809a8007 0x26a322c6470135) (w 0x1a340e7409b8c92 0x192634781ce8c8f 0x9c20e7c693039d 0x1b5c1a342718d66)))) (q (q (q (w 0x1a3e36c83468d1b 0xd1a349c6dd068d 0x1b841a346b38dbe 0xd8e3718362868f) (w 0x10ba1c4c6e50711 0x1bfc21746d78e02 0x1b6638e84dc885f 0x137236ec72109b9)) (q (w 0x1c7c26e46df8e36 0x1b863a685aa89bb 0x16aa371c74f0b55 0x1d442d546e58ea6) (w 0x18b63b6862c8b57 0x19121c4c76d0711 0x1d841b146458ec2 0x1b863b086e086c7))) (q (q (w 0x196a371c7570dc5 0x1c5c337465b8e2e 0x1b5e38b86d68cdf 0x191a04dc6bd0135) (w 0x1d6434646478eb2 0x189e3ad86268d1b 0x1a3a324c75b0c91 0x1d6c36f468f8eb6)) (q (w 0x19363aa864c8d7b 0x19f233cc7550cf1 0x1d54360467d8eaa 0x1b1e3aa86c68d83) (w 0xa36cc7550db1 0x1ce40e740038e72 0x1a4e39c8692839f 0x18ba332c70b0cc9)))))) (q (q (q (q (q (w 0x1c2c359462f8e16 0x199e35d86668d67 0x5a16ec2dd002d 0x201c00b42d985b2) (w 0xb6e16d80168d77 0x5a16fc2df002d 0x222c00b46df906e 0x1c0643d80168dff)) (q (w 0x5a385c87f002d 0x225c00b47179126 0x1c7644780168e37 0x5a38fc883002d) (w 0x1e9c00b472190ca 0x1d3644380168e73 0x5a3a7c84f002d 0x541a740178f96))) (q (q (w 0x1d46404834e802b 0xd3a005c00b069d 0x208c3a840118022 0x27e0c3809e869f) (w 0xb7a0c3c1790d75 0x60436e42df8312 0x13760c084dc8d77 0x1b6235ec1810d79)) (q (w 0x1ff436f46d98302 0x1b7e40e86fe8dbb 0x1c2a37fc80d0e01 0x20ac38b47019022) (w 0x1c5e417871a8e17 0x1c7a38dc8270e39 0x2014390471d902a 0x1c863ce87388e3f)))) (q (q (q (w 0x1d3a39cc8190e99 0x1f0400b474d9002 0xe0e2e18382802f 0x29323a2c50f0e89) (w 0x64c277474f8326 0x90411f89c28ea3 0x1d4e12682510322 0x93a3aac90309d1)) (q (w 0x1d8c31e8727147e 0x142c29185eb0ed2 0x2ab23abc5bb0326 0x1ac412f47598b6e) (w 0x17f23b0c7770eb7 0xc2c314476d83f2 0x1e9e202840307b6 0x1f2e46e82e71151))) (q (q (w 0x160a403c93111f1 0x1741dc81cb138e 0x1ca42744809844e 0x93c2cf86a11047) (w 0x64c2df850b0eae 0x1d5e3ab85a30a46 0x172428385530c15 0x7ec04948378b5a)) (q (w 0x13a42cf85e8909f 0x21962db8903123a 0x21ee1eb83d51381 0xcca43fc0b3070d) (w 0x2cc4c248838766 0x17dc1c34887889e 0x2cc447c0fb1117 0x296c1994893889e))))) (q (q (q (q (w 0x259c4c98250912f 0x7c434b499392e2 0x297a34bc6010bfa 0x18724e0ca430b46) (w 0x8b40ee49c38baa 0x34c3144a438466 0x263e242898e949b 0x294e1d383af068d)) (q (w 0x131a52dc0af01f5 0xf7c4ec4487890e 0x1d224ecc5d7095a 0x5cc3e34a5f8cba) (w 0x1ccc29a4a8d8f0a 0x12fc1f545358d66 0x2a86122825e8e67 0x11041f34aad81a6))) (q (q (w 0x2b8624284c695bf 0x280c43b4ae38882 0x121e22084869407 0x2b962fd83710a99) (w 0xfac2d4859b04bd 0x195432989671226 0x97a573c0d701ea 0xaec4e14ae98b52)) (q (w 0x193a576c4b515d7 0x1114570464f8006 0x2b8606b80f8888b 0x15fa577c3710bf9) (w 0xb9c1994a5f94be 0x6b41304af180c6 0x2c008871695e7 0x1a4049471791d2)))) (q (q (q (w 0x19c560406980de 0x2bd6290857a80cf 0x22257bc2bb059d 0xebc2654af980e2) (w 0x293606d8a4c95f7 0x1df60b9816b0ef9 0x24ba57ec0d704bd 0x1c6438686b11276)) (q (w 0x2bfe22684ca925f 0x2192149c6b50525 0x1ae2580c523089a 0xac613282b1039e) (w 0x17a235cc2a5059d 0xb441f34b038a2e 0x5ac57b4b0585aa 0x2c264a382ce960f))) (q (q (w 0x1a62585c55b0c11 0x13ba586c22b0c8e 0x18c43614b0f8042 0x2c46168802105e2) (w 0x1a7a115c6990455 0x13a234fc2d305a2 0x80c12e4b138a2a 0x2c0e2888b028407)) (q (w 0x17a258ac16f15ed 0x2c5e297835314ce 0x3ea062c64f0189 0x21ea327c057016e) (w 0x2c141f5838705da 0x1fe40b78b08960b 0x2c2641788e90f2a 0x71a58cc55f0b19))))))))) (q (q (q (q (q (q (q (q (w 0x6545874b1b80c6 0x2c761d186da961f 0x29422d4b1f8756 0x1a4c31487070152) (w 0x14fc4a3445b8db6 0x145c28986088d27 0xf961f28b108e0f 0xcc2590c55f0c3d)) (q (w 0x14445894b2380c6 0x14c40f185ea9627 0x2c9e53385ea964b 0xb62594c3a30661) (w 0x27445924b2b8066 0x14454145318a62 0x2a404c83ea93a3 0x5400886de8133))) (q (q (w 0x15c0e54a838016 0x6e41304b2d832a 0x2cc62af8504965f 0x2caa599c16b0221) (w 0x8e43c24b2b8306 0x1cdc2ad4b3590e6 0x2ce6247860c966f 0x2cee288851509cd)) (q (w 0x23a59ec0d704c1 0xe7a59fc07f077e 0x1fc1df8561062a 0x8d4167439f8966) (w 0x2d0615d816b15ae 0x163a5a1c73b0ab5 0x1c72349c2cf0d26 0x230400a800b0022)))) (q (q (q (w 0x26ce4d983329183 0x183a4dac9b50995 0x2b5a307c6110b2e 0x29e4199461191fe) (w 0x23fc5634b458cb2 0x139a563c235045e 0x5bc167499d933a 0x5bc3494b478472)) (q (w 0x2972349c2390796 0x7942744b498abe 0x157c5638b489697 0x2d3615686949693) (w 0x7725a7c5530c11 0x176428184ff042a 0x18042fe853f0b5a 0x246e4dd891a96a3))) (q (q (w 0x17642fd46258c4a 0xdee1bd84c696a7 0x2caa5aac2e1065d 0x2c1804b2b8022) (w 0x18642d6850096af 0x16b427f4b598abe 0x2d642af81550c32 0x123c24286b296b3)) (q (w 0x3e448a825a96b7 0x123c24286da96bb 0x2b7e1ea8ade96bf 0x1c5e47480150e2d) (w 0x23a62b083150a09 0x2d8645c84b50fd5 0x2d8e45484b50fd1 0x1f9e44a84b50fcd))))) (q (q (q (q (w 0x29a2079c65b01e5 0x1ba407c4a698a1e 0x2d9621f84c68dd3 0x7725b3c44d098d) (w 0x17b25b4c235045e 0x23c42644a319462 0x140a5b6c0fb16d7 0x3e25b7c4150b62)) (q (w 0x26cc2614b7196d6 0x113429189e29367 0x240c2734b738b7a 0x54008871a96eb) (w 0x294c265471b91c2 0x24be2e2892e96ef 0x4a25bcc5cd0bd1 0x85450d4b7b821a))) (q (q (w 0xfaa5bec50309fe 0x25d25bfc4c712d2 0x25643044aef95de 0x18225c0c4c712b3) (w 0x12fc2f44b838b96 0x8c403e808e970b 0x159c15f861a970f 0x28ae51585e89713)) (q (w 0x15ca5c5c0d70fd9 0x14bc2734b8d871e 0xc025c7c5b705ca 0xdec265430186da) (w 0xb44195887886f7 0x2dc1c34b9185a6 0x6d42804b9385de 0x180c5cac4ff036b)))) (q (q (q (w 0x2e6610782ce972f 0x11f623f834b08f9 0x11fe0b183b50991 0x5240a382170109) (w 0x85e1f085b4810b 0x2b1a5cdc5370bf1 0x14bc2f84b9d8abe 0x10e0208042973f)) (q (w 0x25ae263896b0809 0x29ae2c08a6b0995 0x2e8631186bf05e5 0x101248fc91f0be5) (w 0x55428046fb8df6 0x2e962a98ba389fe 0x186a51bc5bd146d 0x137c27a4ba78ada))) (q (q (w 0x2eae26f84f29753 0x170c47a4bad8a42 0x21fe173887e975f 0x2ec6150847512a1) (w 0x154c5d9c4df1745 0x2ede2aa8608976b 0x1e9c06a80dd0c61 0xe225dcc6db068e)) (q (w 0x24342aa83090706 0x2ed430443839276 0x95612a857a8713 0x182a5ddc5c312a5) (w 0x17c55d4bbd976a 0x2f063658330977f 0xfb25e1c3c70b1d 0xb9c1c346338c66)))))) (q (q (q (q (q (w 0x120c1ec896a978b 0x10a41f54bc78886 0x5fc12e4bc9884a 0x37c2034bcb82fa) (w 0x2f3e26f85b4979b 0x3d2449c15f1125 0x57c227888b9116 0x2c407a4bd18166)) (q (w 0x2cc227838697a7 0xb541698bcc97ab 0x25ec1284bd78b8e 0x187c10d814c97b3) (w 0x18662af861897b7 0x18025eec1f70341 0xa842fe4bdf8542 0x175414f85fa97c3))) (q (q (w 0x1d6c37e4be38a86 0x2f962b68a848eb7 0x261c3964be7857e 0x2fa631e872c930f) (w 0x4ca5f5c92b01e9 0x1a6c1284bed82a2 0x2fac2054bef8e96 0x213406f815f0162)) (q (w 0x102e16a82d30f4a 0x187a5f5c23d15f9 0x27ac2d54bf18ad6 0x2fae1578bea97e7) (w 0xb5411e85bb0b55 0x2fd62e585c505ae 0x21f45eb80b912b9 0xb5420c841d1102)))) (q (q (q (w 0x18f4129495d85a2 0x19be33786ae97ef 0x13fc0d983990ae5 0x15140d04bf98a06) (w 0x2ff62a9850497f7 0x22143d2895d1099 0x25742e0884c92bb 0x2232375c87d0dd6)) (q (w 0x11d415088890ca2 0x20d43e485e1148e 0x21345fa88910816 0x1be44f5890314f2) (w 0x1e9424589d50dea 0x21e4375841d110a 0xb5c16882d505a6 0xfb2205c8810b8e))) (q (q (w 0xb4416a85c10172 0x259c375c84d0bc3 0x25762d68b968f93 0x161c1674bff8c36) (w 0x4f4337825e9803 0x300e11e86e08cdf 0x153a5a9c53716a5 0x137c27b4c0583f6)) (q (w 0x302655a8888980f 0xb54605cbd907d9 0x1f2437a4c0d85a2 0x21f43d285c7179a) (w 0xb4c20c841d1102 0x21f2607c86305aa 0x1bd44b3841f0dd6 0x218c3d286eb97ae))))) (q (q (q (q (w 0x24345eb87a49823 0xecc2878b910d96 0x218c41a8c1110f2 0x1b325c8cc0f110a) (w 0x1e941698a470f92 0x303c442841b10f2 0x220420b887d106a 0x256c30747c99722)) (q (w 0x106c375888092b7 0x2252375c7a510c6 0x22245d9855f0816 0x1be453c88350d3e) (w 0x223443183f917ae 0x1bac43c87a50f92 0x3da205cc0f110a 0x2e42f088898bee))) (q (q (w 0x1a7c60488909723 0x1d2c53c8bf50b92 0x1b9c37689890506 0x2e42e085e1181a) (w 0x171416b82d5047a 0x21f43e4888d109a 0x218c2058881082e 0x178637588790f4a)) (q (w 0x2e4406b87e716b1 0x21f42f08895109a 0x22143e4888d082e 0x18c2058881181e) (w 0x218c3d286eb10f2 0xeec2c6440b906a 0x1a7e0b5812c8bc3 0x13ca375c48d098d)))) (q (q (q (w 0x16c43e4c4f717ba 0x218e33e81b08fcf 0x24a243ec1f50341 0x129c13048818172) (w 0x2c00a8700910b 0x15ca446c8b30022 0xab44bb48b3841e 0x172c4914b918552)) (q (w 0x6825ebc5b9089a 0x13cc0f98bdd8066 0x19442fc85ad09ea 0x172c5c046518a6e) (w 0x2fc3184bf5889a 0x543904c09815a 0x1ed63da800b0022 0x37c2e384a704bd))) (q (q (w 0x772606c90d1226 0x17f42fc81f904e6 0x1f6423a88b484e7 0x1c6a607c0b10172) (w 0x2f4a38dc8e10016 0x118c38d48e182a6 0xa3c4d04bd388e6 0xa342f649a18b96)) (q (w 0x16b415085fa9823 0x394579819a9827 0x1a54348862f0cf2 0x305e1bc830c982b) (w 0x38c35789eb11f1 0x26d260cc5c7126a 0xb9c27549b58766 0x6060c0817b1837))))))) (q (q (q (q (q (q (w 0x3ea4b7c96f0809 0x540c34c1d80ba 0x9820c3c00b0022 0x164c2024c1f81be) (w 0x308e2af8a849843 0xbfa612c9bb0c15 0x1d543414c2786da 0x5fc0be8c1e9853)) (q (w 0x172c24586089857 0x30be2268938985b 0x27e2618c33509ed 0x57407d4c338abe) (w 0x30d61ca831a82bb 0x118c0c34c378a02 0x2c6a0c3c81f08e6 0x1fec58dc17b02fa))) (q (q (w 0x1ab4343841f1016 0x5fc0be80df04c2 0x251c0c38a929873 0x2ecc3ef877f0ac2) (w 0x107440b815902c6 0x209410e8151059e 0x143c0e180f91036 0x5f43fd80630a1a)) (q (w 0x61e0bd881f02f2 0x30e40c3841f1015 0x1abc3df86870cb6 0x28c05882830d5a) (w 0x37c129824f04c2 0x5fc0be879b1006 0x203c3ff85bb02f6 0x564375418792e2)))) (q (q (q (w 0x15962b285e08dd7 0x5fc0be8c1f1005 0x5fe3cd81870d52 0x30aa0c3c55f172d) (w 0x1ffc0bd855d12c6 0x200c3cd817f0bc3 0x1dfe1528bca82ff 0x15323efc2831319)) (q (w 0x2bea4c6c37303f6 0x17843cd4a938896 0x11bc2fe45e19006 0x194423a87be95f7) (w 0x3dc412881b0162 0x2c6c031850f0a1a 0x1a1c32d841f1016 0x30ac06f86ad0d5e))) (q (q (w 0x1ffc401879b0ff6 0x5fc41485e1101e 0x17861f98baa82ff 0x200a414c567159d) (w 0x6020bfc17f0b8e 0x1dfc16741818a1a 0x158c4168a990b8a 0x1efc26f8bb3030e)) (q (w 0x70c0a8815f043a 0x604031881b01f6 0x106420d88171016 0x204c40f817902fa) (w 0x2e42e087fb02fe 0x1ca4343869b1226 0x1574351865b0d42 0x1ffc3cd817b1006))))) (q (q (q (q (w 0x5ee52a87fe82f3 0x204c0bc8417101d 0x105c409417982fe 0x11344e0417d82fe) (w 0x202c2878b1a8303 0x5fc409841b0f36 0x1a843438179104a 0x5ec40741798ff6)) (q (w 0x5e63cd817902fa 0x131a0bdc03305fd 0x25e208fc11f0236 0x147c2da417d8542) (w 0x5fe379809f021a 0x1b6226ec2d709b9 0xb5c35d46d985ae 0xb5e16b86bc8d77))) (q (q (w 0x2c5235ec3731809 0x16fc3a8477f8472 0x1e6e2db8b248ea3 0x2f323dfc5d515dd) (w 0x16ec4d047fb8b8e 0x200e2e089928fff 0x1d7a405c50d15e1 0x144429a475f8b72)) (q (w 0x203e2de89e28a6b 0x221a3a7c5bf0e9d 0x16dc593481382be 0x206e2db8b16902f) (w 0xe0a298c1e10a61 0x171c44243838932 0x20962e1896e903f 0x32e0658007019d)))) (q (q (q (w 0x2d22067c5c31859 0xd5440d434d869a 0x14c62db85309037 0x4ba1c1c3a50705) (w 0xd1a416c36b06de 0x2c32442c4410896 0x221e0bc8287051a 0x1ea24b7c0151655)) (q (w 0x4ca4bcca97137e 0x1a424c9c601131a 0x7ac10582650db2 0x2c0c2f48baf0c12) (w 0x27ac48e86e10eea 0x91407088f90dea 0x5e41e985b90b8a 0x82c13286909343))) (q (q (w 0x17a45d7860903d6 0x27ac48e87751606 0xc2c07284070dea 0x102c325864d0c46) (w 0x2d32326c1790b8a 0x17a45d781eb04ca 0x27ac48e87751606 0x1a424dfc1790dea)) (q (w 0x1d7438385e903d6 0xab4370874b0ede 0x5e42e2825704ca 0x30408c86d69383) (w 0x1b845818249068e 0x18343b78775123a 0x100418486bb1382 0x18a43178631137e)))))) (q (q (q (q (q (w 0x171420580e501be 0x402060c1790c9a 0x1554359842f0232 0xab4323872f0a66) (w 0x2ebc30481eb04ca 0x1dd43328b030bd2 0x27ac4d689bf123a 0x268406088f90dea)) (q (w 0xf4c2dc85c50816 0xb8c17482e7135e 0x1aec3a540c182f2 0x38412b86310203) (w 0x10042028baf0616 0x1714205890d1276 0x3041f5411982f2 0x4643ae86e70bda))) (q (q (w 0xf4c2dc82e705d2 0x1aec291855a8183 0x7ac2d583e90e76 0xc2412b8265055a) (w 0x182438385e90bda 0x1d9c2008405175e 0x1b9c4c4890d1276 0x16e42e280c107ce)) (q (w 0x94a060c17907a6 0x2a541f341198332 0x95e1e982e70493 0x932326c1791741) (w 0x10fc14183eb12f6 0x180236bc5f90bf6 0x243440f49a186da 0xdac0bd481f9226)))) (q (q (q (w 0x2fa427549af89ea 0x23e24dfc5bf04a6 0x25ca495c0f51256 0x168c2d485ed1476) (w 0x99c12e49738b72 0x37c07b425d84ca 0x235e46b8a829383 0x3ec07c80971621)) (q (w 0x219438749e382f2 0x127252ac52313d2 0x139a24ec68f0e12 0x16942c982e50a4a) (w 0xd1c22383e68d1f 0x1c260bc86310c9a 0x2a0e070824504c1 0x259c22a8a0d07cd))) (q (q (w 0x7840ce4a95923a 0x124c24688c6833b 0x1fb424587f895df 0xabc3b54aef95de) (w 0x1362578c0e30936 0x130a58ac3c108da 0x1602213c4270852 0x2eda214c2010412)) (q (w 0x2a6a58bc5a10b36 0x240c3a74a9b8576 0x14d2592c63d1637 0x7962bd858103ca) (w 0x14d62e884950c11 0x125e06c84970809 0x2422593c6c90619 0x16c41fb4909847e))))) (q (q (q (q (w 0x13241aa84c69657 0x1d4e0bc875286ab 0xa311c1790c45 0x5e4313400382f2) (w 0x21ee0bc887a8c4f 0x18a2318c1790c61 0x5e4317462982f2 0x1a560bc86948c5f)) (q (w 0x1a421f4c17907d1 0x5e4323469182f2 0x19260bc86488c8f 0x1e9a0e7c179039d) (w 0x5e458247a782f2 0x25de0bc8976960b 0xf92586c1791619 0x5e422d43e582f2))) (q (q (w 0x3160bc80c488b7 0xac2588c1791621 0x5e452642b182f2 0x2d260bc8bb8949b) (w 0x30225a6c1791721 0x5e460a4b9182f2 0x2e8621884ba82f3 0x2eaa5dbc3a10b1d)) (q (w 0x2ee629b84df135e 0x6ba5e5c4170f59 0x1a525e6c62f0cfe 0x2f2c3d54c058c5e) (w 0x22f40c9883c9813 0x19063118640982b 0x307e43b89b910e9 0x24aa615c3b30b01)))) (q (q (q (w 0x2cc616c5c701be 0x2c00887389873 0xd1a466c8cd002a 0x11943da4c3b8c62) (w 0x10c43da4c3d88ee 0x31060b982ce987f 0xaec3d189350f31 0x30944ef4c43854a)) (q (w 0x26861b589a0984b 0x17ec30085d708f5 0x311e0c98252988b 0x31263cf87a3047a) (w 0x25da414c8291509 0x2c43e74c4b8a5e 0x7ec0fc8132989b 0x284650884e6989f))) (q (q (w 0x3146346870308b1 0x7e60fc81f1059d 0x1b6a073c62701cd 0x30ea629c4890906) (w 0x16cc1404c5585c6 0x37c12f42818b5a 0x13d262bc23d0b8e 0x140262cc4f302f6)) (q (w 0x64c0e54c5b8352 0x140402684fe98bb 0x318628e851b18bf 0x318e36d86c70619) (w 0x31962e5848b0181 0x3e2633c0d704b5 0x2e407b4c6982ae 0x31b632e80f698d7)))))))) (q (q (q (q (q (q (q (w 0x13a2637c52b12ed 0x196c4704987930e 0x72c4d1824e98e3 0x31ce2df8193047a) (w 0x100a63ac0df103d 0x18c55c4c7781be 0x2c9e3188b269573 0x13ca63cc18b09e9)) (q (w 0x1b8263dc4f517ba 0xc1c5204c7d87b6 0x3206070840498ff 0x1fea641c0491435) (w 0x108418d4ae995d2 0x2acc1fb4c858832 0x79c0f584e89567 0x1963208064990f))) (q (q (w 0x72a320c6790d21 0xfa439d4c8980c6 0x54421f81329917 0x14046308a1a991b) (w 0x76e28d851d03b6 0x2e0438c85a313c9 0x18bc33f451b898e 0x318624584c28a3b)) (q (w 0x129c3b04c8f8766 0x28da648c9310ec3 0x93a51dc5e91476 0x942649c1930b7e) (w 0x122c63b4c958506 0x325e11f824e98ef 0x200a443c887161a 0x1cba64cc0b905ce)))) (q (q (q (w 0xbbc275472f8c8e 0x18c1994c9b832a 0x1a440d68628993b 0x173421285e8993f) (w 0x13242218a529943 0x3743184ca3898e 0xa1c2f54ca581aa 0x155c3484ca78b9e)) (q (w 0xd7e1af857a9953 0x19ea655c30b0c51 0x32be0d78cad8c92 0x6ba54ac3d31529) (w 0x11bc5ef4cb18cf6 0x32d607286289967 0x18a24b2c2e712c9 0x37407b4cb7817e))) (q (q (w 0x3943184cb980a2 0x32f660b84009977 0x22141a382ed07cd 0x72c10081b0997f) (w 0x1740e541b1838e 0x330e01f81c69983 0x237a662c5c90c11 0x5d43f74cc78af6)) (q (w 0x6740e44cc982d6 0xc844e7419d838e 0x101c07b837f003a 0x332e0858144939f) (w 0xd6447c8bc9139d 0x273e1e983eb07da 0x73e14a81cf0d6d 0x1ade5a0829d15ad))))) (q (q (q (q (w 0x2b5e17483091875 0x1d2a431c8630d21 0x18c4442426b84d6 0x6c00f81ca9683) (w 0x145c28a874a803f 0xde41c0857a999b 0x87e10f8690999f 0xe04668c5d1068d)) (q (w 0x19da669c60f0c1a 0x19de0c9823d031a 0x1f1a66ac55f15a5 0x8843484cd78542) (w 0x111c36d4cd9844a 0x88c10f4cdb88aa 0x80403281c6843f 0x1e943148691043e))) (q (q (w 0x325e1438c968447 0xfac1f683590c99 0x1ee4567895099bb 0x88a66fc1db0f3a) (w 0x308a111c1e304ba 0x338642e87e30576 0x2b5e171830b15ad 0x71a661c03b1985)) (q (w 0x330c203803d006e 0x21f6015887c9987 0x338e0c6828b0499 0x402672c0e1080d) (w 0x27ba080c25f0c0a 0x1402111c1930446 0xcba302c4df0abe 0x13ca673c30b00aa)))) (q (q (q (w 0x15b44dc4ce98b5a 0x2a860708aa099d7 0x2eaa676c5430341 0x23fa4a1c8591286) (w 0x76c0ee48ff83b6 0x251e0ed894683bb 0xa6a4fcc1db13f1 0x76c4e2429b83b6)) (q (w 0x2a660ed8a98938b 0x282a251c1db0945 0x76c5674a0b83b6 0x2b6e0ed8ada959f) (w 0x1a5a005c1db0015 0x76c521469783b6 0x460ed80109487 0x1a4a00ac1db0029))) (q (q (w 0x76c5a8469383b6 0x2b1e0ed8ac696a3 0x2d5a308c1db0c21 0x76c5b44b5783b6) (w 0x2e760ed8b9c96d3 0x25ba139c1db04e5 0x76c619496f83b6 0x76e0ed88289867)) (q (w 0x2182414c2430e95 0x9aa575c7e315d6 0x25c073426b8486 0x8842c140978f4a) (w 0x20a2073c57b0aa2 0x5c43cc48298b9e 0x2c3a64cef8f5e 0xa4e323829299e3)))))) (q (q (q (q (q (w 0x2d344bb82a70939 0x2c00a871e893b 0x1c2e00a870a99e7 0x1dee0b7816b0ef5) (w 0x1ef267ac307080d 0x332666487d302e2 0x33c267bc53b11fd 0x1b72678c0150022)) (q (w 0x77267cc00b002a 0x2e43d14cfb857e 0x2e43f14cfd9096 0x168c1274cff8f32) (w 0x340e1f486ba9a03 0x1c2e00580110e15 0x34163d780b910ad 0x2f6a683c30b080d))) (q (q (w 0x2f43d04bdb857e 0x341a684ca390f2e 0x148c2774d0781ca 0x1c408581dc9a17) (w 0x343614d8133025a 0x12ea687c1710fc9 0x34464e18a850732 0x2c00a8011002d)) (q (w 0x344e0f98600802f 0x33ca67cc01119f1 0x81c0d74cf38022 0x345e5418aa11a2b) (w 0xd546528379068d 0x3ac05b84c915c6 0x13a2571c2d30916 0x343c4364d198a42)))) (q (q (q (w 0x346e152814c9a1f 0x239621f852111c9 0x18c262ac2e918a9 0x273a68ec0a9016e) (w 0x93a68fc3ed05ce 0x2fc60241e983d2 0x2da41674c05815a 0x115c1478aa69a43)) (q (w 0x30dc2814aa795a2 0x348e13e8500986f 0x1c5447c8ae30801 0x2b8e2e183d313d6) (w 0x33d2692c5630a01 0x123447c4cf5921a 0x126c4034d2781c6 0x27ac4e74d2981c6))) (q (q (w 0x1aa435789670cb6 0xb5e16b8cb09a57 0x2f061c183091781 0x28ba658c54303b9) (w 0x11346324a6794ce 0x34b6107850498cb 0x309a636cc6d0df9 0x309e27b84f50062)) (q (w 0x27fa182c305067d 0x25aa19fc5b9089a 0x14a46374d2f82b2 0x26064c083e698df) (w 0x1f8c698c2bb0c39 0x34be2468d2e9a67 0x243a69ac2a10f89 0x34de2e38d070616))))) (q (q (q (q (w 0x3e2487c90f0ff5 0x10844284b45968a 0x34ee17f89c49a73 0x270c4dc821904e5) (w 0xc1c5484d3d8baa 0x15ac4dc4d3f8352 0x350e218847a9a83 0x27e24c0c2e71301)) (q (w 0x159e54c829d0ace 0x34ce240848d1a65 0x101c24c803b18c5 0x195437a80f711f2) (w 0x14c07b4d4587a6 0x352618384009a8f 0x30ea6a5cca5068d 0x25843a04d4d8616))) (q (q (w 0x196c4c489ce9a9f 0x273e34d86a3121a 0x3d26a8c0df1216 0xe43534d5394ea) (w 0x98269bc30b1a6e 0x2d343054d558352 0x356610382b09aaf 0x2812397c72f0a65)) (q (w 0xf4c2e580cf0aee 0x24ec38784c3089a 0xf4c1f586e712ce 0xb845d64577889a) (w 0x15da6adc57b175b 0x57c4d545778916 0xbfa4d5c9f5089e 0x170460543c18782)))) (q (q (q (w 0x28d615e8a349817 0x130a65eccbd0985 0x273a4b4c3eb12d2 0xf4c4858c0b05ce) (w 0x8f42e380b90b82 0x28a43784d5d81be 0x2e42e08d509453 0x2ede2908bb69aa3)) (q (w 0x2ff26afc67d18a5 0x8c1f64bfd860e 0x25c44b3825319ba 0x110456b40238b82) (w 0x1d6e3ad88f89ac3 0x352a0cdc6410335 0xcac19783ad00b2 0x31541f686ed14f2))) (q (q (w 0x1bc2195c0d507a6 0xc6c283464193ca 0x22165c888849a97 0x17e26b1c2830265) (w 0x33a62a082f719d2 0x27fa6b2c1e7039d 0x1aa26b3c44f02be 0x9f45d942a38546)) (q (w 0x255e4ab84c29ad3 0x301a6b5c73d0af5 0x1aea6b6c18b05c2 0xba41738d6f8c62) (w 0x2fbe2e08c0b17de 0x9cc22e846b19e5 0x17544e1856b19d6 0x21dc402886d183e))))))) (q (q (q (q (q (q (w 0xa6c2fe4c1f8bc6 0x35c625b8d4099d7 0x85a6b9c4b715b5 0x35ca084c09f0212) (w 0x17f42fd8c3d0a86 0x85e3ce85d50536 0x12dc3da8c3d19d1 0x85c15f89c3095e)) (q (w 0x17f431e862a842f 0x254c202843f0dfa 0x171c05c85c107a6 0x315c25f82a28c57) (w 0x120430e82a51232 0x17041e985d50c56 0x2e8a151c5c70172 0x17243ba8b4f969e))) (q (q (w 0x19da6b9c9eb0b5a 0x288420246778322 0x64c173897e9443 0xa8457d4d758b82) (w 0x243456b89d49aef 0x302c5f7869b0ba2 0x170c2e083d304a2 0xfac6b083ec97df)) (q (w 0x1a8c486898913aa 0x19da605c3d30d36 0x1bc437386b104d6 0x16ac4f5840084d7) (w 0xa5422085d315ae 0x9ac4fa83eb07da 0x18c431186bb0d6a 0x302c12981e70322)))) (q (q (q (w 0x170407080e517de 0x8f46ba848b0b86 0x3594129429587a6 0xab437e863d04a2) (w 0x1d6c47c844f0552 0x170c2e0829512a6 0x27d214ac48b047a 0x9aa35ac6a31312)) (q (w 0x94412981911ade 0x9ae11e86f10c7a 0x2d442908ccf0f6d 0x112c150860118c6) (w 0xc1c3cb843f0882 0x26244ea89f507d6 0x1a84351890d0e86 0x17043d283d30d36))) (q (q (w 0x64466e4ad78f3a 0x2b5c624825304d6 0x1e941e980e101ca 0x1e7c11e85c30b82) (w 0x16b427b4ad7929e 0x17f43d8818b05c2 0xa84624825307da 0x1bd43cb863d12ce)) (q (w 0x23e421f844f0dfa 0x17041e98ad712a6 0x253c245823d0b86 0x30f45a8899295af) (w 0x1e941838b2706ee 0x29cc3da4bef8f3a 0x17f40be8b510876 0xa843ce8993025a))))) (q (q (q (q (w 0x136c68c8c129817 0x302c61e83110a06 0x240c12782230352 0x1bd4358868b0c7a) (w 0x64c5f784010dfa 0xa843d4823d09c2 0x38c3cc816b01ca 0x4244a381488447)) (q (w 0x30f423285430732 0xa843ce85fd0bf6 0x30f434b4bef82d6 0xddc16782151ac3) (w 0xc1c59382a51522 0x1bd43b789d50c26 0x154c5f785c90dc2 0x1ec435d8bb309be))) (q (q (w 0x1e645c8816b0446 0xf8c06880e301ca 0x17043d283d307f2 0x10843ce823d0b86) (w 0x28c3d4894f0916 0x342415080ad017e 0x30f418885029af3 0x13842748c0b09b6)) (q (w 0x83c5398d609af7 0x35ec3d88bb31522 0x1a44167824f03d6 0x240c314816b0cee) (w 0x6b43cc86b10c7a 0xab437e86f50352 0x288415282a9055e 0xa846bc875b11f2)))) (q (q (q (w 0x28c05f80ad1a12 0x253c210848b15ae 0x1e941e983e30f52 0x1e7c11e85c30b82) (w 0xfe43774ad78f3a 0x15bc28046ef863a 0x7743da8d6194a2 0x175c2ec83731af3)) (q (w 0x2bec62781330b5a 0x34140ba8cb308de 0x28c68482a10dde 0x35e2377cad70f3a) (w 0x150c2a085d70bb2 0x1e740ba8cb315f6 0xddc3da4d0589be 0x180462a85d70a82))) (q (q (w 0xfb421f84490bfa 0x17043d2826b07d6 0xc2c35344498f62 0xab41f44d79835a) (w 0x4041288ce304d2 0x1ac431e809b04be 0xfac4a986f10dce 0x8f42e185c107a6)) (q (w 0x6a418386a69af7 0x1ed2353c50109fe 0x150c2a081dd0ade 0x17f430085d70bb2) (w 0x1e5c2248d7b087e 0x35e43ce85c31a0a 0x35d43d884df0d4e 0x2a42224c3d3047a)))))) (q (q (q (q (q (w 0x94410a869b19ea 0x1a9c2248283159e 0x137c3ce85c30b82 0xf4c11e8d750f62) (w 0xe4c1c584d88893 0x145be8c850727 0x13cc27b85430342 0xfac1f6843f05c2)) (q (w 0x38c072826b19de 0x1ebc26f844901c2 0x1bbc6ba82950f62 0x1e942f183d315ae) (w 0x1e7c11e85c30b82 0x4240158128852b 0x13dc2fa85430342 0x2aea084c46509e6))) (q (q (w 0xed455e406180c2 0xa5614a87a28893 0xa9424082230eb5 0x2ecc30d89b90f62) (w 0x17041e983e30ad6 0x30f405680bf0146 0xa8457d87af12a2 0x8f42e385d51a12)) (q (w 0x23fc68842238f46 0x1e743d8821717c6 0x254423285d515f6 0x1e6210bc7a90542) (w 0xa9415d84811832 0x1bbe2ea861b1372 0x187455ecbe311fd 0x88c18e842295af)))) (q (q (q (w 0xf8c68482a115f6 0x88e2ea879f07f2 0x10fc3cb82a112a1 0x30662e083eb13ea) (w 0x137c4ee8c3f12a1 0x1ec40c582830ad6 0x94c128861b1386 0x1ac431e8c431892)) (q (w 0xf4c4a78c190de2 0x1e8c11e85d50b82 0x337c26684229833 0x2f8c47f89c30ada) (w 0x8f43778d750f62 0xf4c1fc83e30f46 0x306418e879d0bc6 0xa543cf87bb0446))) (q (q (w 0xa5623b854c8447 0x1f0456788ff174d 0x1bbe2ea829f0542 0x2e9e4c185a71ae9) (w 0xe644e14c3f8326 0x1e8266fc5d50c36 0x25f44fa42238446 0x34a24bec5c1017a)) (q (w 0x2df2677c5c3055e 0x19f410f4c35986a 0x29140d881cb047e 0x195432c89710d0e) (w 0x17449580fb01ba 0x274a10fc0b902c6 0x2aac57e49d382c6 0x1a4c16787e3054a))))) (q (q (q (q (w 0x16342a98563159e 0x274c3c182390796 0x27ac358865d0eea 0x212c06f88f90dfa) (w 0x2aae24585c31002 0x37c3158d7311f1 0x24aa67ac48b0b86 0x163a682c0d902b2)) (q (w 0x13d419d8bdd046a 0x34a626f823589e6 0x87c3c24d738a6e 0x20143f286930326) (w 0x26ac67a8cd710de 0xf4c55580b91a0a 0x87e24585c30446 0x35ee4188cf51065))) (q (q (w 0x88c6bd8d73043d 0x217467a8872843f 0x17f210fc223043e 0x27ac21f8775198a) (w 0x33162e188f91776 0x72c3a785790985 0x1a2c31e87290e1e 0x3bc37886ed12ce)) (q (w 0x2e42e0851b07d6 0x2c943b7451b8326 0x172429086090eee 0x146c21f85fd0c02) (w 0x122c2e183d3198a 0x17f228dc0b90b82 0x16b426d8c1311ca 0x64c28d85531746)))) (q (q (q (w 0x146e05c85c107a6 0x183c5fc80451a35 0xc1c49d8a9116fa 0xf4c1f58a4f0dce) (w 0x154c26f848b0c06 0x2e640ee48e59766 0x18042ec8543128e 0x344472843f0bfa)) (q (w 0x21bc5d98553198a 0x1f1c40287e50a36 0x26ac67a8d0519ae 0x170c1e985c10172) (w 0x15d41118d7b0916 0x176457286968a37 0xb3c521822d0466 0x28e46b387c4949f))) (q (q (w 0x21642de8a4f0542 0x22cc5444ae59002 0x29cc19b833904fa 0x168c51081a91522) (w 0x1e0c5728bb30712 0xa9432e877513a6 0x201c3f186fd13d6 0x212c06f8cef11f2)) (q (w 0xf8c10f85750a36 0x12f42e1860307a6 0x87e1118d7b0916 0x5cc32e89d30f05) (w 0x30e447c87c50dfa 0xcde0a8884b01be 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,981897982155915292),(15,10920940892388331790341),(17,567607605098280528745254893184366885879814),(33,15167725703),(48,99136086640974748669255697),(50,178283313818643190094904737796),(51,62871559003799854343397511),(52,62871559003799854209179781),(59,108313439240333),(66,549707643026093256057979797638),(75,16321605477540953281576964),(76,102762974726246477106176019),(77,130869245464505973024653331),(79,1466523),(96,2576175541549289389421073097367607),(98,207993875794555023565875363844),(101,14228357269),(103,14093884498193632993367),(115,7464832944337904382841231724101673),(121,15827450544176243048456),(128,4605659275829549645173563697722851095921180694),(132,2821356003817397230385498355879441624418459796),(140,93091568209844249846513669),(143,12986944728736519659541),(170,13356032097),(174,10330307299411780313096),(188,231980319633811849511895247523618401842687926962634756),(189,954875284611965093),(190,139104395829405),(191,76776087722471077386100891),(192,4612122914324513988628),(195,17114734818),(205,262473513614020486333089488900),(206,6004316231099598000573751083728900),(208,11544076420),(209,15302230181),(210,15302172813),(211,15302172804),(215,1324083581899038726),(216,732949363141852782238491541510),(218,130857051938942),(231,37480611392548597035008028),(237,9408979020801499439266),(238,102266259734690),(242,500916249433740747871160036878566971506754),(244,93091568245876895357747245),(252,130304879992992),(257,93696104699460627078701094),(262,2548009),(267,77078356016790545552179224),(271,5131947329981384075147794853847125),(273,9334529940037978202136),(277,14315177831297999798288),(282,1085497267938148553),(291,12483715218),(292,2353017033360195295243216618029064),(294,1387141674136010772),(298,14130714927699797540944),(299,2353017036080536666313911580565512),(301,1396149973036613654),(302,11437512783995016241190),(305,117111814414470),(309,255178095850025191682788453012231585592744931124985862),(311,1270082716897075218),(312,126941712344346214680379418),(313,9335178522162974015650),(315,544759509646406076895413289100),(318,1144046262788087982),(320,1022421581635739802),(329,32038784983802034472189980),(330,76473413595259146729783453),(333,1139514621251829917),(337,5172640875910715602485439436627990),(344,38085074311364760144543774),(363,3689794696396472115206),(364,887298196832829572),(365,896305396087570564),(366,950348591616016516),(367,124804368744580),(376,11953868503918762827780),(377,11953940561512800755716),(378,11953940565911115702276),(380,1031448573777617060),(383,954875284611965060),(384,1067478469435760772),(385,1026937276696404100),(386,564564738657337360201624387716),(390,1468216364308684806),(391,1468220762757849094),(397,963883583378350214),(405,711162497284109955581173208680161797497275210585610551302),(411,3265760129357109793400898848104473),(415,309514329408786528776199782420),(419,15053020595190753755202),(422,140203907457186),(423,119860593524899),(426,1585320401457225760),(431,111225344864159682288812109),(433,126034501605920164077404172),(445,1585320401323024416),(446,38388006895679902000398389),(449,15237582624165011775561),(451,1531274456545656852),(452,115460864954007075964067934),(457,1013430876330582176),(463,1085485721589112977),(480,72846082621492610465308804),(496,981902380739747986),(498,28110329535436439895031814),(500,1842030525603495980),(503,1589788262325714952),(513,1540282755446259734),(516,28412966809682178847457288),(517,67),(531,1585320401255948368),(532,13577312602188096593959),(534,15385107004170954899476),(535,126941712488478997090025498),(546,12987079838376621506589),(548,99135754568056224505733137),(557,168797668150216573936684183442075429158916),(574,1135030266232471708),(575,12986944728737324933137),(579,12986944727088862855199),(587,103367511418527590241263641),(590,144295676237479092629783422816950273032236),(591,2555846082063747991168796903096350),(593,68009604521225754697244822),(595,1540282755446104086),(604,9371954918370892693659),(622,27112800355),(637,10367592616121956859924),(638,125909249663140),(652,1135037413527748780),(654,1328598175166021636),(655,1144052860663316666),(664,114861087508177387602190381),(665,13429734148748914294828),(666,14093884494345342246999),(676,1135039063399366860),(677,1135039063399366828),(678,1080994217999302828),(679,1135039063399170220),(680,1648386740299874350),(685,1648379043718479918),(686,11363577185613537116185),(690,1148550410023805104),(691,631425591254537229995265507485),(697,1144046262788145326),(699,314474553190503132176749076500),(725,129359564235807841105625138),(752,129757741818069),(763,2793753),(770,140203907653798),(775,1720444884026638398),(776,1148550411030200482),(780,140204511731934),(785,1751936540138848260),(786,38388006895662306659917849),(787,1769950938648330244),(788,1787965337157812228),(789,5132068628156482184644923658280982),(790,124824616366432827151122451),(791,1823994134176776196),(792,1842008532686258180),(793,7221379653189542463486212480466964),(794,66499000599473590939918484),(795,28412966809694825110355993),(796,12618104419006816870422),(797,10330505466592283009046),(798,3547445),(799,10330415389651463372805),(800,12581062293378654568473),(802,126033542186047456325828627),(803,1751958533056086060),(804,1769972931565568044),(806,247610980104290664207699984388),(807,10330559509787811454981),(808,139104396026076),(811,79169736351753),(813,3514649),(814,3547417),(815,3186971),(818,3318043),(819,3350811),(820,3514653),(823,2393557084698662332589892580884502),(824,3547423),(827,421971238626495623837783361260723659489286),(828,3252517),(830,3252519),(834,3449129),(835,3481897),(837,3547433),(838,14352044320389790793794),(839,107598567378292547061915721),(840,1783483730447679532),(841,76473450326595713371463825),(842,1819512527466643500),(843,9335043396581027332258),(846,2810165),(847,8117414156583860125844),(850,115154169283443240294711316),(851,71939424587250003861717014),(853,3449143),(856,3547447),(857,14942340130748496445506),(858,11400524733451105378333),(859,77077913330979719645225117),(860,103365905481791),(861,27381235811),(862,138554573168781),(864,3252549),(867,3252551),(871,3023177),(872,89464237222577360865640456),(873,562996686222671901),(875,5132068671074418692135377921409044),(876,26643038307),(877,14610298737421724516418),(878,80273342496808),(879,1026900988382969956),(880,126035018231867610875183154),(881,127243944051482240049889330),(882,130568490055422470280331314),(884,1337586683192983560),(885,12986944727638752878617),(887,140204712632348),(889,124258908332187),(891,114852565098911132782338093),(893,292183169190877664491053121558),(895,900800198816596040),(896,954843394345042004),(899,1720444884563615838),(900,254429624301692745535370697258088378467820620463783940),(901,1135026966690889852),(906,3514721),(907,1144034165945630846),(909,1080983771162443888),(910,963850593599782998),(911,80273342496822),(912,80273342496792),(914,1026930671908069428),(915,3449189),(916,3481957),(919,277331515939669825596911108140),(921,841834289141923650176471539732),(924,1008886589873487968),(929,3481969),(930,4169450589554852831249),(933,124826092412252981700476978),(934,80273342496820),(935,881506399244266231986032812052),(936,107598382910851808959569961),(937,419247152002633912475140212974033521770502),(938,126034796825896133218549796),(939,4612194980714644938793),(940,14020088513050473963580),(941,292182262238226997544139243542),(943,15385147558010427047996),(944,948365437604033328960510550038),(949,945889557857612051978509598742),(950,1139548160584810669),(957,88521356574736),(958,88521222373392),(959,1148550408748392593),(973,14020088513049668231213),(979,8052963399303364416785811996065796),(986,119860593524760),(991,140204712763580),(996,125909249589380),(997,9371972920119111884869),(1007,139102985756733),(1011,125908242956420),(1021,12617964804669589348377),(1023,14020097521897922011165),(1025,15384967400829514850324),(1027,314472436758544967143413702678),(1028,279807093712985176152765308945),(1029,99135643833552435346219033),(1031,126034501659974905484714052),(1033,35062427820024499074736153),(1035,940942028867007175288410374204),(1037,114861087508177387602452557),(1039,15237433991081509568534),(1041,128452648465125391567962148),(1042,115465033918161135642271766),(1044,1022576255735541137062188507191),(1046,7564052382712339865754),(1051,115461676930526082587607102),(1063,71636529450430094686429320),(1073,32038674285319895036256262),(1074,126035128867289459990429732),(1085,262468981064678267941168398340),(1086,1351821),(1087,102762421323924269040902169),(1088,84628017489329076144701465),(1089,99136086640987943144554504),(1090,2150175606465360032561456377667590),(1091,419248647587067170928275128061873673764880),(1092,1535741218305245192),(1093,27808430103891370167156756),(1094,981901280825409620),(1095,27808430103891370167140360),(1097,3579051193653321211912),(1099,257520848017045989605989679112),(1105,26297272838392927807021076),(1113,1144046262788145329),(1120,981902380337037398),(1126,1008926177124515936),(1131,1026940575633997924),(1136,10330415389101976133654),(1138,2676401149059559546862516178000131492839858196),(1140,132505581248678),(1144,2892057),(1145,309514329740841444447195701270),(1146,14093884498194169839678),(1147,14093884498192558907423),(1148,12618104422856248696854),(1149,6383316631413488566420),(1150,940937193163764747767149928516),(1151,140200551743650),(1152,1720444882952806462),(1153,3416421),(1154,3579060201952221798408),(1155,12618009843414641926169),(1156,93091568137790504703533081),(1157,11363577188362450542617),(1158,3383639),(1159,2109586025132282222282367259844616),(1160,1481735960290443286),(1161,3383607),(1162,2547993),(1163,292172589650934328110566522900),(1164,292179541232660548004851425302),(1165,11474446839726003904543),(1166,3416445),(1167,309520072655047512638869700640),(1168,309521886338974382107604516944),(1169,309521886338974382107604516896),(1170,37783433323428041827393568),(1171,131401304367238),(1172,10330568524683647590420),(1173,292182262238226981049451331604),(1174,2393557092255444932944096265420817),(1175,13023973324872827199510),(1176,12655038443398636167190),(1177,11437512784544503603222),(1178,11437373172956055117855),(1179,140204713017564),(1180,12544308438262644121620),(1181,3383679),(1182,2535603292889062664220725840937040),(1183,93091568025196665124397081),(1184,1062970466795225140),(1185,882773704202551348),(1186,66497856775239681491239059),(1187,105014904504479),(1188,5637734452),(1189,13489569816),(1190,5637734424),(1191,6443040792),(1192,140204712886460),(1193,292188911588520833979833827348),(1194,2576168112700828905866535981408297),(1195,1400672816735158352),(1196,13023973340269748535390),(1197,38387453493361538668937248),(1198,17114816750),(1199,111229919670204060412805168),(1200,3449141),(1201,2548021),(1202,881448370657337257603008897060),(1203,3416405),(1204,287231409033736142291944996884),(1205,292183169190877664491052728342),(1206,3449173),(1207,981897982156251301),(1208,3416373),(1209,37782326446705681365180436),(1210,140204713017532),(1211,262470492037476332793191841836),(1212,109960826789897),(1213,2793781),(1214,29319587441471597968654365),(1215,287227781813447336650000859156),(1216,2353026940507877405003853953908809),(1217,2353017036080758018233946767392788),(1218,287231408959917638049996210196),(1219,2353026940507877404979661744947236),(1220,3514709),(1221,25692699239112873404039188),(1222,131957302001805),(1223,14093884494344469831742),(1224,2695479),(1225,626470203840285489743847989396),(1226,703187724824897537175839735820),(1227,11474397264393022095380),(1228,3121461),(1229,37783433305389451108917273),(1230,115154464449364470646194244),(1231,37783433305389451108974621),(1232,139101979844796),(1233,2531625),(1234,5152286701149998147341654684778638),(1235,13540387581146570522690),(1236,277332120402534598015944507438),(1237,29319919496391666742566937),(1238,3449175),(1239,71335072983983906331623621),(1240,3449161),(1241,257520848090887012944982867976),(1242,279805884528888644087987830792),(1243,257520848090832965900962103304),(1244,140204713033950),(1245,3137847),(1246,38387896201690914952200230),(1247,257522057164172478927826354196),(1248,10330568524683177787400),(1249,140204712902846),(1250,9298240002969432588484),(1251,3023145),(1252,711616573504430103),(1253,13023964333070359429180),(1254,15237542059880044871702),(1255,420608613980239755888134222412773125701652),(1256,10330424401798990340103),(1257,10330613552982870114321),(1258,12618144956902162448454),(1259,2793801),(1260,1139531116677685405),(1261,1139536614974398660),(1262,1139536614974398628),(1263,11437512784544503603238),(1264,711638566623240216),(1265,5679282685921314877181950060199942),(1266,15975263202941212065817),(1267,38388006895682650443800607),(1268,12987016787981905764384),(1269,3514711),(1270,2810167),(1271,89464348029142593159110694),(1272,89464680070535919931039782),(1273,1139534965237235890),(1274,12544222866021097578525),(1275,20771662175345689523835270316209414164),(1276,9298244511516996272300),(1277,1026930671908069430),(1278,1148555905367113890),(1279,287229897544375165541547163668),(1280,841892318282196381833751724052),(1281,105011816611870),(1282,37783433354950489835978772),(1283,104465417109565),(1284,104465416298529),(1285,9298244511516996534476),(1286,114852565098911131373248581),(1287,563017029335293981),(1288,2353026940507877404993407586697224),(1289,2924841),(1290,62870636653085369849487502),(1291,1400671166997774358),(1292,11879637126),(1293,11678310534),(1294,14094172729670101811310),(1295,29319919505397767626555414),(1296,292182262238213482896630792214),(1297,1481701871268839432),(1298,14294777910),(1299,1144031959606616104),(1300,1535745066797269000),(1301,10367633186456184127580),(1302,3514697),(1303,114852565098911132782731356),(1304,2535603292888287675747861927198728),(1305,12987016787982039646225),(1306,77077212197062438848536726),(1307,12544240884268099321929),(1308,85767611424789),(1309,2535603292888878156238794730913865),(1310,567044848352607465658708041748),(1311,107598678076773038303895588),(1312,99136086609449551411879944),(1313,102266460979345),(1314,11363577184513824161817),(1315,99136086609449551411879961),(1316,227806659853984634505198206984),(1317,8191210140077953040526),(1318,14647012062339038109700),(1319,626470203840150381755161116817),(1320,103365838430368),(1321,123314603042287727034376258),(1322,2535581006341135288118527773671456),(1323,1026930671908069381),(1324,14020592917858611003484),(1325,10330320812410021150725),(1326,132507124736176),(1327,84931208287543697500405808),(1328,4612222006162847604756),(1329,15200680126069894455316),(1330,4612172457770383466516),(1331,63145550647122476797166260155119796292),(1332,1080989261941514281),(1333,279807698175895011507852148768),(1334,279807093712985204193264795680),(1335,99136086627470547662479430),(1336,38386530966984125631946777),(1337,123159531086023),(1338,2531609),(1339,1391629878721413128),(1340,3481929),(1341,2695449),(1342,1139536614974136484),(1343,38386973823950984403214361),(1344,12544673243026936209490),(1345,11437512798288398827539),(1346,140204713033918),(1347,12544348967910376710169),(1349,1139506924200648861),(1350,88514310144016),(1351,2576175540341064627155384631164976),(1352,15369552038),(1353,12987016787981436035104),(1354,126035128930346450903801933),(1355,900799093062967305),(1356,103915527094429),(1357,140204511600799),(1358,648580474184736820),(1359,12544240880419607183380),(1360,11437512798288868728851),(1361,15167184935),(1362,140203706310846),(1363,309521886338974375509729124381),(1364,841868139765813105796703485972),(1365,344405802394523255149137239784681868959769),(1366,11437512784544503373843),(1367,7220825053633943386419414843031561),(1368,75564874335441879278280861),(1369,59155108469967490513573168272642949156),(1370,1139548160853319868),(1371,1148548760152293542),(1372,99139185693982980500168729),(1373,99136086640974748669059080),(1374,1148557008569884834),(1375,9372026932528314458153),(1376,62870636594538024132477063),(1377,1148555359906701521),(1378,1080943078694789144),(1379,1148550412103983266),(1380,8855391997672062066729),(1381,6494006103054195196039),(1382,841834288699143239014478413833),(1383,139100905914530),(1384,12544348966810663952413),(1385,15973785798),(1386,15495837046146828451934),(1387,9408979025751919280290),(1388,1148548761762971814),(1389,9408839372378203242655),(1390,9298185943824139460677),(1391,12544308441011691626564),(1392,10330424396851120906248),(1393,8701468188776658409987367395074069),(1395,2352987320682783589940046306942996),(1396,6937351642939749948146845980237846),(1397,1139532759971561502),(1398,140204712845471),(1399,1144031963700273247),(1400,115465033918165533218758687),(1401,93696104699460626541625351),(1402,13577871053491706593360),(1403,1148521270884958367),(1404,53199119357155448965939336),(1405,1139548159779242141),(1406,93696104730988573316341785),(1407,12987070831176964505632),(1408,1032479775865302696979031826468),(1409,1711436585663029340),(1410,56494542842846765292210624021519187972),(1411,1148521270884950173),(1412,76773726314028768258408464),(1413,7748786679091591310113872567451694),(1414,33853833920188962826453008),(1415,881448370804924729784841445381),(1416,25390246441303524251942918),(1417,13134604256868827963428),(1418,8892344075503711551645),(1419,14093884491595489370191),(1420,140203907481776),(1421,1032535084037082625523725967380),(1422,980480551227314684194674253890),(1423,119687567288490562035458114),(1424,140203907596478),(1425,99135754491495030974652441),(1427,23576710133423741717233668),(1428,99135754568059523376398344),(1429,1022438075987951764),(1430,89464348029139843910148101),(1431,767558489697981452630001631241),(1432,140203907399846),(1433,8043618174189278814354),(1434,97314295693328),(1435,1783487032539594798),(1436,115457101795695840645996606),(1437,13134604256868827963460),(1438,93696104699460626340372505),(1439,72845418376549429549342860),(1440,2150175606465360032561454028734468),(1441,1837530228068040750),(1442,257515709381282286892631638024),(1443,1085471976418697361),(1444,3813588059840100953665745196412329075820142596),(1445,881448370657337264747552546852),(1446,2576128490155799620174094440783916),(1447,115460754273542633706758238),(1448,9335137989766797557922),(1449,1139543212245352635),(1450,12101951378659562012680),(1451,8412697195593711812805),(1452,140203907596385),(1453,122408425186410819356295234),(1454,18740379517029239962648584),(1455,119688342092277903713206338),(1456,8228216247351033626654),(1457,8228216240753963761694),(1458,1585388571379613728),(1459,12987070831177568526368),(1460,132503634845858),(1461,1265564827913945120),(1462,29319919473846178935898120),(1463,999917328065151126),(1464,29319919473846178935914504),(1465,1032479775865302696979031826500),(1466,126034796825896133218549828),(1467,8276094662233603991440655548694560),(1468,14020088509751603462235),(1469,66195625320336024197562508),(1470,15168225414),(1471,287231409033736142291944603668),(1472,314473646569911886701293961248),(1473,14093884498194169970782),(1474,940872213290279997007087788065),(1475,72845455265533977341075596),(1476,1148555360107618463),(1477,7895918079571503816727),(1478,1144046262788169902),(1479,107599010100150317097787465),(1480,15089819494550180372486),(1481,12544240884268098854917),(1482,15973761150),(1483,17114710242),(1485,1139548160853319900),(1486,140203907227810),(1487,940872213290279993158461399100),(1488,8265145769249180598430),(1489,15973761121),(1490,15167512673),(1491,157908300263994495514523627814103472701460),(1492,15839568036),(1493,15839568068),(1494,15368822853),(1495,14093884498192559169598),(1496,140204712829085),(1497,15973785697),(1498,15368839265),(1499,132502963200081),(1500,9335137994716143583432),(1501,314471832295657678928018063380),(1502,115460864954007075964067902),(1503,99136086640974748669124625),(1504,314470925970205327583498280968),(1505,1085497267669508272),(1506,12544240884268099248148),(1507,37783285731457754636484630),(1508,12544308439912179998740),(1509,14294892568),(1510,19948973304261589440970756),(1511,137454323122354),(1512,3579051193653321211926),(1513,8855432568010047725680),(1514,12544222866020157857817),(1515,38388006945224996063715360),(1516,12581201908815595192340),(1517,9408839372927153725590),(1518,13221855397),(1519,139104060407965),(1520,139104999932061),(1521,140204712960173),(1522,140204712640687),(1523,140204712517791),(1524,2924853),(1525,93696437024583479422345241),(1526,8117414155483744403489),(1527,344407298546920943768910251721518820278296),(1528,140202632405182),(1529,103669890568996971143118898),(1530,314474553264276597673174933536),(1531,15975402814529660551188),(1532,9372026977614801977479),(1533,1067479019526856836),(1534,11140980807),(1535,17114710206),(1536,8892407134143825543328),(1537,1032478869355459468289500438581),(1538,2150145887743171664255145149112326),(1539,15369535652),(1540,5772050456),(1541,5132014198089750171326767032336408),(1542,15237433991081979469849),(1543,76473413523137769741950997),(1544,114852565098911131373051949),(1545,139104060465309),(1546,1026938368556441637),(1547,1468218013576126470),(1548,631425887803750879873617559572),(1549,881448370657337264749968695332),(1550,10330361346455935025169),(1551,1139532759971921974),(1552,12618104435501102194710),(1553,140204713058494),(1554,314473646569911867457222909990),(1555,8449626715836416032917),(1556,89767022237457257977364516),(1557,111225344864159682557190192),(1558,28412966877248818111520788),(1559,102763306875732796166021140),(1560,1031448572972294308),(1561,9408974517204422099116),(1562,1076484570118422662),(1563,1017931176953036934),(1564,28412966877248818111553561),(1565,262470492037476332790507159556),(1566,1139532215585316888),(1567,19275915559569640565737747535901302804),(1568,855787295105851537),(1569,11438129848614100836376),(1570,76473265962750964663812252),(1571,93091568209844249846685716),(1572,11363716822490752942100),(1573,20771398479259925572409333558976823340),(1574,7822122094977765023765),(1575,8744747577974843482260),(1576,2150173130585465956269840052797468),(1577,119687567288493311217205314),(1578,2150158272886700121074969509773318),(1579,11437373172956055117849),(1580,8707894651364618895560),(1581,15973761063),(1582,89464348029142593159110664),(1583,15973761159),(1584,12987079838376689066064),(1585,262470492037476336092599304198),(1586,38388006895679902000422967),(1587,11437260579115939127321),(1588,10330316306611169271816),(1589,10330559516384411435016),(1590,1544748417559986184),(1591,2535581007852476998544656895000622),(1592,15827545123067422515222),(1593,257522055762161382530610438152),(1594,15237433991081509568537),(1595,103367843486942513972305945),(1596,129757741858853),(1597,129757741858988),(1598,1032478869355459468289835941907),(1599,99139259521501017833545736),(1600,103367511432038389123571731),(1601,11678310551),(1602,123708884181126),(1603,107598678058756990325727277),(1604,89464347903039054343864345),(1605,1652879341253935148),(1606,6936682918229545033761),(1607,106390158108042179981795401),(1608,948300457841229042642370093078),(1609,11363649245956354228265),(1610,11364045593509888409620),(1611,11363757363134139375652),(1612,126034243319974085320417305),(1613,881448370657337264749968433157),(1614,99135754491495030840434713),(1615,17613609726801645310645872814238875652),(1616,14020088509751603486811),(1617,8276094665860639745236720700375072),(1618,15089828501747556081668),(1619,14020088509751603191861),(1620,119688342123810798424244268),(1621,119989097659022580941733892),(1622,1328620168083259436),(1623,32038674249289998237229062),(1624,9335119980315284979874),(1625,139104060448925),(1626,119989097627488584571437060),(1627,119989023840511190087385094),(1628,10330568516986596392967),(1629,123615875086332472095555588),(1630,479174403733858875669633520887051598757894),(1631,555397317357814419137704059915254924689474),(1632,89464347790445215033270289),(1633,6937316980619277223369842771656711),(1634,42040648774175283880585096850586124308),(1635,111230030337156604477898832),(1636,88517128732700),(1637,57430876234641815261855886),(1638,15237542093418975084594),(1639,13577312604388730724423),(1640,123315119627687931564097602),(1641,67798375979971741657494453086925111358),(1642,140203907653830),(1643,139100904931356),(1644,14610330271413866733609),(1645,119688268305299409180672066),(1646,462803294846866626547828058846120799944708),(1647,140204712779966),(1648,1148557000717008926),(1649,11363433064927097757716),(1650,103367511400510442147602451),(1651,99135754523020228232028167),(1652,1139536614571745481),(1653,9335178522161833066653),(1654,1139541013221908612),(1655,572004987136565279),(1656,119860593524788),(1657,119860593524790),(1659,9408924975409564999842),(1660,119860593524776),(1661,9408699767386824523935),(1662,5704695829),(1663,86867123093525),(1664,11363748355934951743524),(1665,3911160158018880258092),(1666,292183169190855145389981638676),(1667,103367511400510442348929031),(1668,10469679125),(1669,881451091183207301929778053156),(1670,5131994375935408803559223275454609),(1671,88517128929310),(1672,77078356061860084581908638),(1673,1139540462862180517),(1674,1324092927747874822),(1675,767611684758500890484087611398),(1676,107603142224867673034735652),(1677,8191075032088662097983),(1678,15089819494548301324294),(1679,255945842735248666623579869746929282961425137842438164),(1680,8892186430823780860064),(1681,9372026977613191168166),(1682,132506319184038),(1683,103367511445549188207009823),(1684,132506990715081),(1685,423330872915607263595841219272227271393300),(1686,108863530852518),(1687,292183169117068167445875990550),(1688,140204511576223),(1689,9408965430831403950132),(1690,139100904914972),(1691,2109586025132282213268020843954183),(1692,15100084276),(1693,623994323798635252136325742724),(1694,1148557008100360354),(1695,15368511527),(1696,140204712902863),(1697,8265145769249046364316),(1698,38000458828554473851124689646726352361970796249108),(1699,10330505457795518857223),(1700,12618469227620675018834),(1701,71939425159275335990427782),(1702,17614096576439607659686152916426702852),(1703,3023157),(1704,19608263120859801332292528807216586777),(1705,1391629878721429524),(1706,11437733491712570310678),(1707,4259615216634865389204808041038199806283407404),(1708,38085074311364760010285086),(1709,111229624522298881059979333),(1710,2150150845246279909822437087682585),(1711,89162190343223924555874370),(1712,1017927327857107104),(1713,8117288054694178029629),(1714,37480611392548597034950684),(1715,287231408701649682178748104724),(1716,9372026979262458609761),(1717,15200626083974951534672),(1718,15368495141),(1719,3689794707390111727620),(1720,140204712779935),(1721,139104396026057),(1722,250089580634908446401164025876),(1723,139104999973021),(1724,215426352508430627962171342855),(1725,76469244000517015841603609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562888,get4 s1562888 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562888 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ac3f2816b0f8d 0xcdc05c8d05185a 0xf4c6bd821f02a2 0x87e24585c30446) (w 0xfb40dc84e31081 0x18f44b380f70aba 0x1bd44f585ab0cba 0x23e451085c90dfa)) (q (w 0xf4c06f823d0c56 0x108a19cc0b90b82 0x12f41fc83e3043e 0x138e0b18c1c843f) (w 0x146e21183cb0b1d 0x58c51988f109c5 0x2b964a382ce9513 0x10846b9833910d9))) (q (q (w 0x27ec61f8866964b 0xf4c19c89fb90de 0x5ea5ccc0b90b82 0x19445d584f508d6) (w 0x30fe26f8c1d8a6e 0xf8c59284231732 0xbb41f64b2587f2 0x1a8c4b889891a8a)) (q (w 0x37c0c98cf58aba 0x10846b9886d1192 0x17042e183d3063a 0x15726a2c40b0172) (w 0x1aa469589710326 0x170406f8c571af7 0x35d467a4d7d8172 0x17042e183d30326)))) (q (q (q (w 0x33d611e80df0172 0x63432983e90201 0x273c031855d01ee 0xab467a889f1a56) (w 0x37c11e8d7d0552 0x2e42e085c307a6 0x17041e989fb092a 0x30fc4fdc40b0172)) (q (w 0x2c9424a8d450846 0x2c962e183f907c6 0xab40d781971959 0x315c130855d0552) (w 0x34dc37886b10c7a 0x170c1e982e707da 0x8f406f80b90b82 0x14dc63c855c995b))) (q (q (w 0x32b442089cf09be 0x20cc21080df1072 0x17042e18b25107e 0x21b2592c40b0172) (w 0xce45cc8c798842 0xb3c10786969733 0xa940a88283087e 0x30b46a88bbb0d4e)) (q (w 0x21b406f823d1afa 0x17042e183d31032 0x3da69bc40b0172 0x1bf42ae865d0372) (w 0x8f447c89cf1442 0x2e42e083d301be 0x31b663688f89a8b 0x1a1c2008d3f038d))))) (q (q (q (q (w 0x34fe34d86a1121a 0x6c40e5867d19b1 0x33642a9857e9aeb 0x180431484ff0a42) (w 0x10fc1748307063e 0x1d2449c83ed0802 0x1a043458967121a 0x8fc1418d750d06)) (q (w 0xf4c69f8a45049a 0x13846a284df0b82 0x18c63680d501ba 0x24346a4431f8172) (w 0xfb400286e716fa 0x13dc4ee82e105fe 0x219c439831f0316 0x137c69b84211a8a))) (q (q (w 0xf4c1f18b9909c2 0x102c05c85c10b86 0x33d4464431f964a 0x102c4fd842110da) (w 0x30c454849dd892a 0x9842ae81a90316 0x37c11e8d2b139e 0x2e42e0842110da)) (q (w 0x27ee26f84e10816 0xfa407b81010ca5 0x9842ae818d0372 0x34ac4e782a9055a) (w 0xf4c06f823d1afa 0x40605c85c10b86 0x2a4427f82151719 0x101c21f830709b2)))) (q (q (q (w 0x194c4b3890d1272 0x180c1e980f70caa 0x137c05c85c10b86 0x3741ff832a9733) (w 0x21cc68780631732 0x27ec211810110ce 0x126424a89dd09c2 0xf8c18f84810936)) (q (w 0x2e42e085c307f2 0x16aa18fcb250816 0x27ac01c82ad05ae 0x28843ad84e10b92) (w 0xce431588f918da 0x2e42e085c307a6 0x66a16bc23d01be 0x16415482ad03ce))) (q (q (w 0x273c5cc8c570aba 0x357465688411a56 0x1f840b884211072 0x37c16b84810936) (w 0x170c18f883f1066 0x2c9420580b90b82 0x64c1738ba68337 0x4046a2431f8b82)) (q (w 0x126c63641018b86 0x3152195c5c301b2 0x108442b462b85a2 0x34924fdc19b13bb) (w 0x313c0ee8b2594a2 0x32cc2d685d91326 0xa8457d846f02ea 0x2e6605188011472)))))) (q (q (q (q (q (w 0x14041078219059d 0x17642a181dd14a2 0xa8457d81751966 0x2e6426f88011472) (w 0x18c4448aa895f7 0x1384425885101be 0x346c12d48898b7a 0x2df40d48049008a)) (q (w 0x243420383071522 0x120432981711226 0xcac63680f70fc6 0x216406f806309be) (w 0x170c1e9884b10a2 0x215c195cafb1112 0x66c418819b13f6 0x33d20cdc223043e))) (q (q (w 0xabc3ad421f892a 0x1ccc44049fb8936 0x1574351865b1312 0xce415188dd0326) (w 0x17041e985c701be 0x1ca43a747338172 0x2aa637886ed0c7a 0xfac21f8cd712a1)) (q (w 0x1b5c2908aa913ea 0x21dc43785d50326 0x12346824afb8b82 0xf4c3998afa9733) (w 0x2bee11180b90336 0x15740d5818d0561 0x273c130825f1aa2 0x8f42058b991a56)))) (q (q (q (w 0x2e42e085c701be 0x1efc2188cf2974f 0x1d4a618c5d50bfa 0x374378863d19c6) (w 0x2b3c6b389f503fe 0x337c618828319ae 0x20145f188ff1386 0x17041e9840b10ee)) (q (w 0x1d4e2708ba70172 0x2bee111819b15f6 0x212441980df0545 0x66c1118afb0547) (w 0x31562ea886095f7 0x1f8c2ba82bb149d 0x213a656c80119c2 0xb1447f804f0742))) (q (q (w 0x56468880f9098a 0x274c3c18cad026a 0x1bf4486865d0e1a 0x28e419b840508ca) (w 0xfe44308d331002 0x37c2e384bd07a6 0x31542fe843f0bf6 0x88c0cd8afb109f)) (q (w 0x33861508a38995b 0x254a656c223195a 0x338e69988590b7a 0x33d62ea8951087e) (w 0xa843e2844f19c5 0x32b443085d519ea 0x37c2e38afb0336 0x337c6784cad8446))))) (q (q (q (q (w 0x200451c88ff08ca 0x17ec1b8854310c2 0x33866708c550bfa 0x270c66f843119e1) (w 0x1efc4a88be311fe 0x30b2671c8611002 0x218462a815f1a66 0x338467182a10f8a)) (q (w 0x2bec0cd8223195a 0x2bec4188afb1096 0x1ccc2708ba695f7 0x2e9e21088a88e67) (w 0x270c46988dd063e 0x2e41e983390902 0xc1c451431f8b8e 0x6ac1588a91026e))) (q (q (w 0x1574130818d0352 0x35446a289cf1a56 0x35f4152831f09c2 0x171c06f823d0816) (w 0x2e42e08afb0336 0x2aa4437431f8446 0x2544290843f07d6 0x2e42e083d312ea)) (q (w 0x186c2b68ace98ab 0x32b62ea82c3100a 0x33ca62ac87718aa 0x21b447f845d19be) (w 0x32b43df8951100a 0xc7c62a887717c6 0xc7e57d819b0446 0x35dc51c89dd1111)))) (q (q (q (w 0x21842ea885710b2 0x54c2408c389113 0x23fc3f187c51386 0x215c4008a9b1aee) (w 0x21845f1cbe30baa 0x2bec0cd82231112 0xc7e18f884b063e 0x170411e8d7b04c1)) (q (w 0x242c4194c3981be 0xfac21f89510506 0x259c4b883d30b82 0x2cc0a980f50caa) (w 0x1f8406c8d770f86 0x20c441f85d51536 0x2bec18f8a9b9092 0xfaa0cdc2230336))) (q (q (w 0x17245a742239552 0x197c082431f8b5a 0x26c35f825104d2 0xfb466e82f30482) (w 0x18c02b805112ce 0x112c22086fd0dea 0x2eec2028c6d139e 0x2e6424585c107a6)) (q (w 0x1d3a04dc0b90b86 0x30e2134c24d0fbe 0x37c438465f8172 0x2cbc2ae474f8f66) (w 0x194c34d86a901ee 0x21c411e8ccd0dc2 0x170428a85171086 0x1f7e3d983d30172))))))) (q (q (q (q (q (q (w 0x216c3ef85c710e1 0x66e0cd874f8e9e 0x14123efc5c11805 0x30f43db8a730ac2) (w 0x2bee3d88c0b0a16 0x35cc597ca731165 0xb3c57d8a911766 0xa94157879902d6)) (q (w 0xf4c510875b0352 0x12f41fc83e30846 0x1e7c24585c30c06 0x342415080a30f46) (w 0x1402083048eb7 0x29443db8a1b0776 0x142c61e847702aa 0x12f43d88c0b15f6))) (q (q (w 0x2b52020c2a10f3e 0x1aec2a985c90dc6 0x138426f8bb317de 0x5ac25e84230082) (w 0x38c07287991722 0x28c684875b01a2 0x102c1fc83e307a6 0x8f42e0848b0b86)) (q (w 0x10fc5a840418f46 0xfac1508305860e 0x24344c4879713aa 0x1a6c351897d0f6e) (w 0xf4c62481930a16 0x8f43ce879f0b82 0x1b8e0cd80410f46 0x1e5c30485c917dd)))) (q (q (q (w 0x9ac01189f50ede 0xf8c06880e501c2 0x170c20583d307f2 0x137c11e85c10916) (w 0x33bc3cc85530f62 0xa843cb40238f46 0x8c4a98cc5089e 0x1b8c3d88bb30aa6)) (q (w 0xfe41f18423063a 0x170424585c3097a 0x8e0cd80410f3e 0x18f4020c67704a5) (w 0xfac18289d484d7 0x19543298967121a 0xf4c349878509c6 0x170c5cc87e5100a))) (q (q (w 0x335c35a824c860b 0x142c43983050506 0xce4419886f0326 0xfe41f1842307a6) (w 0x122c2e1819b097a 0xb5a182c0b90b82 0x15bc0ee42d78202 0x175c2ec854319e6)) (q (w 0x10fc2fe860119d2 0x335c04d80d111ca 0x21cc54489ab0ef6 0x20143f28bb31ae6) (w 0xc1427082d71066 0xfe41f1842307a6 0x1704245840b097a 0x170c01180b91732))))) (q (q (q (q (w 0x142c555885c8047 0x26e2e1848b066e 0x17f421f8a810211 0xe2467f85c90b22) (w 0xf8c1e984df19de 0x259c418833707f2 0x23e44f587750dea 0x122c2e1884b01be)) (q (w 0x1e8451c82a10146 0x1e84418809b10b2 0x12f41fc83e30846 0x2a0c2ca8cdc8213) (w 0x32e40df80571442 0x259c04d810918da 0x1bf437a86b10cba 0x20c442580df11f2))) (q (q (w 0x170c24580230f42 0x108c18e840b07a6 0x66c25e83f907c6 0x1edc5ce85648047) (w 0x85c4a8850b187a 0x1eec60c8d090542 0xfe43cf87a10f3a 0x23fa04dc31d0336)) (q (w 0x21cc61181098a7e 0x17540c9850b0dae 0x1d4c43b880510de 0x2e42e083d30e66) (w 0xf8c21180230136 0xa8c0cd84bd07f2 0xf8c21180230136 0x213a10bc4bd07f2)))) (q (q (q (w 0x20c40598ce10dde 0x33d2151c84b10c2 0x30b40af86ef19c6 0x212c06f85c70546) (w 0x85c43085d51a66 0xf8c21180230136 0x17f2011c4bd07f2 0x13941f6409b8b5a)) (q (w 0x1bd431e89670aba 0xf4c06f88f90dfa 0x1eda10bc0b90b82 0x143428787b1187e) (w 0x253c3d7879f063a 0x170c10f82168547 0x21b42108866842f 0x102c2868217043f))) (q (q (w 0x3dc19287fa842f 0x1bc4373865d121a 0x37c41c82e707da 0x85c41f88330842) (w 0x85e2de83d30172 0x215c41884210655 0x143c60e8872860b 0x21bc21084df10ce)) (q (w 0x102c1f1810110da 0x14dc13e4101842e 0xb3c54884f5041e 0xa940d4818b02e2) (w 0x315c130855d0fc2 0x273c353849b0506 0xb5c6a884df1a56 0x20cc420823d01be)))))) (q (q (q (q (q (w 0x2e410b8101107e 0xf8c15183050b82 0x66c011840b07a6 0x3da080c5c30c06) (w 0x6fc2ae821794ea 0x222405c865f0326 0x143410f85c701be 0x4040cd80230816)) (q (w 0x6ec2ae42d789c2 0x171c06f865f139e 0x30c20ddc0b90b82 0x21b460f8cad094a) (w 0xb5c20581bb10ee 0x8c15181011536 0x21620ddc3e30336 0x6ec430884b17c6))) (q (q (w 0xf8c1518a9b05ae 0x8e080819b0046 0x682080c53f128d 0x1d3c011419b83e6) (w 0x6ee08489748047 0x15842c642a39846 0xc165588b6885af 0x2882192c0e313f5)) (q (w 0xc92195c0e5035a 0x69c0fe4337847a 0x13cc67684f683fb 0x308c084858a8673) (w 0x140a084cb9d0abe 0x154c2c544e58092 0x197e5c886c88b2b 0xbdc4b783bb0b1d)))) (q (q (q (w 0x13d427985d716d2 0x14dc55a8b530b5a 0x1ad638784c28d4f 0x2df236bcd230a05) (w 0x294469646e3801a 0xa7c47f8be48ddf 0x251c6904733959e 0x2c00886fe8e9f)) (q (w 0x3646874753802a 0x1f7c42d475b81be 0x222653a824c909f 0x276a472c0d1029d) (w 0xeec16b497d85ee 0xeee29e858e85af 0x7724d5c4650bf9 0x2e8c2b18561069e))) (q (q (w 0x14fc2d685d70bb2 0x158438b453d8a7a 0x14fc0ee49cf8abe 0x27ee29e85fc93b7) (w 0x26ba540c1ef0b1d 0x26be26f8bab1a52 0x13d2544c0050341 0x13d2540cc7b1502)) (q (w 0x17fa54dcc7b03de 0x2ff22ffc5d708ca 0xaf467d4aab8352 0x2b560d48504857b) (w 0x13cc27a89a102f5 0x5ee29b8ab50b5a 0x2ad634186f51985 0x17e257dc5d91961))))) (q (q (q (q (w 0x31ea5a7c54108ee 0xc7c2fe4b5389be 0x17e42d68c7a9733 0x2f9602880f897c7) (w 0x2fbe2a98bb310b1 0x18025fec0051869 0x2bee14d85fd15f6 0xa6c0ee85470c01)) (q (w 0x302e17f83389807 0x344c53e4c19800a 0x10ac0824c1d8a86 0x307e17083388857) (w 0x772618c46f15f5 0x6341274a35946a 0x28421c83e09873 0x31560728d78987f))) (q (q (w 0x20c040821b1a95 0x20e1ac83e48103 0x1a3a1f2c5c30a69 0x171c54145358a12) (w 0x2a0e2e38aa08d1f 0x304243dc2d510f5 0xf6424b4aa18b76 0x4662df8118892f)) (q (w 0x2422168c2d10c99 0x1e94032464d8b82 0x24262f1894280cb 0x326a4a1c2d3164d) (w 0x16ec37b4b278b7a 0x30462db8d0a8def 0x341a517c5b7145d 0x143c0304c6d8b8e)))) (q (q (q (w 0x95e2de825680c3 0x2bc24b9c45712e5 0x16e454a4af18b86 0x318e1698c62952b) (w 0x31ba553c5bb154d 0x171c1924c6f8a22 0xcde2e18336864b 0x302040c2130101)) (q (w 0x16fc62440c18b96 0x260e2de89828427 0x345a35bc2bb0d6d 0xe945e04c498002) (w 0x28862e38a209783 0x2c12195c5c70655 0x142452a4b058b7a 0x326e1698cd294ab))) (q (q (w 0x5e2403c5c3100d 0x21ec38441798b8e 0x31262e38c488e13 0x326a656c0d91a5d) (w 0xa842b34c9b8e0e 0x1c262dc87088acf 0x2a7a4e0c0631381 0xde44a14a9f85ce)) (q (w 0x33164b38a9e9963 0x17f430085d913b5 0x250a669c29b13b7 0x27343294cdd835a) (w 0x322e645855099c3 0x2e5a671c19104a5 0x2e52674c4df0ad6 0xb7a5cac7170ade)))))))) (q (q (q (q (q (q (q (w 0x33b600880150016 0x33be418850d10b1 0x226467ac41d1139 0x25c4481826899f7) (w 0x1dbc18f42698326 0x94a67fc2690bfa 0x341612080d51aa6 0x22b258dc9711635)) (q (w 0x10744674d078842 0x107441f4d0b916a 0x17842114d0f9076 0x26ba2f0c5370ca2) (w 0x14dc32885e1083a 0x26be1838b548bc3 0x2d56011841f10d1 0x122c134871916c9))) (q (q (w 0x21dc07d86550cba 0x219c08480630a1a 0x2d964378873100a 0x334c592c09b1649) (w 0x20143e38cd708ea 0x2d940a8815f10e6 0x27a25b2c02310d2 0x19741348719087e)) (q (w 0x142c03180fb0caa 0x1472689c86f10ce 0x220c0d880d505d6 0x1a0c3668cb901ee) (w 0x11d413480630caa 0x219c3e381930a16 0x344c0af840b10de 0x212c011886916ca)))) (q (q (q (w 0x122c2468aea81ab 0x2d5406a451d8902 0x2bae20f8d0681ab 0x21a45aac41d10d9) (w 0x35601180d516cb 0x1324683c8f101e9 0x270a689c48d01b2 0x120424588771406)) (q (w 0x33ca689cd1316da 0x18042b785d70a82 0x335c23a8afb0bfa 0xecc689815f0f8e) (w 0x21cc402886700c6 0x2d9420f8bb30bc2 0xfe441980d510d2 0x11d45ef40d58046))) (q (q (w 0x254639989509a27 0x2db206ac0d50f45 0x1a5a68bc0630766 0xfba34bc2cf045a) (w 0x1db449b4d1b80c6 0x11d4380476d8baa 0x4c004800f0f82 0x49c521808e9a43)) (q (w 0x130c0a283a10216 0x22e4446848b00fe 0x348423b84650f12 0x49e011843f08ea) (w 0x8fe6ba823f04a5 0x348623084710f69 0x8fe31e868b047d 0x32603780c90265))))) (q (q (q (q (w 0x2232691c37f1285 0x242694c45d08d6 0x34b603f814d071a 0x15ea697cd4f0af5) (w 0xc6c2824d37875a 0x118423880169a7f 0x119c23787ce802f 0xf642e8842e88df)) (q (w 0x149469b442f892a 0x1a5269bc3e5068e 0x1b6a145c2850516 0x10143d383d90a6a) (w 0x243424583831a8b 0x207c55588249a93 0x31c4a24aab98ee 0x12c02389a4818f))) (q (q (w 0x243449d8aaa928b 0x1832555c48b01be 0x311a6a5c6b10eee 0xf6c0204c478b7e) (w 0x122c15484050b26 0x171c13081ad0816 0x27046874041847a 0x20ea6a7c4bd0046)) (q (w 0x164c64a4d51883a 0xe5445987fb059e 0x17845488501060e 0x5c462388af09be) (w 0x2bc46a8841d0fd6 0x108401183f90c06 0x24ec486865512e2 0x9840d48c57054a)))) (q (q (q (w 0x37c2e386531226 0x34a2578c0d5047a 0x204445c895119be 0x315c1528af1083a) (w 0x35401186531226 0x2bc46a78cfa95e3 0x108425e802301aa 0xa946a58c5695e3)) (q (w 0x11d42fe86970b92 0x57c3c087c30542 0x3dc07a805f02a2 0x20ec3fe80df0b8e) (w 0x194a64ac48b0046 0x27a264acc951556 0x57c42280f511e2 0x1ccc3e1843f0546))) (q (q (w 0x32544248bb112a2 0x8c3fe883b107e 0x1460f4c9581be 0xe5418d850f065e) (w 0x2a446858501060e 0xc7446484df0bc2 0x122c3838040983f 0x31fc47647078b8e)) (q (w 0xc7446e85e11522 0x23543d3869098ff 0x2a44132818d0322 0x164c183825104a6) (w 0x270c24084050806 0x81c60f870718fe 0x315c13082a50352 0x243449d8a79188e)))))) (q (q (q (q (q (w 0x194c32c89711226 0x32544e080630caa 0x37c20585c707f2 0x2bc406a823d0046) (w 0x20ec20f8838983f 0x2bae575889c98ff 0x251c03d81fb0111 0x1a5c06482c50dfe)) (q (w 0xa8423a8d13018e 0x203454b87cd0fd2 0x2a42063c04f083e 0xa940d482cf165e) (w 0x37c2e38c5704c2 0x1ddc4124b2f847a 0x2cbc35786b113d6 0x311c4578bb30aa6))) (q (q (w 0xa8455586930d36 0x22643f587890f9e 0x57c0ac80c71022 0x3dc07a805d02a2) (w 0x180c11e80df0046 0x1c1c6064b2f8916 0x25c4489890d1276 0x122c59786550ca6)) (q (w 0x337c446470781be 0x254415d847708ca 0x204445c87eb0f9e 0x5440af8159018e) (w 0x1d4a063c0f701ea 0x254466f846108e2 0x2cbe20f880d1152 0x137c4be84311119)))) (q (q (q (w 0x22bc4a88cdf1386 0x2cbc40888991172 0x244c6238c57054a 0x31c32a865312e2) (w 0x307c63f8aeb0e0e 0x35411e802301be 0x107442940c795e2 0x345a578c0230e0f)) (q (w 0x308c3e2885d02be 0xa9455588611762 0x2bc442b851d181a 0x107c42889c10ca6) (w 0x8c06388531062 0x337c69040c781aa 0x1eaa28ecc4312a2 0x307e0118af1883a))) (q (q (w 0xbac20086311935 0x14344df890d05ca 0x2ecc12987b10d36 0x174c19585530cee) (w 0x183c54185910b3e 0x102c2e3860d1202 0x3256245823d0f66 0x62c2fe83f309ed)) (q (w 0x164412882530506 0x2ecc18f85530c12 0x326e62387b109be 0x35242d282eb137d) (w 0x1a6c486848b080a 0x18a266fc6a10e52 0x27c43688cd900b6 0x337c07280e104b2))))) (q (q (q (q (w 0x1a1c11e840b0b8e 0x14340c982a90d42 0x13a426d8ba293e3 0x17e456785210ac6) (w 0x17e60c985bf19fe 0x1de466fc2390b19 0x1ed40b083a10ac2 0x11c426384c30f2e)) (q (w 0x17e421f847508c2 0x14344f887b7063e 0x107c3d487b30f3a 0x1a8c38a86a10e52) (w 0x8f4245879f1936 0x5862e380230f56 0xe0c647835f03c9 0x1edc1f283b30a1e))) (q (q (w 0x1ec45d985e10aa6 0x1ea420585e307f2 0x1a843a1869b083e 0x1e7c64d86a30e2a) (w 0x8f460f87af0916 0x31c3d080230f56 0x32520f2c0d50b8e 0x1a6c0f2891302c2)) (q (w 0x122c11e85c71936 0x3543cf8c1f0f5e 0x1eac20f87a90f42 0x2f8a0b0c0c70046) (w 0x10fc29081e5983a 0xecc2878c8f0af6 0x2ecc2f085530f6e 0x1c5462387b109be)))) (q (q (q (w 0x1dcc3ba863d0e86 0x107c3d481610eee 0x1e8411e83f90f3e 0x307c3d780230f56) (w 0x9ca06ac0c701aa 0x1e6415f856b1a42 0x120424689c31372 0x175401187ab0f3a)) (q (w 0xafe23a8cea82c3 0x130c3d88b1b0e1d 0x14841d9850f19d2 0x11c42fd87b70f6a) (w 0xa8c3cf843f08c2 0x1ea40b089510e66 0x3543dd85d5083e 0x1e743d58c1f0f5e))) (q (q (w 0x31e01180c70f42 0x16bc2eb8b5707ed 0x4400a82d881ab 0xa8e17e82fb069e) (w 0xccc19882e51a99 0x1e9c1c08b3685b3 0xbf62e18403104a 0xd3e029830b0811)) (q (w 0x250a0d8c1930361 0xeb455c435f8076 0xf441ec86db07ee 0xbd22fcc4050f4e) (w 0x3745f249f18d7e 0x37606e834e9573 0x2094202820b1201 0x5e217ec5c305fa))))))) (q (q (q (q (q (q (w 0x227a0bcc193031a 0x29a653488a50a16 0x1afc33d81b105e9 0xc2c1ac86230c4e) (w 0x143c5238883191e 0x1c34365868100c6 0x7fc3ba8b0a8363 0x334c4f587350ba2)) (q (w 0x1f0c201862708b6 0xe8c41a88430ffa 0x178c0318323069e 0x29c05a80b10b86) (w 0x174621f85750916 0x334c2b182310b19 0x20e440687cd152e 0x3e421f83a10ba2))) (q (q (w 0x2c426384c906aa 0x11d45cc42318916 0x122c2e187c719ae 0x17460588b551276) (w 0x8c20581b11065 0x2d542e8886710e6 0x6c620f80a7016a 0x335c23a89fb17bd)) (q (w 0x8c0d88b650f8e 0x8c43480c70162 0x17462e1876a8363 0x313c4a3869700ed) (w 0x20643f78cc90266 0x17e203bc7d30542 0xabc60689310d96 0x16bc1fb80770936)))) (q (q (q (w 0x2f041508d130bfa 0x170c05180630a1e 0x232c20580df016a 0x20fc05887d308ea) (w 0x233c57580c70362 0x72a03bc41d0046 0x1ac4154867719b2 0x17e431486fd1262)) (q (w 0x1a043658a470616 0x122c20580df0b86 0x2aac031850f1782 0x1c322fcc7c30fae) (w 0x17e421f8c8f1556 0x15bc3fe8afa8bf3 0x220c5d982a30a1e 0x13240a880f11326))) (q (q (w 0xb8455586cb0e1a 0x17f42d785d707ee 0xecc2fc84750542 0x29c05a80b10146) (w 0x24ec17e45f98916 0x251c3fa42fd921a 0x5440ac8697189e 0x194c4e980f90f22)) (q (w 0xa84689806305fa 0x209c3ec8c0f108a 0x2d405880a30bf2 0x17e6245840b01be) (w 0x243440f8cdd18ed 0x2eca3b5c48b01be 0x313c4a382c10432 0x1e1c0b986971326))))) (q (q (q (q (w 0xddc3b5865313a6 0x175c1fb89a10ea6 0x344c2fe85af0bb2 0x20343e684750542) (w 0x1dc2fc841f18fe 0x2c430180a30046 0x37c06380a7016a 0xe2c06a40778362)) (q (w 0x8bc2fe8b510b1a 0x158c2f0817d0542 0x1f4c40c847519a6 0x8aa06ac41f083a) (w 0x6ac0d681e30c46 0x1434368824f0396 0x1f0c3ea85bf0326 0x344a115c40b047a))) (q (q (w 0x8be23a82a113f6 0x58c117822b0f99 0x1c342f0823101e2 0x2aac32986810d36) (w 0x1dc2ba841f01aa 0x2d405880a307f2 0x6c406f80c7014e 0x15046b0888c80ef)) (q (w 0x264c04d85d71862 0xa846bb8cb302ea 0x204405188ad08de 0x8c06380b10f9e) (w 0x20243c440d580ee 0x18044c9852102e6 0x2e8c10c8afa81e3 0xa8404d89930d2e)))) (q (q (q (w 0x28544a3422b82e6 0x2a42118c173058a 0x49c52786ef1906 0x29cc03f8231059e) (w 0x1bac44683a10fd6 0x10fc23b84650986 0x274c3c481730456 0x20ec55586530e1a)) (q (w 0x35425e848b0542 0x6c406f86030146 0x8c03b87cf1022 0x2c9206ac0c70162) (w 0x11bc66982a102ea 0x49e3e78811115a 0x14f4115c9ab1119 0x1e2411c851b05ae))) (q (q (w 0x5f41508c7f13a6 0x2aac2118653063a 0x1f3c06a8127097a 0x2c401183f900ee) (w 0x1de0d880df018e 0x6c42c85091105 0xf6c06283890042 0x287c202830b0b42)) (q (w 0x24ec486884d0b86 0x132438889b10e1a 0x3272062c48b0766 0x2fbc41240d58a1e) (w 0x213442d85c31a92 0x49e49d890d0916 0x1a5a0d8c41f10a1 0x1e0c1508d0d056e)))))) (q (q (q (q (q (w 0x5440ac81630fc6 0x1f1423a8949018a 0x214c20e88571002 0x212c06f80a30046) (w 0x1c344818126818b 0x122c1d984c90e1e 0x314057815f0362 0x107442b884b01be)) (q (w 0x215a062c02310a6 0x31442e841d045e 0x8c03b8853018e 0x49e03b884a818b) (w 0xd5422283a308b5 0xd3c38684c9098e 0x57c09380df1556 0x252406287c5015e))) (q (q (w 0x122c426885b0bc6 0x8c429841d10ae 0x5e203bc077018e 0xafa062c40b047a) (w 0xd7a093c5d517ce 0x5e620284070912 0x116a15fc0df1391 0x13241aa803b06f2)) (q (w 0x241c24b86eb01f2 0x2bbc3fc80d902b2 0xb5e1fc88e7112a 0x175c1b98b9515f5) (w 0x17f404d81331326 0x20bc150816b1a26 0x2c43ee80a308ea 0xb5a1afc077018e)))) (q (q (q (w 0xb5e32d89eb0e2a 0x18a466c850f0b05 0xecc1a788490a42 0xa941538b2f1a26) (w 0xb5c357874718ae 0xd7c57787f902b2 0x171c06f822f11da 0x239c44a87dd10ee)) (q (w 0x1dc2f183f911a6 0x107405380b50162 0xecc5b842d7818e 0x3640ac848d00c6) (w 0x1f643de87c30f9a 0x1f0400b8950869f 0x62461b40178162 0x49c1afc00f030a))) (q (q (w 0x35c420f83f9002e 0x1f4c084834e802f 0x107c00b8bb10f82 0x31c058841d05ae) (w 0xa6c3df822a802f 0x17544088be71ae2 0xb5e2ea8d768457 0xa94688846512a1)) (q (w 0x8c40883f918ae 0xec1918cb0869f 0x1c5407c89070992 0xd3c357865b13d6) (w 0xb5c4568159091a 0x8ac3f580d910d2 0x8c00b88b90f9e 0x29c05a80b100ee))))) (q (q (q (q (w 0x11c46784017818e 0x9cc25784b70077 0x200461186191712 0x14242bd422b8baa) (w 0x1c4c2a0874310b2 0x12bc2a984c919e2 0x148456d8a850902 0x178c4a0876d04e6)) (q (w 0xecc43085d51002 0xb5c230803a85af 0x49c42e87c502be 0x20046b8822b17ce) (w 0xee430841f10a2 0xd8a093c80112a1 0xb6436d83210a4a 0x216408b80ff0a12))) (q (q (w 0xa946748629027a 0x344467880a5015e 0x11d423084710f8a 0x19c44d88127087e) (w 0xc2438c870f0e22 0xecc50f84c90616 0x2144426885b07f2 0x56406c8861083e)) (q (w 0x1dc01d87e3091a 0x8c429841d10ae 0x217201dc017018e 0x2004430803b0212) (w 0x20da01dc077002e 0xf642024077860e 0x188c32580c2814b 0x14b465440af8f4a)))) (q (q (q (w 0x33641d685830b02 0xf6c64040c38db6 0x13242228b1c81ff 0xf6c202411786aa) (w 0x2e6204bc0af012e 0x30a093c4750542 0x2ed41f2860f0552 0x1d0c649813d8f62)) (q (w 0x323c38c87130c7a 0x1ecc3d2811b023a 0x8ae287823d0916 0x34dc64985570515) (w 0x18f43a1813d0a1e 0x8ac26487190e26 0x1e94318862f0c52 0x8f41d9848b0f66))) (q (q (w 0x207a09ec0bb0a1e 0x1e5c09e80e5035a 0x24ec1c180ff024e 0x1edc24585c3121a) (w 0x8c3d5841d0f5e 0x14845da857a824f 0x1e5c1508d131326 0x132421f8151023a)) (q (w 0x49c386873d191e 0x1eec245879f0a1e 0x1eac20e87af0766 0x1e8c3db80a30046) (w 0x49e01d87a1018e 0x1eac093841f0f51 0x130a093c03b0046 0x258438a842f163e))))))))) (q (q (q (q (q (q (q (q (w 0x45408d8c930d46 0x277a08ac48b023a 0xa2c08dc2ad0356 0x45c38c863d1926) (w 0x3943178629022a 0x122c2e1891305fa 0x2ae05580bb047a 0x1a6c386811f1925)) (q (w 0x1e7c2f087b10156 0x1e8c117823d0f2e 0x49c2ba894d083e 0x1ecc3d087a507f2) (w 0x1eac20e87af0916 0xec3dd80c70046 0x1eac3ce851c8157 0x10fc4ab40bb8046))) (q (q (w 0x1edc1d989510176 0x1ebc0b0879d0f42 0x2ac20f87a9083a 0x42401d80230f56) (w 0xee01d80ab0f3a 0x2d0a055c0e515e5 0x14fc3a740bb87d2 0x31e2fe86010bb2)) (q (w 0x311a072c23d1925 0x3084128411592e2 0x19543298971121a 0x37c0af80b101ea) (w 0x196c2714117847a 0x11d40b580c6823b 0x315c63886ae818f 0x285c49a411f81c6)))) (q (q (q (w 0x2aca093c2af01c6 0x53209ec3d10b4a 0x1f469681450972 0x8ae06f89d282c3) (w 0x274a16bc65d13a5 0xbf61dc822714be 0x76e14f88ff03b5 0x6ea190c3dd0b69)) (q (w 0x1c18041bb83b6 0xc8e47884c48603 0x311a08bc5c7022d 0xd3e058815f1aa6) (w 0x244c48680411819 0x10632a865312e2 0x2f821aac88901f5 0x288c198436388ea))) (q (q (w 0xa8c2eb8b9a86f3 0x2ecc5d5856107e6 0x355428143838a6e 0x122c02089c08717) (w 0x6240c3404181be 0x4f62c9813c875b 0xf960ca82eb09d5 0x2b3c4ed442f8a1a)) (q (w 0x49e24d8126888b 0x315a22dc3d91875 0x2ccc098446f932e 0x12e627d89c0892f) (w 0x2ba227dc4a51a81 0x1414489890d060e 0x2d7407c81a90ca6 0xbfa28dc0df0b8e))))) (q (q (q (q (w 0x142b983390692 0x2a4427f8b7d042a 0xa84063451d89be 0x24c43b085d0818f) (w 0x24a2071c2af01c6 0x7e42a6452d82be 0xb4c16a84008a6f 0x100607f80ae85a7)) (q (w 0x16e02d82eb1105 0x32ea29ec0571949 0x296a29fc2d301fe 0x82c2ad458180ae) (w 0xc246a2455b8c12 0x3860708cb48ba3 0x17862888513198d 0xe2e18383ff0715))) (q (q (w 0xf341b4836509e5 0x18261138cc08bf3 0x1a622e8c5d10805 0x126c07146478c8e) (w 0x174c154860c8c97 0x14241738b728ba7 0x237c1d985e08ce3 0x26fc2d489828bc3)) (q (w 0x1a660c9850d05ce 0x2b4a377c2e71675 0x4ec07a474f8ac2 0x240c5894137826e) (w 0x1d8605c80f48277 0x30aa3b5c1ab193d 0xd84036476d8a1e 0x148c285857c80db)))) (q (q (q (w 0x1dac526826086c3 0x1e4611e80a7016a 0x140427f804d1435 0x9444cc85f08f83) (w 0xa3c2dd80bd08ae 0x20962e28bea8be3 0x196c4c489eb1a3d 0x2f64568483587a6)) (q (w 0x25fa41bc5b9017a 0x13ba444c19105d2 0x18cc42c44ef8a16 0xa7c30046338e4a) (w 0x214c0118854912b 0x1b4410081ca91e3 0x31ea100c19300c6 0x31a2494c4f503ea))) (q (q (w 0x8c446493580ba 0x16442f949579182 0x155430745ef8bde 0x175423c45f3891e) (w 0x741c3460f8bb6 0x1c6432e80b701f6 0x24a4bfc70f12ce 0x2c1211bc3cb046e)) (q (w 0x2e4c07a80fb006e 0x33540268604932f 0x26861468c388c0b 0x21ea04bc401012d) (w 0xe1c1f58037003a 0x21a201bc0f501f6 0x4ca200c86b0046 0x8f423749ab9532)))))) (q (q (q (q (q (w 0x115c1e989fe88df 0x219c03188329393 0x56407a80fb01ae 0x20c46778c9c93b7) (w 0x27ee429872510a2 0x285e34c85a5153d 0x288e0c281890a05 0x33c2189c8150626)) (q (w 0x2a42527c4b10956 0x75e0eb81851ad2 0x13f252dc0ad196d 0x153c52fc1890306) (w 0xc242014a9789ea 0x2a44674831a9567 0x15d40c2800f03ae 0x2a5a0ebc3f9063a))) (q (q (w 0x74e0c4818303a6 0x19c622686710d69 0xbfa114c6470451 0x2452f84f7082e) (w 0x191e18e81890306 0xd7a338c3b30ce1 0x285a52fc31d082e 0x1d344b38a978172)) (q (w 0x4c36f880b0d9a 0x1c843fe800f0012 0x3c00980091022 0x23f2405ca5f0766) (w 0x202a47ec2e30a52 0x191c40541d783ae 0x4c00481d70e3a 0x110c5bc41d7801e)))) (q (q (q (w 0x202e2cf88228c8f 0x25c44818a3f0231 0x1c72411c1990b7e 0xbe440880230836) (w 0x74c29186de85f3 0x2400985751056 0xec189471d801e 0x2400982f894bf)) (q (w 0x60e0c48183001e 0x113405c83d30445 0x140c18882631022 0x6240c2800f0626) (w 0x1b7c3a687fd0b6e 0x297c41581d30e3a 0x3c00480130aea 0x6263ce81d7101a))) (q (q (w 0x1ff20c1c18303a5 0x6240c186df0a16 0x4c2ba81d7101a 0x1fea0c4c00f0012) (w 0x108440c41d38d3a 0x25ec2ae41d78312 0x2062111c193152e 0x88c3808189083a)) (q (w 0x1d3439086dd0e3e 0x2436f81d70dfe 0x3212004c00f0026 0x60c548835f062a) (w 0x61400785750012 0xc6a004c1891032 0x358c2f5400f8726 0x2dda009c5210d7a))))) (q (q (q (q (w 0x115447e4183890e 0x6260d6819c830b 0x140c27f82150ae5 0x75e0318c6a833b) (w 0x2416d82df16f9 0x281440586ec842b 0x65c680426387d6 0xb6e2df86f7051a)) (q (w 0xf4c4e085f7153d 0xbe62dc8a3a85bf 0xc4e2cb85a1080d 0x20a21c9c5db0641) (w 0x16444c0448787b2 0x274a2c8c5a10b3e 0x16c45d146dd81ae 0x1bfe2c885e88dbf))) (q (q (w 0x852380c0a70c4d 0x242a10ac71b0016 0x20da0e9c3d303a6 0x357c07f471b851e) (w 0x314c202471d9892 0x2be057862901be 0x1c7e05381931a09 0x259c481896507cd)) (q (w 0x1ba40e547218b7a 0x202e22884ca8e9b 0x12e241bc06316e1 0x7dc5d544b9847a) (w 0xbc1fa81a70342 0x259601d88ee91fb 0x5cc04983910111 0x7bc4e7858a8723)))) (q (q (q (w 0x58c52a88ed03ee 0x11cc00583910f2a 0x22a43dd818b08c6 0x9c0f7843f083e) (w 0x57c14783548723 0x23bc1c887dd0162 0x69401d81a3034e 0x1074469818b11ba)) (q (w 0x22a40318417118e 0xd5642487bb083e 0x25c4126828f12c9 0x2c40af80fb0caa) (w 0x27121c8c7bb00c6 0x25ee5d984df139e 0x1f7423a846308e6 0x62c1f983550722))) (q (q (w 0x105c463841d11a6 0xd56424841f1152 0x25ee1fb83dd12f5 0x23b43a783cf0b1d) (w 0x24145a283070a1e 0x1e543fc83b501b2 0x4cc0a8817302d6 0x13c40f781f303ea)) (q (w 0x234c4bd82e117ba 0x22a40318417118e 0x7be42487bb083e 0x2a620fac53909e5) (w 0x5cc0648093045a 0xac29088090f2a 0x1f9c27985f9004e 0x143c469818b105e))))))) (q (q (q (q (q (q (w 0x7d4454884911da 0xd2417d83f71656 0xae20f87bb03de 0x4cc1fb84391665) (w 0x7cc00380330262 0x6940d181a703aa 0x62c1c887dd0056 0x22a420e88d31092)) (q (w 0x23f420b88c7083e 0x105c463803b06aa 0x12241d18a1e8057 0x6960538bcc8347) (w 0xae45c802b10c1 0x1b420d3c4e516f9 0x9320f7c0630dd2 0x1daa1aac0b1051e))) (q (q (w 0xdfc6314391850e 0xa4429585ee8873 0x12340d582b089cb 0x1ba61a982f489e3) (w 0x1b840ca83db08b5 0x2a9a22dc90309d6 0xb422d1c5a30b52 0x264028806306ba)) (q (w 0x160407d8125070e 0x196c334898901ea 0x78412640998166 0x6d456941e383c6) (w 0xd9c67841b589be 0x100a126c431071a 0x37c4868c751546 0x1cf46ad8c9c86bb)))) (q (q (q (w 0x20c4425835d0d96 0x2ecc2a983b309be 0xf0c1de8cf086cf 0x21e10d8086877b) (w 0x2dd21e1c59105f1 0x15ec49e873f0b3e 0x21522c8c5230b6e 0x23f642f84170076)) (q (w 0xc8a4bdc0631125 0x21744ed84810766 0x1e8468487e31386 0x20045768abd03b6) (w 0x23c420d885110a6 0x2504089843f12ea 0xc8e42f88fd0c06 0xc8e191815f0f41))) (q (q (w 0x33c425885711371 0x1f145a7829b08ca 0x20044a089750646 0x23f447885d50c06) (w 0x33a4678429b90be 0xc8e4008afb08ca 0x11ec219c433179d 0x77413c832304e6)) (q (w 0x293c4e189b90432 0x175440085410a86 0x217c47e88f1097a 0x106442b429b8536) (w 0x23f4478829b0647 0x1194678429b90be 0x2b9c684856b0ae3 0x5644dc843f0b7a))))) (q (q (q (q (w 0xa6c42c88530f42 0x212c57687e3054a 0x293c2ea82b904e6 0xa7c47e88f10f7e) (w 0xc8c42f880111fe 0x9ce42f88fd11e2 0x293c3df88010e65 0x23f447882731386)) (q (w 0x106c478427390be 0x2524428885f07c6 0xa7e01d885e8537 0x163452e83bf19e1) (w 0x1cc1e28b868573 0xae40b4856919e2 0xeee1e283ba8573 0x2f5443f82e11211))) (q (q (w 0x18c42f8a29089e 0x15d40af88310536 0x27a22b4c7c51a12 0x113c2b4885d07de) (w 0x20c414d80631a12 0x214a1f7c7c502be 0x21541f78569882e 0xc3a1f7c7a1053e)) (q (w 0x143c537888300aa 0x284c0e4487f8766 0x136c10e81a909ce 0x2e8c2c685050a42) (w 0x11dc2b845898b12 0x20042b0856319a6 0x16241d089fa8ae3 0x284440783070d9a)))) (q (q (q (w 0x304c04d8521087e 0x1c945d185bd09b6 0x15c4429885919de 0x34d418e822f02f6) (w 0x1e8403183ef0226 0x8be418829b10be 0x10fc05181731325 0x1d1440786330f06)) (q (w 0x216442e850f063a 0x212a2b8c90312ce 0x3ac2d4859b04c2 0x27a41248bc50b13) (w 0x1804283843f0352 0x34d42b885211826 0x2ecc42c83b30226 0x1b344b386d50d62))) (q (q (w 0x143c4418a790e26 0x217c3d0806307de 0x8bc42e88310536 0x17fc23b8cf1062a) (w 0x1b342b885210c02 0x18c0898d351106 0x8bc42e850f0f42 0x105c42985bd1062)) (q (w 0xa6c14f885507de 0x1c945d9885910be 0xc745d9841710a6 0x141e14f88550536) (w 0x9245e281b70b11 0x180421f89e90e42 0x1d1c38985210eda 0x29e435889670ae2)))))) (q (q (q (q (q (w 0x16f436a86cd145a 0x105c42989fb0e4a 0x44c69a831d10b2 0x217c3d0806307de) (w 0x20c4287829f10aa 0xa6c117885d0766 0x2bd2124c5070aa6 0x7445168c7b0e8e)) (q (w 0x1474183827d1482 0x154c12484df082e 0x217428783b30a0e 0x9cc3d08063045e) (w 0xa7c42a8831063a 0x1e0a117c85f0536 0x106442a424999be 0x217c11788570076))) (q (q (w 0xe242cd83e6845f 0x2eac4b3893b05c2 0x2164290870f0e1a 0x16e433889210986) (w 0xecc11785cb089a 0x28bc1c4885884e7 0x1c3c386891d1276 0x170c11785cb191e)) (q (w 0x122c2dc8bba8537 0x11344e584c2853f 0xee45b543ef8b72 0x1742283c16313a6) (w 0x21644288a6907ca 0x164c2d28a91083e 0x100c20281a9060e 0x1c34481890d18ea)))) (q (q (q (w 0x171c42d884d0e1e 0x1b321f2c57501be 0x2d24175805b08b6 0x6b418485a10b4a) (w 0x31d420184a7080a 0x143c06f85c7121a 0x333c4d380e688b7 0x116c365873d1482)) (q (w 0xd9c42c85b70a46 0x216c426850f00c6 0x114422181b1045e 0xf9411786030986) (w 0xecc0d8436790a6 0x212c3d0883106ce 0xb5c3a441b190a6 0x8741198c2b0f06))) (q (q (w 0x15b454c8adb059e 0x154c20f88510a1e 0x1f8c15d816b0c3e 0x214c0d88481091a) (w 0x1e8406f88311002 0xd720d8c84b10aa 0x15f456d873d0902 0x87454d852103e2)) (q (w 0x154c2b68a99059e 0xaec30181b509be 0x34cc47c42d782d6 0x1cf4521890d0bba) (w 0x200417e83610f06 0xbf610e822f0a46 0xb3a1b0caa51745 0x15b417e83679532))))) (q (q (q (q (w 0xb5c42c83610aa6 0x5ac15d80df1002 0x1e842268cad0fc6 0x21541e9822f0b8e) (w 0xb5e42588310362 0x153c0858371025d 0x2a6c35e81f103ba 0x137c2b68a99059e)) (q (w 0xb5c285885906c2 0x32b43f182bb02d6 0x20040d883d3089a 0x1e84418822f0bc6) (w 0x15d442a884b0b8e 0xb5e2878d388363 0x33c4613845f0265 0xbf635e854503ee))) (q (q (w 0xbfc236836509b1 0xbf427a8bab033e 0x8bc2f188ff0c2e 0x137c674842102ea) (w 0x20042b68a99083a 0xbf661f86f2833f 0x7742a7846d025e 0xb3c54d86bd03e2)) (q (w 0x6d42b68a99033e 0x178c40084df083a 0x67e0ba8603045e 0x108409980310605) (w 0xef4236807306ea 0x152c30e84a119e2 0x178c40089fd0476 0x1b3c2bf423b845e)))) (q (q (q (w 0x214439283b7177e 0x8ec11987830842 0x15d43d085530ad6 0x2164291883105ae) (w 0x5d4167821d045e 0x67c20e8bff10a6 0x8ee0d888570aea 0xc1c3f181570811)) (q (w 0x2adc02e84810952 0x15b452887830c3e 0x20c4167823b045a 0x212c42a87a101be) (w 0x8ee0d8885702ea 0x8ec54c856d17fd 0x90c3b5423b9002 0x244c57e8a830487))) (q (q (w 0x1d345ae8653032a 0x89c02e8157126a 0x2bf2181c0df0b8e 0x2cb21bac25b0486) (w 0xdd42d381951852 0x37c2e38afd1506 0x24c1e48850832b 0x7f21bac04f00c6)) (q (w 0x11b40888549000e 0x446099812908be 0x2bf40ca81b7147d 0x194c481891304b6) (w 0x44405180f70caa 0xc0c3c1807106ea 0xaec47f87e303be 0xa9416182c5056a)))))))) (q (q (q (q (q (w 0x178c400885b109a 0x21543d080df0b8e 0x20c416b81751096 0x67c42c85230b6e) (w 0x8bc2ba81b110ae 0x2b0c2c641118476 0x61c2af8b9d0b5a 0x656088885d1002)) (q (w 0x7ec1638437025d 0xd84126838d0976 0x16342b38b070b16 0x2d645ce84df13f2) (w 0x178c40081870abe 0x21740ca8857045e 0x297452741118222 0x20042af8b59173a))) (q (q (w 0x4440cac41910ae 0x1e0c06b8506833f 0x120425a8a430fc6 0x200430d861f0bba) (w 0x106442b819f10ba 0x20c442587a10222 0x143c2268a6a8363 0x106c20b885110a6)) (q (w 0x21740b183b9045e 0x2d9c2b441b78aa6 0x7f611787470e2a 0x1db411dc41b10a1) (w 0x12d43f1815903fa 0x290c2ee861d0902 0x6c42a981b70f06 0x67c42e88011062)))) (q (q (q (w 0x1e84088841910ae 0x8ea0d8c2c5043a 0x106442b81590c76 0x6de08887a101ae) (w 0x15a20fec3b30475 0x197438c81fd15fe 0x8bc0cf885d036e 0x44420c885702b2)) (q (w 0x2a620cfc84b0f42 0x5ac30f82cf0ada 0x67c3f182bb096a 0x20c40d881111002) (w 0x6560ca885c8223 0x342449185a116fd 0x67e2dc87c508a6 0x6b417782ed10f5))) (q (q (w 0x124459e8bd113fe 0x127a0d8c15f01ae 0x24f41ea83a7075e 0x187c2e48553140a) (w 0x6c43f182bb0c3a 0x298c53284811226 0x142c291819f14c2 0xfe4301885b109a)) (q (w 0x57c418884b08a6 0x342411785b90f8a 0x106442b87a10222 0x27a454982d0833f) (w 0x1c542c089d117aa 0x1d9c1eb865d12da 0x17a450287690ec6 0x6c62dc815f08a6))))) (q (q (q (q (w 0x204c57f8d1b05e5 0x21ec31883a70d86 0x6de1eb85b902be 0x274406d81ad19c1) (w 0x127a0fec59b0b52 0x25fc57f8b67074e 0x114c1ea81fd036e 0x27a442841b782be)) (q (w 0xfac4b3870f0836 0x17240d88529036e 0x1f8c15d84b50c3a 0xfe4301885b109a) (w 0x57c418884b08a6 0x342411785b90f8a 0x106442b87a10222 0xfa40c1419f833e))) (q (q (w 0x197448e871909ca 0x3d415382ab0caa 0x34240cf80d715ce 0x114c42d884d0b72) (w 0x1f143d0815f1096 0x8bc20c88570222 0x212a0c1c1950ad2 0x20c40c188551382)) (q (w 0x28e454386f10cba 0x215408887c5045e 0x1e8442888530306 0x272406f884a832b) (w 0x215c3d08d0902be 0x214c2dc81950842 0x215408887c5045e 0x37c31d41958306)))) (q (q (w 0x1c6432e884b1062 0x25240c1885513d2 0x57c117845307c6 0x4443e2841d10ae) (w 0xd820cfc1950f42 0x18c2af851b054a 0x60c42a884b1062 0x215c0af83e31292)) (q (w 0x1e8408887c5083a 0x4460cf885d032a 0x136c2298c870525 0x16dc2858a2f0eb2) (w 0xe242a988591746 0x1dd415482ad019e 0x172c42d89eb1262 0x60e24585c5045e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(4,1335409),(5,119860593524869),(7,68010194884595608055971974),(8,119860593524871),(9,517271073270058844266171789271034418380916),(10,119860593524883),(11,139094059819033),(15,10920940892388331790341),(17,16979255381),(21,139649050722388),(27,462830544345350767486093518102030509613076),(29,2072663),(32,21103644608690191010825628886476464148),(33,15167725703),(45,812122821762991257833175326725),(48,12101573059248096878609),(50,21761550277852453192908804),(51,62871559003799854343397511),(52,62871559003799854209179781),(54,9887945740058032709636),(59,115461676786389453430644798),(64,8338892201599882748047),(65,3431418694817707868166),(66,549707643026093256057979797638),(67,1076473571243581574),(75,465525885967543575225663612805292474023940),(76,71282204281095953565379753989927837721),(77,139103456428220),(79,1466523),(82,12618104422856517148694),(85,93696104843578564000686087),(87,2096542207670986993956507741074354085860446630393910706180),(93,33854018603818425759678508),(96,314474552378751811843661570103),(97,4416048466056957611287766147088211074752135209),(98,421967749017621098016838501415330152333316),(99,9335137985916090704029),(100,66498779238544706290983045),(101,14228357269),(103,14093884498193632993367),(106,99136086532888357612363801),(110,3468379739159299039239),(112,14647106643980540108804),(113,4686004471161141256223),(114,11363649245956488470569),(115,7464832944337904382841231724101673),(120,1551065097506326448537128204777969586784043127599874211865),(121,15827450544176243048456),(127,12618104422856248451091),(128,9335137999112176418975),(132,140204713058466),(136,2089012),(138,15385039450176544382996),(139,240188780588128432159266676761),(140,11363649242107861958661),(141,93696437024583479422476329),(142,15827743286948316479505),(143,26296424220610443178385433),(147,4685864846376405737503),(155,10330604557878645956628),(157,15385107033861393260580),(158,881479806750249125659288428580),(170,13356032097),(174,10330307299411780313096),(176,345764107516461582118808967110381446242440),(188,56826890384325049247278468474989518852),(189,9335137994715539505340),(190,139104395829405),(191,76776087722471077386100891),(192,4612122914324513988628),(193,517288355322819858198908529021183204859926),(194,940937193163764750515459170377),(195,17114734818),(196,49187358565167906931430174565333000196),(205,12684927108),(206,1144046261915730118),(208,11544076420),(209,29319661214948090383171606),(210,1338770269389297339037920937426948),(211,15168225431),(215,1324083581899038726),(218,15973785726),(221,1148557009375191202),(231,37480611392548597035008028),(233,26297272838395678129823769),(235,84627943648308485461057558),(237,1148557009375174818),(238,102266259734690),(241,1387137825576951828),(242,1139540463466594524),(244,93091568245876895357747245),(247,250085952787394322802864758806),(250,1085493419445952708),(252,130304879992992),(254,3062407236757427003399),(256,732891939054826197901163962393),(257,93696104699460627078701094),(262,2548009),(265,1387164214124281876),(266,8855419053362740609158),(267,1391626030229389320),(271,6443040822),(273,30528513220554930210021401),(276,32038674262801896899411984),(277,84628386433217748785111057),(279,1015860),(280,62871190005867435479146638),(282,1085497267938148553),(283,72845197002109745213046920),(287,4828269245277626858977304419140865604953636870),(289,2150098842696874520912291057254404),(291,12483715218),(292,1085498366039064592),(298,14130714927699797540944),(299,257522056942897136030431387656),(301,1396149973036613654),(302,11437512783995016241190),(305,20771540461079818391499963724577669140),(308,1032518465439133596883513319444),(309,324037385000190368336679920803713643367478193482252294),(311,1270082716897075218),(312,126941712344346214680379418),(313,38387564173825981261881396),(315,544759509646406076895413289100),(318,1144046262788087982),(320,1022421581635739802),(325,14905446626656480772125),(329,32038784983802034472189980),(330,76473413595259146729783453),(333,314470925711982442346562789428),(335,314474552489432276285918461972),(337,1031444175731146949),(344,38085074311364760144543774),(348,596752991886764421093663055924),(350,1148522919883980959),(351,86867257270295),(360,30225949719762040749342724),(361,1540295950055694403),(363,1013372045612187689),(364,29961965646353279914391515904291907012083186728964),(365,114859316620751259287593005),(366,950348591616016516),(367,250090185208498719256916205588),(376,11953868503918762827780),(378,11953940565911115702276),(380,309521886043794948981476966473),(382,1017931177758515355),(383,954875284611965060),(384,1067478469435760787),(386,5071199145442766368483966113276061),(390,1468216364308684806),(391,1468220762757849094),(393,1540298698364862486),(397,963883583378350214),(399,14094442945647475433566),(400,1126024166355148978),(401,14429192244),(402,4685864854622742921247),(405,28412966863738020437499911),(411,4685864854622742945823),(412,1139536614974324868),(415,309514329408786528776199782420),(419,15053020595190753755202),(422,140203907457186),(423,250093206342352544623625445398),(426,11363757328497979400217),(430,15238028470082760794137),(431,14362935459),(432,140203706007649),(433,139104999874717),(435,7010555477212431384733),(444,257515709381291294091886379016),(445,1585320401323024416),(446,38388006895679902000398389),(449,1139543212245557345),(451,1531274456545656852),(453,767591133019603488179403284530),(456,170158797070203461017491916287379673071620),(457,1148542164492001458),(463,1085485721589112977),(470,17114734755),(477,1139543210634641553),(480,72846082621492610465308804),(481,309517654655852345189689081929),(496,981902380739747986),(500,1842030525603495980),(503,37783433305411993446514748),(512,139102583947318),(513,1540282755446259734),(517,67),(531,1585320401255948368),(532,13577312602188096593959),(533,10404391531424638009371),(534,15385107004170954899476),(535,107598678045244540498288645),(537,1126025815756857522),(540,32040039506527430682140678),(546,1139543211641258146),(548,99135754568056224505733137),(567,287228385538451353318900047892),(574,1135030266232471708),(575,12986944728737324933137),(579,8376944686985552994818397932314679),(587,4462669911486872354917104068214924),(590,144295676237479092629783422816950273032236),(593,68009604521225754697244822),(604,2352974937655355013874126740987924),(622,27112800355),(625,10330613552982870097937),(631,881448370989410184922258546724),(632,171519927166726102178994172085562847338535),(637,140204712927439),(638,125909249663140),(652,1135037413527748780),(655,1144052860663316666),(662,84628386433217747979804692),(664,114861087508177387602190381),(665,13429734148748914294828),(666,13134590742770001485897),(667,8855504633850288914592),(670,123615875086324775648419849),(671,1012738319646873103254794985476),(678,1080994217999302828),(679,1135039063399170220),(680,1648386740299874350),(685,7748786679091591310113872567451711),(686,11363577185613537116185),(690,1148550410023805104),(697,1144046262788145326),(699,314474553190503132176749076500),(712,309519166034501308107826266180),(714,132506990280815),(721,4612172453919945285661),(725,129359564235807841105625138),(744,3969998171224803875597914686909062012364570628),(745,14093884494344268242999),(752,13577884560991651110985),(759,1711436585126035516),(760,37783433354946639397535773),(761,14093884491595690663998),(763,2793753),(764,72543998803600184572494024),(770,140203907653767),(772,89464680084040120937947153),(775,9408970004258476425420),(776,1148550411030200482),(780,140204511731934),(785,1751936540138848260),(786,38388006895662306659917849),(787,1769950938648330244),(788,1787965337157812228),(789,262470492295739760873408970758),(790,124824616366432827151122451),(791,1823994134176776196),(792,1842008532686258180),(794,66499000599473590939918484),(795,28412966809694825110355993),(796,12618104419006816870422),(797,10330505466592283009046),(798,3547445),(799,10330415389651463372805),(800,12581062293378654568473),(802,126033542186047456325828627),(803,14020088509751603503195),(804,1769972931565568044),(805,572022029701013535),(806,11363577188362718978073),(807,10330559509787811454981),(808,139104396026076),(811,79169736351753),(813,3514649),(814,3547417),(815,12064553466461813907462),(818,3318043),(819,3350811),(820,3514653),(823,2393557084698662332589892580884502),(824,37783101282034715055530057),(827,421971238626495623837783361260723659489286),(828,3252517),(830,3252519),(834,3449129),(835,3481897),(837,3547433),(838,14352044320389790793794),(839,1396163716931960851),(840,1783483730447679532),(841,76473450326595713371463825),(842,1819512527466643500),(843,76472675513805021669228689),(844,30528992889953937791459348),(846,2810165),(847,8117414156583860125844),(850,115154169283443240294711316),(851,9335137994714801209506),(853,3449143),(856,3547447),(857,14942340130748496445506),(858,1873550777609060432),(859,9408924967158731235485),(860,103365905481791),(861,27381235811),(862,138554573168781),(864,3252549),(867,3252551),(871,3023177),(872,89464237222577360865640456),(873,562996686222671901),(875,1144046261915467942),(876,26643038307),(877,14610298737421724516418),(878,84628386289094863456772113),(879,15973638241),(880,126035018231867610875183154),(881,15168225427),(882,130568490055422470280331314),(884,11953940565911451246596),(885,12986944727638752878617),(887,107598678072269438676803657),(889,124258908332187),(891,14020088513050473570349),(893,292183169190877664491053121558),(895,7707625169460289840142740357816393),(896,118779396986059571631013892),(899,15100182580),(900,3791296842547965798876687812898302277837701124),(901,1135026966690889852),(906,3514721),(907,1144034165945630846),(909,4612068869479248314397),(910,465557787926267289346858297567741246504979),(911,287232617701125675311106826259),(912,1032473428561973810413603160100),(914,1026930671908069428),(915,3449189),(916,3481957),(919,277331515939669825596911108140),(921,140204712632482),(924,1008886589873487968),(929,3481969),(930,4169450589554852831249),(933,124826092412252981700476978),(935,132506520772806),(936,107598382910851808959569961),(937,981897982156275784),(938,126034796825896133218549796),(939,4612194980714644938793),(940,14020088513050473963580),(941,725132322403459095),(943,15385147558010427047996),(944,10330559516384881221654),(949,2150098843603716459575852614696964),(957,88521356574736),(958,88521222373392),(959,1148550408748392593),(968,4427119891651573693960647503465179189317148693),(973,14020088513049668231213),(979,8052963399303364416785811996065796),(986,119860593524760),(991,140204712763580),(992,15973761198),(996,125909249589380),(997,9371972920119111884869),(1007,1032478869355378396349382189109),(1011,125908242956420),(1021,12617964804669589348377),(1023,14020097521897922011165),(1025,15384967400829514850324),(1027,38386863152510234679238678),(1028,279807093712985176152765308945),(1029,12987070831176628936736),(1033,35062427820024499074736153),(1035,940942028867007175288410374204),(1037,114861087508177387602452557),(1039,15237433991081509568534),(1041,126034501659974902866935813),(1042,11437553313092724842521),(1044,1022576255735541137062188507191),(1046,7564052382712339865754),(1050,583944150102290214421471279212986682753044),(1051,240188780329932554224498057238),(1063,1032478869355418935893055651895),(1073,32038674285319895036256262),(1074,126035128867289459990429732),(1085,32039670540121858879045636),(1086,1351821),(1087,446504633733261877805967068294045044867113),(1088,84628017489329076144701465),(1089,99136086640987943144554504),(1090,2150175606465360032561456377667590),(1091,419248647587067170928275128061873673764880),(1092,2352969988615945049277544469266437),(1093,27808430103891370167156756),(1094,981901280825409620),(1095,27808430103891370167140360),(1097,3579051193653321211912),(1098,139104060407981),(1099,257520848017045989605989679112),(1105,26297272838392927807021076),(1113,1144046262788145329),(1120,981902380337037398),(1126,1008926177124515936),(1131,1026940575633997924),(1136,10330415389101976133654),(1138,8191210140077751648279),(1140,132505581248678),(1145,309514329740841444447195701270),(1146,14093884498194169839678),(1147,14093884498192558907423),(1148,12618104422856248696854),(1149,6383316631413488566420),(1151,140200551743650),(1152,1720444882952806462),(1153,3416421),(1154,3579060201952221798408),(1155,12618009843414641926169),(1157,11363577188362450542617),(1158,3383639),(1159,2109586025132282222282367259844616),(1160,1481735960290443286),(1161,3383607),(1162,2547993),(1163,292172589650934328110566522900),(1164,292179541232660548004851425302),(1165,11474446839726003904543),(1166,3416445),(1167,309520072655047512638869700640),(1168,309521886338974382107604516944),(1169,309521886338974382107604516896),(1170,37783433323428041827393568),(1171,131401304367238),(1172,129757741858957),(1173,292182262238226981049451331604),(1174,2393557092255444932944096265420817),(1175,13023973324872827199510),(1176,12655038443398636167190),(1177,11437512784544503603222),(1179,140204713017564),(1180,12544308438262644121620),(1181,3383679),(1182,2535603292889062664220725840937040),(1183,93091568025196665124397081),(1185,2878016373705731522564),(1186,628941247698974383220416831623),(1187,105014904504479),(1188,5637734452),(1189,13489569816),(1190,5637734424),(1191,6443040792),(1192,140204712886434),(1193,292188911588520833979833827348),(1194,2576168112700828905866535981408297),(1195,9335034403677772824780),(1196,13023973340269748535390),(1197,38387453493361538668937248),(1198,17114816750),(1199,111229919670204060412805168),(1200,3449141),(1201,2548021),(1202,139646433460311),(1203,3416405),(1204,287231409033736142291944996884),(1205,292183169190877664491052728342),(1206,3449173),(1207,981897982156251301),(1208,3416373),(1209,4612068857384486019092),(1210,140204713017532),(1211,262470492037476332793191841836),(1212,109960826789897),(1213,29319587400947447055491097),(1214,1139536614974398665),(1217,257522057164249056065618214932),(1218,287231408959917638049996210196),(1219,2353026940507877404979661744947236),(1220,3514709),(1221,25692699239112873404039188),(1222,131957302001805),(1223,14093884494344469831742),(1224,2695479),(1225,626470203840285489743847989396),(1226,703187724824897537175839735820),(1227,56497869158021764166160151371535556628),(1228,3121461),(1229,37783433305389451108917273),(1230,115154464449364470646194244),(1231,37783433305389451108974621),(1232,93091900318791571029205033),(1233,2531625),(1234,5152286701149998147341654684778638),(1236,277332120402534598015944507438),(1237,66497340275413366634348684),(1238,3449175),(1239,12101960436988187844616),(1240,3449161),(1241,257520848090887012944982867976),(1242,279805884528888644087987830792),(1243,257520848090832965900962103304),(1244,140204713033950),(1245,3137847),(1246,38387896201690914952200230),(1247,257522057164172478927826354196),(1248,84628017435285879810891796),(1249,140204712902846),(1250,9298240002969432588484),(1251,3023145),(1254,15237542059880044871702),(1255,1085498916467212414),(1256,10330424401798990340103),(1257,10330613552982870114321),(1258,12618144956902162448454),(1259,2793801),(1260,1139531116677685405),(1262,13489668148),(1263,11437512784544503603238),(1264,711638566623240216),(1265,5679282685921314877181950060199942),(1266,15975263202941212065817),(1267,38388006895682650443800607),(1268,12987016787981905764384),(1269,3514711),(1270,2810167),(1271,89464348029142593159110694),(1272,14315123807345938309124),(1273,1139534965237235890),(1274,12544222866021097578525),(1275,20771662175345689523835270316209414164),(1276,9298244511516996272300),(1277,99140329878570281415901209),(1278,1148555905367113890),(1279,287229897544375165541547163668),(1280,841892318282196381833751724052),(1281,105011816611870),(1282,37783433354950489835978772),(1283,104465417109565),(1284,104465416298529),(1285,9298244511516996534476),(1286,114852565098911131373248581),(1287,563017029335293981),(1290,62870636653085369849487502),(1291,102762421292392473237463060),(1292,11879637126),(1293,11678310534),(1294,14094172729670101811310),(1296,28412966863738020437475350),(1297,1622179),(1298,14294777910),(1299,1144031959606616104),(1301,10367633186456184127580),(1302,3514697),(1303,14020088513050473963612),(1304,2535603292888287675747861927198728),(1305,12987016787982039646225),(1306,5172564146903238229817440710402198),(1307,12544240884268099321929),(1308,85767611424789),(1310,567044848352607465658708041748),(1313,102266460979345),(1314,11363577184513824161817),(1315,99136086609449551411879961),(1316,227806659853984634505198206984),(1317,8191210140077953040526),(1318,14647012062339038109700),(1321,123314603042287727034376258),(1322,309519165702428384634584989728),(1323,1026930671908069381),(1324,14020592917858611003484),(1325,14647097636781151133702),(1326,132507124736176),(1329,15200680126069894455316),(1331,63145550647122476797166260155119796292),(1332,1080989268317118505),(1333,279807698175895011507852148768),(1334,279807093712985204193264795680),(1336,38386530966984125631946777),(1337,123159531086023),(1338,2531609),(1339,1391629878721413128),(1340,3481929),(1341,2695449),(1342,1139536614974136484),(1343,38386973823950984403214361),(1344,1085497267938148560),(1346,140204713033918),(1347,12544348967910376710169),(1348,11544076423),(1349,1139506924200648861),(1350,88514310144016),(1351,2576175540341064627155384631164976),(1352,15369552038),(1353,12987016787981436035104),(1354,15385147574503235821645),(1355,102762421292392473237463065),(1356,103915527094429),(1357,129757741858993),(1358,648580474184736820),(1359,12544240880419607224340),(1360,14020088513049064284205),(1362,140203706310846),(1363,37783433354946641343717405),(1364,103064911087296948547690516),(1365,15237582615368918556697),(1366,11437512784544503373843),(1367,7220825053633943386419414843031561),(1368,75564874335441879278280861),(1369,12617996332616364138518),(1370,1030001779834429645858621652999),(1372,10330568516987066195975),(1373,99136086640974748669059080),(1374,1148557008569884834),(1375,9372026932528314458153),(1376,62870636594538024132477063),(1378,1080943078694789144),(1379,1148550412103983266),(1380,8855391997672062066729),(1381,6494006103054195196039),(1382,841834288699143239014478413833),(1383,139100905914530),(1385,15973785798),(1386,15973531687),(1387,9408979025751919280290),(1388,1148548761762971814),(1389,9408839372378203242655),(1390,9298185943824139460677),(1391,12544308441011691626564),(1392,10330424396851120906248),(1393,8701468188776658409987367395074069),(1394,6936768499818081550495),(1395,2352987320682783589940046306942996),(1398,140204712845471),(1400,15100182552),(1403,1148521270884958367),(1404,53199119357155448965939336),(1406,93696104730988573316341785),(1407,12987070831176964505632),(1408,1032479775865302696979031826468),(1409,1711436585663029340),(1410,6896281739058667973788143892611076),(1411,1148521270884950173),(1412,76773726314028768258408464),(1414,33853833920188962826453008),(1415,881448370804924729784841445381),(1416,25390246441303524251942918),(1417,13134604256868827963428),(1418,8892344075503711551645),(1419,14093884491595489370191),(1420,140203907481776),(1421,126034501659974902867107860),(1424,140203907596478),(1425,99135754491495030974652441),(1427,107598235323386772274356229),(1428,99135754568059523376398344),(1432,140203907399846),(1434,97314295693328),(1436,115457101795695840645996606),(1438,93696104699460626340372505),(1439,72845418376549429549342860),(1440,2150175606465360032561454028734468),(1442,257515709381282286892631638024),(1443,1085471976418697361),(1444,3813588059840100953665745196412329075820142596),(1445,881448370657337264747552546852),(1446,2576128490155799620174094440783916),(1448,9335137989766797557922),(1449,15839568044),(1450,14294974518),(1452,140203907596385),(1453,122408425186410819356295234),(1454,18740379517029239962648584),(1455,119688342092277903713206338),(1456,8228216247351033626654),(1457,8228216240753963761694),(1459,12987070831177568526368),(1460,132503634845858),(1462,29319919473846178935898120),(1463,999917328065151126),(1469,66195625320336024197562508),(1470,15168225414),(1472,314473646569911886701293961248),(1473,14093884498194169970782),(1474,940872213290279997007087788065),(1477,7895918079571503816727),(1478,1144046262788169902),(1479,107599010100150317097787465),(1480,15089819494550180372486),(1481,12544240884268098854917),(1483,17114710242),(1485,1139548160853319900),(1486,140203907227810),(1487,940872213290279993158461399100),(1488,8265145769249180598430),(1489,15973761121),(1490,15167512673),(1491,139653077254216),(1492,15839568036),(1493,15839568068),(1494,15368822853),(1495,14093884498192559169598),(1497,15973785697),(1499,132502963200081),(1500,9335137994716143583432),(1502,115460864954007075964067902),(1504,38387564205347329960124424),(1505,1085497267669508272),(1506,12544240884268099248148),(1507,37783285731457754636484630),(1508,12544308439912179998740),(1509,14294892568),(1510,19948973304261589440970756),(1511,137454323122354),(1513,8855432568010047725680),(1515,38388006945224996063715360),(1517,9408839372927153725590),(1524,2924853),(1526,8117414155483744403489),(1528,140202632405182),(1529,103669890568996971143118898),(1530,314474553264276597673174933536),(1531,15975402814529660551188),(1532,9372026977614801977479),(1533,1067479019526856836),(1534,1076484570118422661),(1536,8892407134143825543328),(1537,76472675581357917373481117),(1538,2150145887743171664255145149112326),(1539,15369535652),(1540,5772050456),(1541,76473007717341131984928900),(1542,15237433991081979469849),(1544,107599010140684363212816420),(1545,139104060465309),(1546,1026938368556441637),(1547,1468218013576126470),(1548,76473007717341131984928903),(1549,881448370657337264749968695332),(1550,1139536614974521517),(1554,314473646569911867457222909990),(1555,8449626715836416032917),(1558,28412966877248818111520788),(1559,102763306875732796166021140),(1561,9408974517204422099116),(1562,1076484570118422662),(1565,262470492037476332790507159556),(1566,1139532215585316888),(1567,117661972979867),(1568,855787295105851537),(1569,11438129848614100836376),(1570,76473265962750964663812252),(1571,11363649242107862130708),(1573,20771398479259925572409333558976823340),(1574,7822122094977765023765),(1575,8744747577974843482260),(1576,2150173130585465956269840052797468),(1577,119687567288493311217205314),(1578,26297162171439285639913479),(1579,11437373172956055117849),(1580,8707894651364618895560),(1581,15973761063),(1582,89464348029142593159110664),(1583,15973761159),(1584,12987079838376689066064),(1585,32039854985043498058178566),(1586,38388006895679902000422967),(1587,11437260579115939127321),(1590,12617964804669790674951),(1591,309519165997544756919495245870),(1593,257522055762161382530610438152),(1594,15237433991081509568537),(1595,103367843486942513972305945),(1596,13489668150),(1597,129757741858988),(1598,1032478869355459468289835941907),(1601,11678310551),(1602,123708884181126),(1603,107598678058756990325727277),(1604,89464347903039054343864345),(1605,38085258972469627871150124),(1606,6936682918229545033761),(1608,948300457841229042642370093078),(1609,11363649245956354228265),(1611,11363757363134139375652),(1612,126034243319974085320417305),(1614,99135754491495030840434713),(1616,14020088509751603486811),(1617,8276094665860639745236720700375072),(1619,14020088509751603191861),(1621,119989097659022580941733892),(1622,35666890761360860283920409),(1623,32038674249289998237229062),(1628,10330568516986596392967),(1630,479174403733858875669633520887051598757894),(1631,555397317357814419137704059915254924689474),(1633,6937316980619277223369842771656711),(1634,15385039467770878173204),(1636,88517128732700),(1637,57430876234641815261855886),(1638,15237542093418975084594),(1640,123315119627687931564097602),(1641,9335137989765186732189),(1642,140203907653830),(1644,14610330271413866733609),(1645,119688268305299409180672066),(1649,93091567993669817861308421),(1650,103367511400510442147602451),(1651,99135754523020228232028167),(1652,17114636495),(1654,124809201172684),(1655,125351372595252),(1656,119860593524788),(1657,119860593524790),(1658,117111410917448),(1659,9408924975409564999842),(1660,119860593524776),(1662,5704695829),(1665,3911160158018880258092),(1667,1589788262325731348),(1668,10469679125),(1671,6443139112),(1673,139104060350621),(1674,1324092927747874822),(1675,279803768797938268057018507284),(1676,107603142224867673034735652),(1678,15089819494548301324294),(1681,3505205672211856277508),(1682,132506319184038),(1683,103367511445549188207009823),(1685,423330872915607263595841219272227271393300),(1687,11400596804790783901776),(1688,140204511576223),(1692,15100084276),(1693,623994323798635252136325742724),(1694,1148557008100360354),(1695,8781614062669124649094),(1697,8265145769249046364316),(1699,10330505457795518857223),(1704,15100182568),(1705,1391629878721429524),(1707,4259615216634865389204808041038199806283407404),(1708,38085074311364760010285086),(1709,111229624522298881059979333),(1714,37480611392548597034950684),(1717,15200626083974951534672),(1718,15368495141),(1719,3689794707390111727620),(1721,139104396026057),(1722,49183728018801822476074895379515113478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562888 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65615482ad0525 0x24f40e8852118f5 0x6c61d9857a833f 0x2a6414e856313f1) (w 0x170c64888f4836f 0x9362b18bb28477 0xa941678a99036e 0x1e0c3e282390476)) (q (w 0x18ec4e9815102be 0x212c06f8aab0ca6 0x105c42a87a10916 0x44443085e31002) (w 0x1f12149c831045e 0x5440af82cf1532 0x20042a9856317ea 0x212c2e287a1045e))) (q (q (w 0x26ca179c11110c2 0x163467787250742 0x113418e82f31766 0x18c117829310a6) (w 0x652179c8310f42 0xfbc41b81eb02be 0x11342dc85cb1242 0x1e0c11c82f28607)) (q (w 0x20c442d8303076a 0x1e84117829310a6 0xbce08888611096 0x5442f68239140d) (w 0x11fc5b3891d0f06 0xbcc47a892f0ede 0x214c22685b90b96 0x17143d0822f0526)))) (q (q (q (w 0xbce08888611096 0x11fc1418b470f05 0x1dd448e87150bda 0x44443085cb0ede) (w 0xa4c429844d0b72 0x2cc0ca4303845e 0xed45eb8b6d03d6 0xa0c5a3878302c6)) (q (w 0x18c149885310b6 0x1f8c181860d1062 0x172c3d082f301ae 0x2184117884b0b8a) (w 0xed412440b38222 0x154c05983ef0742 0x35c3f183031706 0x214c11785cb05e6))) (q (q (w 0x212c2e287a10526 0x2932059c11110c2 0x13045af863b0c9e 0x4340a541958756) (w 0x2d1c54c82b900fa 0x1f6400823902de 0x1f1403e81630f05 0xc3c19641eb82be)) (q (w 0x34c68e862b0d92 0x26c431d80fb13a2 0x132c38c87110cba 0x28c2124c063076a) (w 0x2d1c03e82831472 0x1f8c0f582490f06 0x12042498485091e 0x172c42d884d0166))))) (q (q (q (q (w 0x212c632844d0b72 0xa4c429811110c2 0x20c43d08063045e 0x182c290859480fb) (w 0x194c48e893b0bd2 0x33c2059c5cb0caa 0xd4459f8129021a 0x28c6848b5f00e2)) (q (w 0x18ec07d864f149a 0x1e84031885b109a 0x33c20f5c4930fc6 0x50c0868231078a) (w 0x20044a38071167e 0x2dba0a1c2c7058a 0x1ec5248a1b060e 0x34c06d81470c56))) (q (q (w 0x4a405180f701a2 0x57c3e280710286 0xc7425e842303d6 0x120416382c300c6) (w 0x251c15b848f090a 0x65440084930fc6 0x1f415282c50166 0x8bc2dc844d0b8a)) (q (w 0xa4c429884b0f42 0x216c08888611062 0x58c12440b3909a 0x121424780b30f06) (w 0x1134418885b109a 0x21844258c650f42 0x8bc14988530222 0x17a45db84c28167)))) (q (q (q (w 0x1dbc3ba891d0e2a 0xa9416280b311ea 0x172c42585c500fa 0x11342dc811110c2) (w 0x1f6117829310a6 0x1e0c2f68283168d 0x2b8c15281630ece 0x37c4a9880712d6)) (q (w 0xf4c65687e31096 0x1e8442a848b0b86 0x252420d85b9089a 0x172c42d807d10a2) (w 0x1f6117811110c2 0x2b8c3b3872b0305 0x122c06f895311f2 0x106c2dc844d10aa))) (q (q (w 0x8bc42d88511292 0x172c5de40b38b8a 0x6243154143845e 0x26c45568c9d05d2) (w 0x1ddc3b886b10d16 0x2d7c5a686790286 0x17a442c85290a56 0x172c42d884d145e)) (q (w 0x18c28783b30b8a 0x1214117844d0b72 0x24f20c1c273091e 0xaa4156860718de) (w 0x24ec4d889fb0286 0x123c0c1875d0ec6 0x16e42268273090a 0x8bc2e5884d07c6)))))) (q (q (q (q (q (w 0x143c1d9831d0b8a 0x8942c141439062 0x2d3439e8c6f0307 0x8ec55582a9055a) (w 0x37c5e084510886 0x105c42a848b0536 0x143c031814310a6 0x20c43d080b30766)) (q (w 0x218442d884d1096 0x1f442e822f0222 0x2ce287818280fb 0x8ea0a1c30918ed) (w 0x26720c1c48b01be 0x1f44ee41898b4a 0x2144060884a832b 0x444430822f032a))) (q (q (w 0x1d640db885c8183 0x172c2f1880109c2 0xa0c0888861045e 0x6545a98858832b) (w 0xb2414e85eb0a42 0x218411785cb0506 0x13400741958222 0x108426f8ad30a02)) (q (w 0x14040268a18801f 0x2a7442e404d89fe 0x2da4521885113f6 0x16b42d98ab113ba) (w 0x5d416787a11002 0x3c026807d10ae 0x2e0c2a98195059e 0xa9448e8a790eea)))) (q (q (q (w 0x1f8c37a86f913d6 0x37c07188f9100e 0x115c3e281751096 0xf8c2dc80c1087e) (w 0x1f442b87a1045e 0x44443085c307f2 0x30603e88570e0e 0x97c12d81df0485)) (q (w 0x33c2071c2a5128e 0x1f419141958ac2 0x2dc655890e83d7 0xb7c1738cdb0152) (w 0xf4c031852305f2 0x90e61f817e8463 0x69c040827d0f81 0x51a124c1490296))) (q (q (w 0x15cc13e839d034e 0x51e12482b70f82 0x1bcc2da843b0a3d 0x137c0a38c3f013e) (w 0x21341f1823110b2 0x1e842e585e310b6 0x1f8c0b884990902 0x7ac42a80c10936)) (q (w 0x20c416b884b045e 0x218403e885710ba 0x215c383831d0222 0x1f442b8d3900fa) (w 0x117c0ca8a0a828f 0xffc07b8d09162a 0x136432e8a79065e 0x28dc1d086f10dda))))) (q (q (q (q (w 0x14341e9848104ae 0x6563d0806310b2 0xb7c487830b1a39 0x65422a83471096) (w 0x216c426850d00c6 0x12543d0822f0bc6 0x21641e988510932 0x1f8c0b884210e4a)) (q (w 0x7ac42a80c10936 0x21840a3841d10a6 0x20c403e88570222 0x2a1c2fb89c0832b) (w 0x24e2118c7c51472 0x69a124c9c10bee 0x38c3fd8149060e 0x1bc437386b1121a))) (q (q (w 0x3a4251425781be 0x23ec0038b7d128e 0x18ac60387c9006a 0x2dc12b83e705c2) (w 0xf4c12480a30152 0x2a60b88b1509be 0x161454c8929025d 0x10fc00784d90ac6)) (q (w 0x20c411882430152 0x16e40ca84df1096 0x108420e885110a6 0x12643f18171028e) (w 0x304240849b092a 0x1e840f588550b86 0x444430807d10ae 0x216c426822f0bc6)))) (q (q (q (w 0x14e45d5407d9002 0x3060ec82468153 0x18a2043c39d010d 0xc6a088c05900a6) (w 0x9820a3ccd50c0a 0x6562d483d70ed6 0x31020f5c1631465 0x156c30642318472)) (q (w 0x123c1d184c284af 0x9ce52686da84b7 0xa4e481891d102d 0xbfa14dc2190ae5) (w 0x1c02016c02d06de 0xacc665429d816a 0x1f4215cc1691486 0xb5e42a87ad0162))) (q (q (w 0xbc216fc5b70c8d 0xd6416842f3803a 0x26fa168c3ed07d6 0xfb42d482f98b4a) (w 0x2600488268607 0x42191c3df13e5 0x1eb2196c56b0726 0x20f21bac7ab0046)) (q (w 0x25ca1c4c83b0046 0x13ca05ec6d3017a 0x1b4c3e143938546 0x301a1d3c83b108e) (w 0x137c151839317f6 0xdcc1b78baa8773 0x576058815c86df 0x9821dec5471129))))))) (q (q (q (q (q (q (w 0x2e0a1e2c25f1a2a 0x52a1e4cbaf0416 0xeb400443e58216 0x1b60f6806c875b) (w 0x1bba07fc5c701fd 0x16ec65341ed8b7a 0xffe2e285d287df 0x2aa204c4771805)) (q (w 0x170c32540ab8b8e 0x124e2de8c1a88b7 0x2f224fc5bb1341 0x144c05d40bd851e) (w 0x16e286805a8177 0x68a251c5c70a7d 0xb9c39041a38612 0x12a616987a6894f))) (q (q (w 0x222225dca2316a1 0x16f437f44c1817e 0xe2e1fe838a89b3 0x1742131c5b904c5) (w 0x143c06142d385a6 0x65616a81948187 0x145c28a884f10e1 0x1ee405c885e85ab)) (q (w 0x13962d1871a87fb 0x141e3dd85650f69 0x95a28dcb9d1631 0x334439d8347092a) (w 0x173421285ec84af 0x160c0f084e8884b 0x1d943a187630e4e 0x9420f0c5a50b26)))) (q (q (q (w 0x28ba24ac23d0b76 0x80c0e2451d8b96 0x16ec147893e8407 0x99c132825e8a57) (w 0x4418b874e84cf 0x12720fac4df03ea 0x984202837f040e 0x244c48687fb18ae)) (q (w 0xc5e06f85c7047a 0x101422a84470871 0x24341f580ab0ff6 0x195432989671226) (w 0x16e406f85c707a6 0x2c1224ec0b9047a 0x1b1c44f898919b6 0x15741868a910d46))) (q (q (w 0x6a40dc830706fe 0x243413087fb080a 0x171c1e988791226 0x3dc02b8cb9047a) (w 0x228401188a7093a 0x1a3a29fc0b901be 0x311c16881b91a56 0x14fc34d86e70aba)) (q (w 0x127465c80f700ae 0x21e4450823d0172 0x16e406f85c707a6 0x1012168c023114e) (w 0x37c2e387fb0872 0x15c05b80f68873 0x14fe1688850816f 0x16b40c345479072))))) (q (q (q (q (w 0x20e429f88668a93 0x3d4504890a8a7f 0x152e05c86530d36 0xcc619886e9065d) (w 0x3da079c0f30d45 0xe2c3fd455b94f6 0x31722b2c90d06ba 0x137c2b245678a1a)) (q (w 0x75c46d8d2b0ca6 0x8f411180b90b82 0x37c2e3889111c6 0x22dc117822387a6) (w 0x229c20c841d118a 0x21d43dc88470842 0x1bc42d389e48acb 0x2e40c98a970d32))) (q (q (w 0x262c2d389828ad3 0x15f60ac87f68ae3 0x2eaa11bc071046d 0x176c385854505ee) (w 0x1606674882b13fa 0x217c1ae869b0ab9 0x1ee4603818b10ea 0x1204257870b05ee)) (q (w 0x160426f8ce91a62 0x23445d9856d114e 0x30b443a45818aca 0x1ee40ac87b907fa) (w 0x1fdc2b288d1091a 0x157c475850f0b02 0x211c2b288d11766 0x1ac462b822e8b0b)))) (q (q (q (w 0x171c06f88f90dfa 0xd843dc82a510ea 0x23ac5ac855f0902 0x23442c288db0a16) (w 0x311a117c8470aca 0x37c11e88f90d3a 0x170c3dc885f07fa 0x234411788ef0916)) (q (w 0x161642388750aca 0x14ec2c389470a95 0x1ee411a80df06ba 0x20ac5d984df0846) (w 0x236c24583e307f2 0x23bc19b87f70b0a 0x217c2b288d1045e 0x3da11ac8eb10ea))) (q (q (w 0xd745108653037e 0xf4c3dc83fd01be 0x236c26f885f047a 0x122c43a82350a16) (w 0x1594468822f11de 0x12c4d2422f908e 0xe5404082190636 0x1469d421984fa)) (q (w 0x137c0ce8b7d0692 0x243425188f8846b 0x311c4c5869b05de 0xf4c19585c71722) (w 0x1572251c193047a 0x197431e80f70372 0x152e47c8a210dfa 0x122c3dc83fd01be)))))) (q (q (q (q (q (w 0x211c2b288d107a6 0xff642f823d0b8e 0xf4c06f80b90a95 0x1ee42a5c23d0b8e) (w 0xc6c5be4585908e 0x160411187b88b13 0x234424687f7108e 0x15743dc42238aca)) (q (w 0x161411188db0326 0x285a2c0c84711de 0x33922c9ca37110a 0xbbc176863118c6) (w 0x171c1e98b911316 0x2ad42c98cbf047a 0x1a8c4b8890d1312 0x236c0c985810d36))) (q (q (w 0x161424484830446 0x224447183fd11de 0x211c2b288d107a6 0x217c2e085c7045e) (w 0x71411380648447 0x63c5a54065838e 0x8be2e089fe838b 0xd82111c22310e9)) (q (w 0x12bc30e43fd8abe 0xe2c61644af8bb6 0x2fe22c0cd2b1146 0x91c20a85b50c2a) (w 0x23422c2c00d0092 0xf5c31545658aca 0x164e1c383eb07aa 0x16945c78b2710f5)))) (q (q (q (w 0x15a442a45958a1a 0x17462d28a368b47 0x14f607a853d01f5 0x120c1a38a531015) (w 0x14622e9cca30912 0xbca0fdc1fb06e6 0x2c444f1853d0d86 0x206c16c43739572)) (q (w 0xd0631882570682 0x97a28cc3091651 0x171c489890d0c72 0x2a444d78c068a7b) (w 0x72464481a90316 0x17de03189b10d0a 0x16d20a3cce9028d 0x1d022ffcc3f013e))) (q (q (w 0xc244db45f78bee 0x15141c946058746 0x130c1ab85e88727 0xf2c033460788a2) (w 0x110c4d440678472 0x172c4cf460d8c0e 0x1ac434582028c2b 0x2bf43f642038356)) (q (w 0x146a30bc2a50576 0x11ac46043c7878e 0xd64506451b88ba 0x128425288c08c67) (w 0x12962d188aa8943 0x18ea2d1c5db0c39 0x123441b4639949a 0x2434169464782b2))))) (q (q (q (q (w 0x12b446b464b9206 0x118c31a44ad8966 0x315c06f8d2a8c6b 0x18cc4bb464f8b82) (w 0x182c59c83870412 0x18f449d89890ed2 0x8262e5869b0d46 0x18ce4808b171699)) (q (w 0x290c119894707c9 0xecc291857e87cb 0x19e64228841108e 0x1a164628223116d) (w 0x982347c4211149 0x242c24f829f09e2 0x171c06f854b18ae 0x18f44228873047a))) (q (q (w 0x11341f586f10d62 0x2e4011822307a6 0x107c46188b50b82 0x233c3db88df0836) (w 0x1a7622683ea89e3 0x1f4452868f09e1 0x60605c818089e3 0x101466681371ab1)) (q (w 0x315c146829f04c2 0x8f424a80df0b8e 0x197435883d3089a 0x1b9c48686f10c7a) (w 0x4de2e080b9185e 0x154c0678b1910ed 0x1e1459a83cb0b1a 0x24ec09b883309c6)))) (q (q (q (w 0x30bc37886e70cba 0x163a14fc0b90b82 0x8e41e582cf19ee 0x23fc600861a8d1f) (w 0x13e427b853b0b5a 0x58c02e888f05c2 0x20f440a868f0f16 0x172c26f8a3c89ef)) (q (w 0x62c60a84f7118e 0x2e424a855d0506 0x29642c744f7889a 0x1e2c2d082390796) (w 0x26243b484e307d6 0x13dc351863d0cb6 0x113414f883d10d6 0x25d214fc0b90b82))) (q (q (w 0x6ec0ed8a851802 0x76e40a88c70377 0x138c3f686930f15 0x1a8c489865b104a) (w 0x1a9c60a855d0d36 0x13de01188150172 0x1fb402781610f15 0x29c407d84e301a2)) (q (w 0x1a8c0af865b0ec2 0x2b3c15082510fa2 0x13dc14182c90586 0x8f440a81db0c06) (w 0x1a1420080230712 0x12f42e080b9053e 0x127c649872e82c3 0x1a6c38685eb0c0e)))))))) (q (q (q (q (q (q (q (w 0x8ec1548aab0eba 0x1a140ff85bb0b96 0x45c3e782a11532 0x8f440888b10506) (w 0x45e455848b01be 0x194c5a389d30f11 0x116c55582a50fd6 0x76e24580df0476)) (q (w 0x45c0ed80170d09 0x1c43c441179156 0x3f44e980a30252 0x19bc32d80f50f9e) (w 0x1abc0ac848d023e 0x23fc15d8c570fd6 0x20ec40883fd054a 0x3f62e380df047a))) (q (q (w 0x22e407e82c307f9 0x22ac41d8869022e 0x127c44340fd82c2 0x1a2c31e89d30396) (w 0x107c07e411f8cba 0x17a207ec07d09e2 0x12d469841618d4a 0x3f620d80fc8397)) (q (w 0xbb4550848f1699 0x172c3058b8307aa 0x154c34e83870b8a 0x24ec4c487691152) (w 0x1a8c31e81871746 0x228443c855d0d36 0x7fe0c9844d0172 0x37c40f86530455)))) (q (q (q (w 0x28ac271423b8916 0x105c44c80b9089a 0x2a6c290823b1136 0x2da43c3810b0502) (w 0x16ec40682cf168e 0x172c4cd87cd1072 0x219c31287e9047a 0x9441528c2484a3)) (q (w 0x2ecc2a985631532 0x266c3e685c5101a 0x946433823d0b96 0x157414fc4171131) (w 0x1aa424589711136 0x171411e89df137a 0x226c0ff829e89f3 0x1e1c085823b0502))) (q (q (w 0x20341678b4716d2 0x8f44cd87cd0b76 0x13e415286250fd2 0x6da11dc5cb0326) (w 0x227c11d81b78592 0x20e42f1880d04a2 0x8f42e5899b0f9a 0x24ec4c7423b90ce)) (q (w 0xa34143869b0412 0x2e40c0844d0aba 0x226a104c5c50b76 0x82444c84170306) (w 0x226a104c8a110f2 0xa7e44c8251882e 0xa0432981ff1556 0x2da43c3810b13a6))))) (q (q (q (q (w 0x96416787e90472 0x6dc10482a5055e 0x178c40684e10326 0x172c4cd87cd0b76) (w 0x161c54d41ff847a 0x2ab41f786768503 0x2ea4358891d0a42 0x182c0c587770ede)) (q (w 0xa0416782a50412 0x137c2a985631532 0x6b40ff889f1766 0x172c4cd87cd0476) (w 0x228443c880d0b8a 0x1f42788867047a 0x6d20ffc0fd1072 0x29d40ae42098abe))) (q (q (w 0x82444f415d8a56 0x120409f423b9152 0x35c0448b5900f2 0x23fc3f4807102b2) (w 0x8e440682a50576 0x2262a4861a80f3 0x1e62af804f00f2 0xaec3f4815915c1)) (q (w 0x1e62af80790112 0x1fa444d8b630d6d 0x22a440686dd0456 0xa9463387e88113) (w 0x2d43b582cf0efe 0x127c64b8283014e 0x25c43558c93188e 0x8e403c866b0cda)))) (q (q (q (w 0x228443c80890f0e 0x64c45485bb047a 0xe345d08c4e80f3 0x2d642c5841715ee) (w 0x157c5ce8c331632 0x311c44c82830146 0x19544b8855d1926 0x8f440684bd00f2)) (q (w 0x64c27088a90bc6 0x226c5b18b5880f3 0x1f341a780df01ae 0x7fc454823b00f2) (w 0x13c4433823d1072 0x26203cc07d01fa 0x242c3e686a302be 0x5ec21f82830542))) (q (q (w 0x170441c84e10ca2 0xec44d84171132 0x97c5268b5e8113 0xa9417685a10c26) (w 0xb3c5c9838707d6 0x158c2228acf087e 0x131204cc5c50aa6 0x57c2278997091e)) (q (w 0x16344ec83a10f9a 0xeec04c839f0ea6 0x209427187e90f0e 0x24ec32d89890e2a) (w 0x311c34d86a31226 0x170405c8089113e 0x228443c84171132 0x20340dd88a9047a)))))) (q (q (q (q (q (w 0x229c01d889b1072 0x1f4278886700f2 0x474351409981fa 0x8e405c8c470f0e) (w 0x22404c8899113e 0x20e401d889b082e 0x219c11e8079114e 0x1e6278807d01fa)) (q (w 0x26641d84171079 0x3f624f89991541 0x1bc4070863d19c5 0x170452d8c2f12a6) (w 0xf4c195844d0b8e 0xd5c29940e1847a 0x4762268969140a 0x14cc54a83570d69))) (q (q (w 0x25b4384413f889a 0x5943b183a90762 0x4fc5eb85e91242 0x1cc408e80ad017e) (w 0x3f419580e10cea 0x1e942e5848b066e 0x8f41e9871b0b82 0x8243dd40e1889a)) (q (w 0x1eb41ba868501c2 0x1e7c3d983e30836 0x1ea403e87b10f46 0x1e44a684f100f2) (w 0x10dc0fd812e823b 0x6dc283858b0862 0x157c1a68b9d16b2 0x1e7411e871b0f2e)))) (q (q (q (w 0x1e8c3dd83d309c2 0xe044ac8c60827f 0x1b241be830d182e 0x1e9411e84a30656) (w 0x170c2e5844d07a6 0x4fc3d181658916 0x106c3d683750d0a 0x1e7c08e894d07c6)) (q (w 0x13c403e80790f52 0x13c11b878c80f3 0x220407b87ef02ae 0x12743e986b70c22) (w 0x152c468871b0902 0x6ec05c80df07a6 0x234c456883f1176 0x108420d88191196))) (q (q (w 0x14fc44d404f847a 0x13c44c889d0832 0x1e467a804f929e 0x13c20f807d09e2) (w 0x13e03e84f100f2 0x21dc4368805078d 0x1e4278804f10ce 0x47603c8c78809f)) (q (w 0x19cc39c80950c4d 0x8e41e5806700d2 0x3dc02e878d02ce 0x1f4c05b88811972) (w 0x1fbc468871b093a 0xcdc05c802307a6 0x107c45d88ad01be 0x1084465883f0836))))) (q (q (q (q (w 0x253c205811d047a 0x13c03e84f100f2 0x22642a3889a809f 0x22744a7841d0832) (w 0xd52033c079009e 0x219a034c8390326 0x2272027c04f00ce 0x19e1fe8b1909ae)) (q (w 0x1fa403cc91b1049 0x8f430a87cd02d6 0x1a44b18824812b 0x5d40b887cd0fd2) (w 0x19c4548095113a 0x19e41c889f0326 0x2c429580d701e5 0x5dc3e687e912f2))) (q (q (w 0x8f40a8817502e2 0x2c46a9852a80d3 0xa7a04ac0d7047a 0x22a2079c7610456) (w 0x194c48988250412 0x1f340b9878701e6 0x2560a880d7012a 0x1f343c3897902b9)) (q (w 0x2543f4816b02de 0x8f40338069113a 0x20e416682c710ce 0x45444f4067809e) (w 0x138c04480698caa 0x1f3444e87870162 0x20e40b5817102de 0x13c03388a7047a)))) (q (q (q (w 0x2e40348760812b 0x105c44e88990112 0x226c11e88390832 0x2543f480d70076) (w 0x19c453804f02a2 0x10fc2d4822e80cf 0x19544b88269188e 0x219a034c0b90ec2)) (q (w 0x13dc45d406780ce 0x42421082cb118e 0x8c2008389102a 0x22aa044c41b07c6) (w 0x106c044841f002e 0x20cc09b883a8113 0x1e1204ac83f107a 0x197415f84e302de))) (q (q (w 0x30bc1e986f1045e 0x54405c8137089a 0x82445c40f38b76 0xb2c079886903b6) (w 0x12744404115883e 0x45445688cb10da 0x456210841f02a2 0x1dac0b58b3d0fd9)) (q (w 0x6443e8859b07ae 0x14ac24f83eb050e 0x259c48984950aba 0x16ec32a865312e2) (w 0x47605c823d117e 0x35c3c5816f0fd9 0x113408e80f509c6 0x21ac45588bb0172))))))) (q (q (q (q (q (q (w 0x106c3428095022a 0x102c0a8841f0842 0x47629085f0822b 0x332424e849b10ed) (w 0x8bc32a845705aa 0x2e41e9892b01ea 0x11ba09fc75b02a2 0x1fac058828f055e)) (q (w 0x22e40ba81710f9e 0x16ec09f88ad10d2 0x21a408b88b8827f 0x45e027813f01e6) (w 0x13c03380890229 0x1f443ff88ba822b 0x20943f6816b02e2 0x157c1638aa4827f))) (q (q (w 0x1da409f88c7030e 0x291434d863d1226 0x21ac60a88ab047a 0x2204666849c827f) (w 0x171c11e85bb07a6 0xf1c1fe88ac82af 0x194a0bbc8111172 0x1e220abc88102ae)) (q (w 0x5d40b988ad0456 0x194c34d852b0f9e 0x180c08b417b847a 0x244c62b82a502ee) (w 0x5442e3815702f6 0x19c0448685027e 0x1f1a08bc04f022a 0x21b4117817508ae)))) (q (q (q (w 0x2e41e980f30eb6 0x1a1409f811710d2 0x13c033808902a2 0x456033841b022a) (w 0x25438d81750f85 0x8f441d883d07a6 0x454423841b1066 0x22602780670112)) (q (w 0xcfc32a85a90859 0x22208ac0b90ec2 0x1fb2033c067083e 0x22ac3e88a7102d6) (w 0x1eba044c15110d6 0x1c6c3cb817507fa 0x107c3d583d3047a 0x106c3d683750446))) (q (q (w 0x45e3dd841f0f56 0x3863d980e10f5d 0x5d45e1811d0f2d 0x1ebc0b280e0823b) (w 0x172c11e879f023a 0xb3416387a3022e 0x252c02780670f52 0x1ee2027c0670f52)) (q (w 0x13e033804f0076 0x13c070c41b0f59 0x13e03e80670f52 0x13c2033c41b1185) (w 0x26ec47b4117809e 0x81c6b2411d904a 0x4fe130825f04ce 0x5120abc37b132d))))) (q (q (q (q (w 0x31f20b2c1490736 0x28e462641778482 0xfbc4bb417b80fa 0xfdc18084968377) (w 0x4c42d7843b04fe 0x7fe2dc8c2e83b7 0x68211bc00d1909 0x2eac60381f7005e)) (q (w 0xcd418d423b87ea 0x1f042798b7d072a 0x3340e881f7001a 0x90626f802f0342) (w 0xc419a86e30199 0x137c1208c07184e 0x20b2018c3f90476 0xb8417f888f02a2))) (q (q (w 0x66c03181f709e6 0x33404e88330342 0x21b4017844d0196 0x106c20c8867184e) (w 0x8ec434803110d6 0xc626f80a30f46 0x301c27a82fb0a9d 0x285204ec1a109be)) (q (w 0x7445c68573073a 0x8ee1c98cf28197 0x99e20b803b10d5 0x764134c2470645) (w 0x2df4539827d19e6 0x137c6058007000a 0x74463d427f8802 0x9fc1a485410ae6)))) (q (q (q (w 0x11946a1427f89be 0x1ccc4e187bf19e6 0x20146748abd12a2 0xafe5dc8650853f) (w 0x2e8c25e829f04fe 0x100213fc26709be 0x100214fc41f0836 0x9fc436841d0832)) (q (w 0x1342c6427f853e 0x33cc22f87c6853f 0x14841b88561154e 0x137c2698a81053e) (w 0x43c0ba812c8593 0x77467987c7052e 0x148429d8539154e 0xcc1e0410f900a))) (q (q (w 0x43c27984f50b1e 0x10842b085630502 0x172c42582c90062 0xf4c26f818710ee) (w 0x1074434841910d6 0xa7a087c27f10ea 0xb24087800f09ae 0x61c43b85cb1096)) (q (w 0xf4c13f887509be 0x1074434841910d6 0x153c63d410f90da 0x6cc18d83490593) (w 0x1f0428084ff03a2 0x2ad411f42cb89be 0x262c37889670b3a 0x13d4170818b07da)))))) (q (q (q (q (q (w 0x147a11fc3d309e6 0x2a6414b843b0ada 0x5d409581330bfe 0x148435e84e50f8e) (w 0x137c03e8cfd047e 0xf4c2dc8871100a 0x1e8c031886910d6 0x87c41988730a1e)) (q (w 0x108420c810f0596 0x21d4018886d083a 0x24c3c2429784fe 0xb840f880291576) (w 0x27142a782ff14f2 0x24e435e83710dda 0x21c403e8cfd047e 0x18c43a88690b72))) (q (q (w 0x10fc439850f0f46 0x137c14b84d509a6 0x43c10f883310d6 0x21b420e84210832) (w 0x176c11d402984fe 0xc82049c80513fa 0x2740ea823b048e 0x24c2c4800d000a)) (q (w 0x180c104827f083e 0xa45d1856d19d2 0xdc4095409389be 0x2a6c679810b0d7a) (w 0x280c16784af1486 0x138c37587850fca 0x1bc44b3865d0e1e 0x60461787c70506)))) (q (q (q (w 0x113467e80f3017a 0x21ac3d1809310d2 0x16ec419880509be 0x180c1048ce900fa) (w 0x9fc43a80310052 0x103437981308127 0x177463d861d06e2 0x2612079c1d5056a)) (q (w 0x13cc170836b17da 0xdbc07981dd0a8a 0x43e26f8ba30ada 0xb8406a89d7070d) (w 0x1f1c141810f138a 0x113467e80bd0302 0x1e8c43388690766 0xc4049841b082e))) (q (q (w 0x16ec419880509be 0x180c104887300fa 0x24e13f88750052 0x1e8c433847f1519) (w 0x107c1fa81f30266 0x13cc27a8c7b1252 0x10fc226852110d2 0x1f42dd85ed0bd6)) (q (w 0x143c0d8410f8f8e 0x179c434841f10ce 0x2a0406541b1889a 0x14843c28a9b18f6) (w 0x17a41d0815102c6 0x172c2dd8c611702 0x1dd438a848b0b86 0x1dbc48e87ff0f8e))))) (q (q (q (q (w 0x21dc03e8553019e 0x1c413d81dc8477 0x2a341188133025a 0x45c2b1847f0f0a) (w 0x8ec21f81b110e6 0x201408787a30506 0x1d0c24585cb1066 0x1f1c3ba87150ee6)) (q (w 0x33c3b7891d0ffe 0x1f426f8ba30aa6 0xc4014809310ee 0x15ca018c27f10ea) (w 0xbfc1a483650b1e 0x2a6c63d803303a2 0x14844fb403389e6 0x33f451e818b0066))) (q (q (w 0x105c3d18869089a 0x172c018886b0836 0x1f42dd809310ee 0xa45d1827f10ea) (w 0x356c441402989be 0x2e8c2a983b30a1e 0xe3c1e6403189be 0x18f44b38a008127)) (q (w 0x43e2e087490e7e 0x6c62dd80b9185d 0x26c411dc7430061 0x8ea11fc7710ee6) (w 0x2c69d423b94f2 0x9fe28489b484f7 0xa5e29185090785 0x2d441186cd1105)))) (q (q (q (w 0xad6284805905d6 0x35d401f8a4716a9 0x18f451686d1192e 0x13a4396872b0d16) (w 0x142c438807d0326 0x20cc03185b70a46 0xfc52342cd90de 0x1a0c36686d11aea)) (q (w 0xb560c980630a16 0x2f04245895512ed 0xbac196887685d7 0x27c050807305ba) (w 0x4cc5d1886b07ee 0x105c17080c9025a 0xb7c21f84510146 0x24744328b1b0ea2))) (q (q (w 0xa1c14682d51206 0x1f1c3c28a8d0506 0x21b44cd88090eae 0x136c03e8193083a) (w 0xb342d385990b3e 0x21c4205800900c6 0x21cc29188330a16 0x1ce512802910de)) (q (w 0x1e8c039826710e9 0x219c2b4884a80e7 0x21a4014886f1066 0x21ac20d87a300e6) (w 0x33f455481b0813f 0x1e8c01182231096 0x173424189228143 0x148c28580a08193))))))))) (q (q (q (q (q (q (q (q (w 0x87a050c0230446 0x212c41987a30ad2 0x1cc434809f0142 0x20cc439802910de) (w 0x27e226829680e7 0xa44144822112ed 0x32453682e50612 0x57c44b89b5123e)) (q (w 0x18c1d9850b08a6 0x33a050c5b70a46 0x1d143bc40c984aa 0x87e20c83748363) (w 0x8863e780230fa1 0xdd445585691135 0x17b212ac389117a 0x33c1e485190c1a))) (q (q (w 0x24ec53c87150ed2 0x1a6c35086a30c7a 0x99e2e585c3049e 0x1ca422685d10925) (w 0xa2635189890d42 0x1b6a148c51905b1 0x29c07681110346 0x1f342b487d4859b)) (q (w 0x5842d0826285ab 0xb7653b8c4682c3 0x18ea175c56900f9 0xc0645387f702b2) (w 0x15a403481590fd1 0xc3606c864680d3 0x344c4c9898d03b5 0xb5c150847506c6)))) (q (q (q (w 0x76e05188ab118a 0xc6e34c85a50ae1 0x1e5a190c5270165 0x1234229879902d6) (w 0xcfe0a884c90996 0xd3606881510ec1 0x22721aac5b90aed 0xb543cb43578836)) (q (w 0x15a43d64365941e 0x13a1bac8bd1136 0x1f42ba87a30ad2 0x22a42b487ba86f7) (w 0x2a921bec84911ba 0x20ca1c4c1870abe 0xa4437837b86f6 0x21b4039841d10d2))) (q (q (w 0x1f842b487e8871f 0x1e8a1cdc7f10727 0x21a4014886f05d6 0xccc02a859485d7) (w 0xb9c2868a790e52 0xc1c56a81ee8753 0x280c0ac890501b2 0x157c1fe87a300c6)) (q (w 0xa4437807310ee 0x10bc1a040d9871e 0x24740bb893b145a 0x1a0c34086891206) (w 0xc2c28281a90da2 0x14342db83070612 0x5de03185c30b96 0x325c23f81c51619))))) (q (q (q (q (w 0x240c38682011912 0x1bd4486868b0c7a 0x136c0bb89d50dfa 0x102c03985751746) (w 0x64c28685b710e2 0x364245802910de 0x1e6c4314177871e 0x32243688c971986)) (q (w 0x18f448e89ad0402 0x1ddc3b787710d16 0x18c0c9850d0b6e 0x33c2a98176838b) (w 0xa44378871038a 0x3642e185cb071e 0x105c43541778f46 0x1f41758177038b))) (q (q (w 0x181405a8c3a82ef 0x143416e892501ba 0x2c3464440dd80c6 0x2ebc3bb868b0402) (w 0x1e143f28b47054a 0xa1c06e816302b2 0x122c1338283051a 0x15d406c83db07b2)) (q (w 0x21c4205838f00e6 0x16842d4850d0b6e 0xa4437819302ee 0xbac0e2807d00c6) (w 0x15d408b88330f46 0xec43a40d980e6 0xdec43440d981b2 0x21bc06c886b082e)))) (q (q (q (w 0xc6a014c0730052 0x1ce173850d0326 0x36623284771119 0x376453803b1135) (w 0x84199821d176d 0x143400d801f161e 0x8c09b82228037 0x9144a1401f8f76)) (q (w 0x2dc3fd837f0716 0x1974486835d1972 0x34ac1f686f10dce 0x16e41e985c70816) (w 0x8606f80230446 0x1f2c05489cf0369 0x111c18b40a985c2 0x924329818d08aa))) (q (q (w 0xf4c20581d70972 0x37c01182230b72 0x234c5d380b78172 0x231c47387bb003e) (w 0x7e014884900fa 0x8e01181ff0445 0x140bbc2ff0f91 0x7fe1b78128838b)) (q (w 0x80c414849f0d29 0x124c39687230c7a 0x64c286823d0b72 0x916270837c8447) (w 0x259c07d8c8d070d 0xcbc36a86cd0cba 0x5dc0028b7d060e 0x309c170802d06da)))))) (q (q (q (q (q (w 0x62c3ee8c0709ea 0x242c2ae852b0506 0x22a41f180b900c6 0x237426f8029047a) (w 0x5440944249848a 0x77422686f3111e 0x273c29d88d307be 0xb41b684190ac6)) (q (w 0x13d461388ed05c2 0x62c3ee850f180e 0x157429582490506 0x1eec05c80631216) (w 0x22a400f83e3105e 0x6d426f8029047a 0x1eea124c24511ba 0x301c17083870172))) (q (q (w 0x2a64017812884cf 0x1fe43ee87c9021a 0x5440af82e10152 0x75c07d838701ae) (w 0x21f43dd80b900c6 0x158c469844d04ce 0x22a400f882f0832 0x23740da84df0052)) (q (w 0x1a8c4c4865b048a 0xedc2bf402f8492 0x9c0468abf0f2a 0xdb41b48c070342) (w 0xb2463d836f0a42 0x143c0e8820f0436 0xbc476823504fa 0x154c12486a10e86)))) (q (q (q (w 0x91446e84df036a 0x9e45483e30bc6 0x1c5c017c00704d1 0x15bc63d85411816) (w 0x2a626f81d103b2 0x15cc5be83491831 0xafc086c4df04fa 0x7c1f181b50152)) (q (w 0x212401388ef06fa 0x7e00f841b00fa 0x9e00f841f1171 0x22e2052c4830149) (w 0x39a054c01f083a 0x2372073c3e90e76 0x173c3ab80131752 0x16ec0d5876b0562))) (q (q (w 0x2d44778261093e 0xec11e8c57014e 0x24743ee89c100fa 0x57c358865d0c7a) (w 0x1b54366815102b2 0x18c06f80d5168a 0x234c1d983f50f76 0x239c205850f0152)) (q (w 0x22a400f88b90056 0xa42e382e1004e 0x27e2009c84911da 0x2a60e885631766) (w 0x16ec11e8203023d 0x4f41d580ae823f 0x1bf43968ce70666 0x29c05a811f0daa))))) (q (q (q (q (w 0x14340c9834f0972 0x18c11e85c70816 0x18ea107c5bb01be 0xb3c1ae81510ca6) (w 0x10f413c82750902 0x7742ef86f30b6a 0xa0401480df0152 0x13d417d853b139e)) (q (w 0x83c46e84df036a 0x234c1fa83f11092 0xec20e87bb11de 0xa4009857500fa) (w 0x22e401588e7105e 0xb8401388a9003e 0x311c5f48c108027 0x105c46342458326))) (q (q (w 0x4e00f88b90026 0x16dc481891d14cd 0xfcc00942498a46 0x39a009c01f1172) (w 0xa1c341873f0402 0x64c3ab8865051a 0x143447387bb00fa 0x1c5c1d983770a46)) (q (w 0x118c23988d311de 0x22e4424846908ea 0x301c46e80271152 0x10fc00f802b0026) (w 0x231c050896481cf 0x107420b88d30f76 0x212446e88a911ce 0x102c07387dd0143)))) (q (q (q (w 0x4c60380271172 0x2c22073c01f0056 0x4b4038810b1486 0xa0c05187950266) (w 0x64c3ab84b91012 0x148c2db850d105e 0xecc18687f902d6 0x234c3dd87dd00fa)) (q (w 0xec477841d0142 0x102c0738417118e 0x237401388a90052 0x21240158013180e) (w 0x2ba050c01f1172 0x83c09e82e518aa 0x28c11e834f0816 0x16fc25c80b5014e))) (q (q (w 0x143408f872d0dfa 0x37c2e380630326 0xf640b1892c815f 0xefc16c87950906) (w 0x1c5c4e78a0b0742 0x1464057846308e6 0x29c05a811f0daa 0xd3c25c88ef0fba)) (q (w 0x16fc0c985c70076 0x234c03180df047a 0x10743dd807d118e 0x143405088ed082e) (w 0x239c014840b1092 0x237401388a91172 0x7c0158013180e 0x29e438e82d88027))))))) (q (q (q (q (q (q (w 0x19641728913121a 0x2f1c07c8b450ca6 0x37c2e3840b0346 0x154c4ae8620803f) (w 0x130c2bd82a50902 0x1aa4387873f18ae 0x156c14840278052 0x199c08286450222)) (q (w 0x5642448c53068e 0xb942d086fb02be 0xb7c51785ef0496 0x2474432824907de) (w 0x148c28482b5004e 0x37c2e3840b0766 0x35aa013c029047a 0xa45d1835d0aa6))) (q (q (w 0x1cfc325873c8057 0x39e5598b488143 0x247429883ef0451 0x81407386f51206) (w 0xad405085830af6 0xf12082c5230a12 0xb3433f80f5122a 0x8f42e3840b0d66)) (q (w 0x42e02980df0346 0x1d409981410261 0x17fc0a7407588e6 0x4f637b81ba823f) (w 0x24ec3a581e10c65 0x2e8c26d813d0eba 0x3242a985570aaa 0x1424490844308a2)))) (q (q (q (w 0x16ec11e840b0766 0x122c2e580290b8e 0x11b413d41418a46 0x9e44e141a388be) (w 0x17ea0ddc4ab0646 0x17640ea809b052a 0x15452d8cd883c3 0x325c3b586d113de)) (q (w 0x1cb4345863d093e 0x91427780ad017e 0x8f42dc840b0a46 0x83e286819305ce) (w 0x3012114c4190f5d 0x80c055849f192e 0x91439686b10c7a 0x148c2dc840b0ea2))) (q (q (w 0x9162e38193047a 0x134c3da8561053d 0x90c096845f08da 0x4c19b8799036e) (w 0x5d411184db030e 0x28c0568d090c5e 0x8f403984c118aa 0xf8c2f1840b00fa)) (q (w 0x1e7c3d984e10b72 0xf4c01485c70f3a 0x83c03e42238f5a 0x88c3cf87b30f6e) (w 0x1ebc1148029129e 0x2a642b68242841f 0x68c095813304ee 0xd2c1b7879702ea))))) (q (q (q (q (w 0x33469d871b0692 0x1f40068005047a 0xf4c26f82cb186a 0xa421087ad0f62) (w 0x4ae00483e30bc6 0x1b645c88cdb0b25 0x102c4b387df0d76 0x15d409541a38b72)) (q (w 0x88e10787af0452 0x99e26f82810099 0x137c14f84d3001d 0x3340ff817684d3) (w 0x158c00680051532 0x1e641218269186a 0x1c6c3cb8175066e 0x137c1f185e307a6))) (q (q (w 0xc740a3801306be 0x1eb4014807d047a 0x88c08b87b10256 0x4ae11487af041e) (w 0x4ac0ffcaf10f5d 0x7fc1f1821e8257 0x4ae09585650f5e 0x24743af8bad0bdd)) (q (w 0x83e2b987c083ff 0x1343e081d113f1 0x302c017800a843f 0x2b43b580648447) (w 0xa1c3418ab505de 0x2c041228263051a 0x142c29181930eae 0xf4c22685c70816)))) (q (q (q (w 0x102c146839080cb 0x1d92122c24f0453 0x164426c83850752 0x148c1738671013e) (w 0x27e1d9850f089a 0x2b02131c5c71a4d 0xbec19f87990126 0x2b145d5871508b6)) (q (w 0x2a3c2908775043a 0x12f424580c9019e 0x30d402185530b8e 0xa418e83f91766) (w 0x143c1d9857509be 0xee2049c12b0f3e 0x91c064c32d0696 0x33a404e827783aa))) (q (q (w 0x342f180930026 0x4ac5d98c35000a 0x15d418e84df07f2 0x5fc54c869e8127) (w 0x1e6448e87ff0f2e 0xfc4067845b0ede 0x1f400983f307ea 0x1edc0a387c90ac6)) (q (w 0x1401d87b90126 0x137c5d98553186a 0xfe418e879d0052 0x6c04b40938256) (w 0x240c4d689b10426 0x1dbc3b8868b0c7a 0x16cc182401b8eee 0x154c152821f059e)))))) (q (q (q (q (q (w 0x171c067831f175e 0x4ac24587b90052 0x25e0b5879d036e 0x1ddc00d86b10155) (w 0x116c3cb8799012e 0x4ac2e3848b0c2a 0x8f401d87b90b6e 0x1ec403e81930052)) (q (w 0x6e3d5879f0126 0x136c29087550d51 0x61c2af858b1886 0x6c0098b9d07fa) (w 0x16dc286879d0256 0x1f40c9803b0f72 0x1e7c3d580930f62 0x15ec26d8ba48037))) (q (q (w 0x1ab4481874309d2 0x122407f40978d52 0x114458786290d66 0x2434348869505be) (w 0x240c48e88651636 0x1d2439f873d0406 0x310c1b085530af6 0xa1c14680970156)) (q (w 0x148c0a087570026 0x102c00d87b70766 0x143409585c70f66 0x8f401d87b90b6e) (w 0x1ec403e81930052 0x6e3cf87ab0126 0xfe400d83e30845 0x6e18e812b097a)))) (q (q (q (w 0x6c3d9809f1811 0x24e3cf87b70256 0x6c204fc01b1795 0x18044c9852102e6) (w 0x1cc0518d090542 0x1ee4270879f00fa 0x24c04f87ab05ce 0x197c43f41b18f6e)) (q (w 0x30f4441837700aa 0x1cc2538d090d9a 0x1e7c287840b0326 0x6c403e843f05ce) (w 0x24c3dc809f0f56 0x1563db801b0256 0x24e674856f0219 0x62c0e0895f09e9))) (q (q (w 0x29e43a182531106 0xe1c37886ed0c7a 0x27e2e0850f0766 0xc8c56b80c10dad) (w 0x2df423d8d4302aa 0x1c00285410bea 0x27c17083391756 0x8f40498c3d1a12)) (q (w 0xa420b8c0900fa 0xc743ce879f097a 0x137c3db801b0f5a 0x1543d88bb30aa6) (w 0x11f2060c43f0256 0x6c609584bd1796 0x1e6414d821b1495 0x29cc209841104fa))))) (q (q (q (q (w 0xa4009823513ce 0x1edc1d9831d097a 0x1ee421f812b1766 0x1543d880c10362) (w 0x70600d87ad082e 0x2b6c1678233124d 0x2a6415d816b029a 0x2a6c1b8860e8407)) (q (w 0x29aa109c2cf0c3a 0x1edc3bc8ac502b6 0xb1450a88fe82b7 0x21c0ad81730426) (w 0x104c18c82030f32 0x154c26f879f097a 0x1e742b68a99087e 0x34ec1b587e68427))) (q (q (w 0x2df40d38005082a 0x137c2b585f90426 0xdc463d4213897a 0x2df42c287b503aa) (w 0x104420684ab1522 0x105c0e0856b0426 0x6c3d6831d0362 0x1e7c3db850f0766)) (q (w 0x1543d88bb309be 0x9f2060c0c10256 0x8d42e5844d033e 0x1edc2a984df0f72) (w 0x67e03e87ab0b82 0x15042eb800b1815 0xa840f280930bfa 0x4ac5d984df033e)))) (q (q (q (w 0x5cc045400b8026 0x80c3cc808702b6 0x2df403584130822 0x15b42a9879d0f3e) (w 0x3cc24b813280d7 0xdbc035800d019a 0x15ac2fc8d3b0696 0x15b454c84bd09be)) (q (w 0x25443dc844d1766 0xecc3cf850f0016 0x2f2c3d5831d0f6e 0x1eb402a87b10182) (w 0x1ae095879d0036 0x1bc09980250115 0x1e64043815b02e6 0x2df420984110406))) (q (q (w 0x2a64226806b000a 0x15ac2b687b90bf2 0x2f2c3d5800b12a2 0x1eb418e879d097a) (w 0x1edc28783b30036 0x2ecc2a984df0f3e 0x30409580550f62 0x1ee43698c088017)) (q (w 0x1f411e879d12a2 0x76411140258052 0x79408680930a82 0xecc3d6831d033e) (w 0x2ecc26f879f0a1e 0x1e5c01280130256 0x1543d880c10016 0x6c5e5801b0f6e)))))))) (q (q (q (w 0x5ac4f08bf48017 0x5fc160402582a2 0x21f461340558de6 0x68a035c12d025e) (w 0x277c12d83d1007a 0x1ac438a805504be 0x1ddc3b7877500d6 0x9416782a50c16)) (q (w 0x171405e87971532 0x1ee400985cb089a 0x19440c385530ac6 0x138426f8bb30502) (w 0x1f411e879d0f66 0x2c20b87ab0052 0x4ac18e801b0f5a 0x112458689ee807b))) (q (q (w 0x1a0c36682290236 0x129c0728c970d52 0x172c226828901fa 0x64c28685c1047a) (w 0x1cc05f80ad05ce 0x55469240558b8a 0xa8425d8cd30136 0x23fc627858a80d7)) (q (w 0xe242af8b9d058e 0x1ac3dc80550026 0x1ec403980a31a12 0x1e743cf87b3007a) (w 0x1eac014807d0aea 0x6c3d6800b082e 0x3d8256 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805979735667294212),(4,1966243),(5,16106725400),(7,8781681627110238240928),(8,119860593524871),(9,2080894),(10,119860593524883),(11,139094059819033),(13,5839069208),(15,93545788397301344515351607825049277628466806040625156),(16,307632873995928908730539623356922874503188),(17,1531277205459083284),(18,3265856697748261537929965146382360),(19,2843515172773610545750667330262828264194318361),(20,54),(21,4584104377518990501017372037087257),(22,116561655931021),(23,9335070435223772020869),(24,911223009280366027766162071560),(25,628945781982589805106562662565),(27,462830544345350767486093518102030509613076),(29,2072663),(30,14764548120),(32,21103644608690191010825628886476464148),(33,15167725703),(38,15973761201),(39,16174153800),(42,172884213855163228176180007126816396845097),(45,99136086627477144262221829),(48,12101573059248096878609),(50,1393950400152331918238236866262517433351086104),(51,131954885132374),(52,344398989228762587355848980433095610277910),(53,9335137989764381384801),(54,1207024624592855044),(57,3726625148993387438100),(58,527424421231330254857652379796),(59,115461676786389453430644798),(60,38388006895662307666550809),(62,52),(64,8338892201599882748047),(65,3431418694817707868166),(66,549707643026093256057979797638),(68,529902415823005929172793262105),(73,76473413604266895136645320),(74,67707742059714625508016153),(75,6308116622980923079334460289318948),(76,5772050472),(77,139103456428220),(78,9298240002968559911044),(79,20920262322331890678032998996922098702925242376212),(80,61313034909718964674179545319371620356),(82,12618104424505784590358),(84,1135039609061105761),(85,11437373169107428777991),(87,164643002063448911374425880595880630726846569729302553),(89,111225344855139287552073769),(91,2150173128771892709854917366718489),(93,4132570614954423861292),(94,68725181423645),(97,539068416266718458408634578121970246172713),(98,421967749017621098016838501415330152333316),(99,9335137985916090704029),(100,5172606253489296430516770102632580),(101,628946084324486453285314863249),(103,14093884498193632993367),(106,99136086532888357612363801),(108,9335047913376740253780),(110,117661166960712),(112,13489586200),(113,3456875508420666293881537633147545287926104068),(114,11363649245956488470569),(115,3813588059840100953665745122611838131057639428),(120,1551065097506326448537128204777969586784043127599874211865),(127,1540282755446136851),(128,9335137999112176418975),(130,421297714733819544854836301298575493933340069512514211726010410516496),(132,140204713058466),(133,1182071540036068061029989020259089172685594633),(134,628950013370577446543891693742),(135,13614079969752927993876),(136,14647043593583743614985),(138,2535588431865160322075044725596182),(139,917576),(140,11363649242107861958661),(141,93696437024583479422476329),(142,38388006882151508784439321),(143,5071162016913953747814119388659854),(147,4685864846376405737503),(149,786456),(155,37782510923167361879416857),(157,15385107033861393260580),(158,4237311749177297981555786200275051154778791982),(159,51510100147642230938475128056690475030),(160,2576175538829649057683820822208565),(161,846789373845033079410140831769),(163,1148550411500306632),(170,13356032097),(171,479174070493839378320782106385083955093524),(174,37780887443024900887027720),(176,20771540461079818391499963722631512084),(178,7637807818416556556438),(187,8449626715836684763268),(188,56826890384325049247278468474989518852),(189,116558701731861),(190,139104395829405),(191,76776087722471077386100891),(192,4612122914324513988633),(193,38388006895679900456771609),(194,940937193163764750515459170377),(195,17114734818),(196,115154464449364470646071364),(202,421969743245047415084816250992950400696324),(205,12684927108),(206,1144046261915730118),(208,11544076420),(209,38091780385588968790168711301945731456472478818310),(210,1338770269389297339037920937426948),(211,15168225431),(215,1324083581899038726),(218,15973785726),(219,9298244506016820773021),(221,9408979012557108601019),(226,8449626715836684763271),(229,140204511518879),(231,37480611392548597035008028),(233,26297272838395678129823769),(235,84627943648308485461057558),(237,594280135524807817463193042965),(238,102266259734690),(240,76473413554726198113165469),(241,1387137825576951828),(244,93091568245876895357747245),(245,12987016787982039588881),(246,13134563722822712729673),(247,250085952787394322802864758806),(250,1085493418909008007),(252,130304879992992),(253,138554371768461),(254,3062407236757427003399),(255,15385615950514085339196),(256,732891939054826197901163962393),(257,5172606251371757555098082325217414),(260,140203907653758),(262,2548009),(263,1144046261915730094),(266,8855419053362740609158),(267,1391626030229389320),(268,42207857236279606717922844761017024671),(272,1139528367697264668),(276,2535563662182935433296210846433284),(277,84628386433217748785111057),(279,227806659927681517913882411028),(280,1085471976418680977),(282,76776087785531921086873798),(283,123708884181139),(285,128456817451800197893267464),(287,115763096345846591558852616),(288,1031441976640446613),(289,628949710622501109482640351387),(290,3434484921033132443516923968822504812766707716),(291,12483715218),(292,126035128889807458127282244),(294,132506520510561),(296,117111410835528),(298,76472970769809788768010293),(299,67798375979971741878909431214751973442),(301,12987079838376689000521),(302,11437512783995016241190),(305,12618009843415648755743),(307,16175112369),(308,8892402626148500684960),(309,324037385000190368336679920803713643367478193482252294),(311,1270082716897075218),(312,126941712344346214680379418),(313,2150158270771006118240176891420676),(315,42373990428584316358793377932725248132),(319,279804977834523933116106801160),(320,1085498917205590193),(325,14905446626656480772125),(329,126035128867289459990233148),(330,76473413595259146729783453),(331,37783101282031965672456265),(333,1144046262788145343),(334,14499438108649850052614),(337,1031444175731146949),(344,38085074311364760144543774),(346,279807093602304729303834894341),(348,53500944979185885357678734),(350,1148522919883980959),(351,1139543212245549256),(356,9298240002969432588460),(357,9298240007917436321992),(358,1182071540036068061029989426087454395779424265),(360,495202312986999510088120868889),(361,484618917385840316845448570179328858570756),(362,564561109960881122918252380185),(363,117658213859349),(364,29961965646353279914391515904291907012083186728964),(365,114859316620751259287593005),(366,250079908047615781915729231880),(376,11953868503918762827780),(377,11953868503918762827785),(378,11953940565911115702276),(380,257522056610770156716539805716),(382,1017931177758515355),(383,954875284611965060),(384,5679698671254388260722213331869718),(385,6896306498766480087492445184753684),(391,1468220762757849094),(393,1540298698364862486),(395,4605248179172709738345306038479912446600773657),(399,14094442945647475433566),(400,111225344823614090160480297),(402,4685864854622742921247),(405,28412966863738020437499911),(408,6653432566578965862610439078215684),(412,1139536614974324868),(422,10330901843836188139545),(423,250093206342352544623625445398),(426,38388006967742993730805780),(427,123159731503176),(430,15238028470082760794137),(431,14362935459),(433,139104999874717),(434,564561109961061304839451353129),(435,7010555477212431384733),(439,15369609357),(441,381130708009815835395019783644329325830162),(442,68916667825264620825124905),(444,257515709381291294091886379016),(449,1139543212245557345),(451,1531274456545656852),(452,17114734782),(453,93700089376344875878244402),(457,60452120606769046119235609),(461,68916151127278820704632857),(463,1085485721589112977),(467,9298113862036080705576),(470,2089123),(476,8449590687589555871876),(477,1139543210634641553),(478,139102986543277),(482,767611684758356772547232710662),(496,981902380739747986),(498,549698878387692532640177594510),(500,1842030525603495980),(503,1711436585125765173),(510,140203907334241),(511,1720444882952609847),(513,1540282755446259734),(516,9334975841486903722141),(517,67),(530,14020088509750731038780),(531,1585320401255948368),(532,13577312602188096593959),(533,10404391531424638009371),(537,1126025815756857522),(540,56826646978078644877256099148169682950),(548,99135754568056224505733137),(557,69824827285535),(574,1135030266232471708),(579,8376944686985552994818397932314679),(586,11363757332347545362452),(591,11363757328498919055401),(592,9408852910117939150934),(594,64685353223780759960363033),(595,126034354072506568654004260),(596,983027758704023976658423955460),(598,8412719718539650654308),(599,140202430939295),(604,2352974937655355013874126740987924),(608,287227781813469854648137752581),(622,27112800355),(625,10330613552982870097937),(631,881448370989410184922258546724),(637,140204712927439),(638,125909249663140),(652,99135754568063921825587208),(653,9335065932723589333078),(654,14020097521898996146268),(661,11363757328498918924313),(662,84628386433217747979804692),(664,114861087508177387602190381),(666,13134590742770001485897),(667,8855504633850288914592),(670,15237402456538739040278),(677,28412966877248819520938009),(678,1080994217999302828),(679,1135039063399170220),(680,1648386740299874350),(686,11363577185613537116185),(690,16912449632),(691,89464237222577361335427080),(692,3726625148993387438105),(697,1144046262788145326),(702,9297870650066969305113),(704,169124057326996271735671879073210044534658727866974228),(708,1017931177355968646),(713,6896306499370610955911931900362758),(721,140202632503486),(725,129359564235807841105625138),(745,8276094665860639745236720230613024),(752,13577884560991651110985),(760,37783433354946639397535773),(761,14093884491595690663998),(763,111531855936649796983791641),(764,72543998803600184572494024),(767,1126024166019596443),(771,940940819941250617650820399181),(772,89464680084040120937947153),(779,6288178391236631912454703068626969),(780,140204511731934),(785,1751936540138848260),(787,1769950938648330244),(788,1787965337157812228),(789,262470492295739760873408970758),(790,124824616366432827151122451),(791,1823994134176776196),(792,1842008532686258180),(794,66196547783641049131622548),(795,28412966809694825110355993),(796,8052809881137044397166236010749956),(797,10330505466592283009046),(798,3547445),(799,10330415389651463372805),(800,12581062293378654568473),(804,1769972931565568044),(806,11363577188362718978073),(807,160630891486083492514140404995917533618196),(811,79169736351753),(813,3514649),(814,3547417),(818,3318043),(820,3514653),(827,421971238626495623837783361260723659489286),(828,61149599567606382061974649203318980648),(830,3252519),(834,138552828133500),(835,3481897),(837,3547433),(838,14352044320389790793794),(840,1783483730447679532),(841,76473450326595713371463825),(842,1819512527466643500),(843,76472675513805021669228689),(846,102763306875732796031778836),(856,3547447),(860,103365905481791),(862,138554573168781),(864,3252549),(871,3023177),(872,89464237222577360865640456),(875,1144046261915467942),(877,14610298737421724516418),(878,84628386289094863456772113),(879,15973638241),(880,126035018231867610875183154),(882,130568490055422470280331314),(889,124258908332187),(891,14020088513050473570349),(901,1135026966690889852),(906,3514721),(909,4612068869479248314397),(911,287232617701125675311106826259),(916,3481957),(921,140204712632482),(929,3481969),(935,132506520772806),(936,107598382910851808959569961),(937,981897982156275784),(938,126034796825896133218549796),(939,4612194980714644938793),(940,14020088513050473963580),(944,10330559516384881221654),(949,2150098843603716459575852614696964),(957,88521356574736),(958,88521222373392),(968,4427119891651573693960647503465179189317148693),(973,14020088513049668231213),(986,119860593524760),(991,140204712763580),(992,15973761198),(996,125909249589380),(1025,15384967400829514850324),(1028,279807093712985176152765308945),(1033,35062427820024499074736153),(1042,11437553313092724842521),(1044,1022576255735541137062188507191),(1050,583944150102290214421471279212986682753044),(1051,240188780329932554224498057238),(1074,126035128867289459990429732),(1085,32039670540121858879045636),(1086,1351821),(1089,99136086640987943144554504),(1093,27808430103891370167156756),(1094,981901280825409620),(1095,27808430103891370167140360),(1097,3579051193653321211912),(1113,1144046262788145329),(1120,981902380337037398),(1126,1008926177124515936),(1131,1026940575633997924),(1136,10330415389101976133654),(1138,8191210140077751648279),(1140,132505581248678),(1145,309514329740841444447195701270),(1146,14093884498194169839678),(1148,12618104422856248696854),(1153,3416421),(1155,12618009843414641926169),(1157,11363577188362450542617),(1158,3383639),(1160,1481735960290443286),(1161,3383607),(1162,2547993),(1163,292172589650934328110566522900),(1164,292179541232660548004851425302),(1166,3416445),(1168,309521886338974382107604516944),(1171,131401304367238),(1176,12655038443398636167190),(1177,11437512784544503603222),(1179,140204713017564),(1181,3383679),(1182,2535603292889062664220725840937040),(1186,628941247698974383220416831623),(1187,105014904504479),(1192,140204712886434),(1195,9335034403677772824780),(1197,38387453493361538668937248),(1200,3449141),(1203,3416405),(1207,981897982156251301),(1208,3416373),(1210,140204713017532),(1211,262470492037476332793191841836),(1213,29319587400947447055491097),(1214,1139536614974398665),(1218,287231408959917638049996210196),(1219,2353026940507877404979661744947236),(1220,3514709),(1221,25692699239112873404039188),(1223,14093884494344469831742),(1224,2695479),(1226,703187724824897537175839735820),(1229,37783433305389451108917273),(1233,2531625),(1237,66497340275413366634348684),(1238,3449175),(1243,257520848090832965900962103304),(1244,140204713033950),(1246,38387896201690914952200230),(1248,84628017435285879810891796),(1249,140204712902846),(1250,9298240002969432588484),(1251,3023145),(1254,15237542059880044871702),(1256,10330424401798990340103),(1257,10330613552982870114321),(1260,1139531116677685405),(1263,11437512784544503603238),(1268,12987016787981905764384),(1269,3514711),(1270,2810167),(1272,14315123807345938309124),(1274,12544222866021097578525),(1278,1148555905367113890),(1279,287229897544375165541547163668),(1293,11678310534),(1294,14094172729670101811310),(1296,28412966863738020437475350),(1299,1144031959606616104),(1303,14020088513050473963612),(1306,5172564146903238229817440710402198),(1310,567044848352607465658708041748),(1313,102266460979345),(1314,11363577184513824161817),(1315,99136086609449551411879961),(1318,14647012062339038109700),(1322,309519165702428384634584989728),(1323,1026930671908069381),(1325,14647097636781151133702),(1326,132507124736176),(1329,15200680126069894455316),(1332,1080989268317118505),(1336,38386530966984125631946777),(1337,123159531086023),(1338,2531609),(1340,3481929),(1342,1139536614974136484),(1343,38386973823950984403214361),(1346,140204713033918),(1348,11544076423),(1349,1139506924200648861),(1352,15369552038),(1353,12987016787981436035104),(1356,103915527094429),(1357,129757741858993),(1359,12544240880419607224340),(1365,15237582615368918556697),(1366,11437512784544503373843),(1367,7220825053633943386419414843031561),(1379,1148550412103983266),(1380,8855391997672062066729),(1381,6494006103054195196039),(1382,841834288699143239014478413833),(1385,15973785798),(1387,9408979025751919280290),(1388,1148548761762971814),(1389,9408839372378203242655),(1390,9298185943824139460677),(1391,12544308441011691626564),(1394,6936768499818081550495),(1395,2352987320682783589940046306942996),(1398,140204712845471),(1404,53199119357155448965939336),(1407,12987070831176964505632),(1409,1711436585663029340),(1411,1148521270884950173),(1417,13134604256868827963428),(1421,126034501659974902867107860),(1424,140203907596478),(1425,99135754491495030974652441),(1432,140203907399846),(1436,115457101795695840645996606),(1439,72845418376549429549342860),(1440,2150175606465360032561454028734468),(1442,257515709381282286892631638024),(1443,1085471976418697361),(1446,2576128490155799620174094440783916),(1452,140203907596385),(1453,122408425186410819356295234),(1454,18740379517029239962648584),(1455,119688342092277903713206338),(1456,8228216247351033626654),(1457,8228216240753963761694),(1469,66195625320336024197562508),(1470,15168225414),(1473,14093884498194169970782),(1474,940872213290279997007087788065),(1477,7895918079571503816727),(1480,15089819494550180372486),(1483,17114710242),(1485,1139548160853319900),(1486,140203907227810),(1487,940872213290279993158461399100),(1488,8265145769249180598430),(1489,15973761121),(1492,15839568036),(1493,15839568068),(1494,15368822853),(1497,15973785697),(1500,9335137994716143583432),(1506,12544240884268099248148),(1507,37783285731457754636484630),(1508,12544308439912179998740),(1510,19948973304261589440970756),(1511,137454323122354),(1513,8855432568010047725680),(1517,9408839372927153725590),(1528,140202632405182),(1529,103669890568996971143118898),(1531,15975402814529660551188),(1532,9372026977614801977479),(1534,1076484570118422661),(1539,15369535652),(1541,76473007717341131984928900),(1542,15237433991081979469849),(1545,139104060465309),(1546,1026938368556441637),(1550,1139536614974521517),(1555,8449626715836416032917),(1562,1076484570118422662),(1566,1139532215585316888),(1569,11438129848614100836376),(1570,76473265962750964663812252),(1571,11363649242107862130708),(1573,20771398479259925572409333558976823340),(1576,2150173130585465956269840052797468),(1577,119687567288493311217205314),(1579,11437373172956055117849),(1580,8707894651364618895560),(1581,15973761063),(1583,15973761159),(1590,12617964804669790674951),(1593,257522055762161382530610438152),(1594,15237433991081509568537),(1595,103367843486942513972305945),(1597,129757741858988),(1601,11678310551),(1602,123708884181126),(1603,107598678058756990325727277),(1604,89464347903039054343864345),(1605,38085258972469627871150124),(1611,11363757363134139375652),(1612,126034243319974085320417305),(1616,14020088509751603486811),(1623,32038674249289998237229062),(1630,479174403733858875669633520887051598757894),(1634,15385039467770878173204),(1636,88517128732700),(1638,15237542093418975084594),(1644,14610330271413866733609),(1652,17114636495),(1654,124809201172684),(1658,117111410917448),(1660,119860593524776),(1665,3911160158018880258092),(1667,1589788262325731348),(1668,10469679125),(1671,6443139112),(1675,279803768797938268057018507284),(1676,107603142224867673034735652),(1681,3505205672211856277508),(1682,132506319184038),(1687,11400596804790783901776),(1688,140204511576223),(1693,623994323798635252136325742724),(1694,1148557008100360354),(1695,8781614062669124649094),(1699,10330505457795518857223),(1704,15100182568),(1707,4259615216634865389204808041038199806283407404),(1714,37480611392548597034950684),(1718,15368495141),(1719,3689794707390111727620),(1721,139104396026057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562888 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d6452e84ab08f1 0x105c25e855f173a 0x2b405f822880df 0x96c0d68592810f) (w 0x7fc38a89df010e 0x1dbc3ba86b112ce 0xb3c152860b0eee 0x154c2b180251532)) (q (w 0x1ec426f8bb30502 0x4c2e280550b96 0x12f43dc847d00de 0x15d43ce879f0f66) (w 0x1eac2e0812b0052 0x1f400d87ad082e 0x9601e843f0016 0x1de411c83bf0b19))) (q (q (w 0x1b3461e84490ac2 0x1cc17384a71a12 0x2ee43d8850d0326 0x1eac01e843f004a) (w 0x1eb4005807d082e 0x1e7c095831d0036 0x1ea401d80e08017 0xd44629401b8016)) (q (w 0x12bc2b58cbd0f6a 0x1e6400986c90576 0x98c0678a5b1722 0x1bd4387876f0156) (w 0x8f4226840b0d52 0x2ecc2a983d30b8e 0x106c3d680650f62 0x45c3cf87b300fa)))) (q (q (q (w 0x107c3d5801b0f72 0x4ac014800b0f52 0x4c42e485fe804b 0x148435e83710bd2) (w 0xa0c1708bab138a 0x259c48e81ff07ce 0x17042ba80a3004a 0x2f43cb83d3089a)) (q (w 0x1eb403287b109be 0x1e7c3d9807d0836 0x1eac00d87b9022e 0x4ac00587a9083e) (w 0x7e42a740258052 0x301c27a816b05ee 0x94c131818b0f32 0x1ac431e890d1886))) (q (q (w 0x8c00986f10dce 0x1e5c26f802506aa 0x1eb403280bd0f62 0x1f42e0823d0836) (w 0x1ecc014841f0f56 0x1ee42ba87a90f3e 0x4ac00581170036 0x6e0f88a9a8017)) (q (w 0x20ea011cc35172d 0x23a012c83905ce 0xee45985730436 0x7d201ec0df1715) (w 0x852032c5610546 0x129445e40118022 0x4600a801080df 0x16f428e8189052d))))) (q (q (q (q (w 0x2ff469d40158a46 0x2102039c4df0596 0x21e53488450a12 0x2d7c36d855512b5) (w 0x23e26f84fc8117 0x2b62b584b11371 0x2f628182190a01 0x89405fc18f1911)) (q (w 0xb9c28480148183 0x271c0594015889a 0x2482059c50f0182 0x30624184430b9a) (w 0x122418489110a31 0x14343cd80be81c3 0xc1c2408ad8817f 0x194c0d4853d181a))) (q (q (w 0x18c06f863b16ba 0x7b45af84c681e7 0xca4394870f0222 0x1bb44b380d30756) (w 0x2f14445888f130a 0x3f62de82e70816 0x229a033c0671149 0x942095c6850836)) (q (w 0x106c450412d883e 0x106c41e415b917e 0x106c45541899072 0x229a0c7c12d1132) (w 0x25d2095c12b083e 0xb0c26d87291a32 0x311c2858ba30d42 0xa411e88bd182a)))) (q (q (q (w 0x2ecc005807d002e 0x35c034419f950a 0x2d8c534889f00d3 0x26e40cf841b096a) (w 0x170405c80291766 0x6242ba8013031e 0x67e005807d002e 0x2bb4034c0690725)) (q (w 0x6c62ba8a69113e 0x2b5c21887bf0021 0x106c0d889510e66 0x17541d6818f0052) (w 0x1f400b81890aea 0x2b9c3f641b18016 0x88469882a502be 0x4423284310b46))) (q (q (w 0x2544399843f0f7e 0xa40cf856b0362 0x63c2e080b9025a 0xeb403e800b002e) (w 0x45c2ba80130baa 0x37421088ba833f 0x2c03e80170bc6 0x70620c83568363)) (q (w 0x13a0cfc19f0362 0xbc605404f8aea 0x31ec2a08753005f 0x43404981d103b2) (w 0x55a086c4df1766 0x79620589d11682 0xa94071898f04e5 0x1f3415083e5059e)))))) (q (q (q (q (q (w 0xddc03f81e502be 0x5bc40685c50816 0xef44a3869683cb 0x2764150875308ee) (w 0x55a0f6c16f101a 0x2ab20abc15f089e 0x1fc0f283e50d72 0x55c3e682a103da)) (q (w 0x1e1c52b82ed02de 0x262438a86090606 0x244c49d86870cb6 0x1a434d86a10d46) (w 0x227c5348c470326 0x4b411e8189021a 0x63c2e080b902b6 0x180c03e800b002e))) (q (q (w 0x229440680290b8a 0x106c44e819f009e 0x12cc0f640698832 0x1a6c48988250fd2) (w 0xa411e8189188e 0x2c00b818f0172 0x1a420d819f00fa 0x7ac0ab87870f9a)) (q (w 0x5c0c780b902b6 0x13c452807d0016 0x120420c841b113a 0x311c41c410d80d2) (w 0x1c640f2c63d02df 0x2e4014823d021a 0x1f40058017031e 0x25c40b7410d8836)))) (q (q (q (w 0x2e4014823d0caa 0x1bc20b7c07d0016 0x8f40b7810d03ca 0x5c0c780b90052) (w 0x43620d807d0016 0x137c5d983990339 0x1a4208810d113e 0x106420d889d009e)) (q (w 0xce2027c19f0c06 0xcd40ec8247000e 0x67c301819d0ae6 0x230421a85d7179e) (w 0x5c0d88bb30732 0x13c06e84df12fa 0x2e6c03e800b0bc6 0xe6446085d70862))) (q (q (w 0x25f40d88bb3002e 0x178c02780dd09be 0x52a034c07d0016 0x20943f6814f069a) (w 0x1a6c35189130cb6 0x86c603818b0aba 0x6742b9829b066a 0xa446085d70bfe)) (q (w 0x180c00b818f025a 0x25f40d88bb3033e 0x3746b9806909be 0x1f400585e3009e) (w 0x2a4c2278036821b 0x3440a681510112 0x277c13087ed054a 0x196c4c48715104a))))) (q (q (q (q (w 0x8f434d86a31226 0xde2e285c10172 0x9843f682a511c9 0x171411e882513be) (w 0x112c2d08d5682df 0x1ddc56f838707da 0x5bc35486b112ce 0x29f417081dd05fa)) (q (w 0x29140f3818b180e 0x2a440d480371216 0xddc188839d0ade 0x1a46b98067021a) (w 0x102c26f8bb30aa6 0x2e40ad812d047a 0x67c2e2818f0b82 0x6c400b88150052))) (q (q (w 0x2c2f1804f01ba 0x3054522403780fa 0x8f4354897100cf 0x2c03e80170052) (w 0xa411e806680d3 0x19e005807d002e 0x17f42fd81df0529 0x2d7c1ff831f0d22)) (q (w 0xa8417782ed149a 0x142c08d82210606 0x15d40c48c1502ae 0x2e4096840b022e) (w 0x22f401485c50b82 0x262432d869b1276 0x1a403386a30e2a 0x67c02781b1006e)))) (q (q (q (w 0x1f400b815b031e 0x78436b410d8016 0x1a4c167822d1486 0x6a4110878b0542) (w 0x5440af8163054a 0x4343b0893304c2 0x1fb403386a30cb6 0x6c401b8069104a)) (q (w 0x171402780dd102a 0x4b40c7819f0c06 0x5c2f18029047a 0x2f201bc00b00fa) (w 0xa840b580c70136 0x20f41a787d108ea 0x205411e82610352 0x20943f685c50c06))) (q (q (w 0x108c03e80170052 0xdc18e800b097a 0x6a412c8076809f 0x1f443688a4706c6) (w 0x57c49d868714f2 0x311c16e869b0d42 0x178c11e88c303b6 0xf8c01485c5117a)) (q (w 0x18c18e84bd0846 0xdc03e8017107a 0x57c16e40678016 0x1de16b87d100d3) (w 0x20f40318067018e 0x22f440a8029047a 0x12f4211807d002e 0x13c01b831d0016))))))) (q (q (q (q (q (q (w 0xa441287ed117a 0x13e005807d002e 0x19e45d841d04a9 0x5c01b831d009e) (w 0x19a027c07d0016 0x1f400b8037063a 0x11d403540678016 0x20f462382d703b6)) (q (w 0x19c25e842307c6 0x8f402786a912e2 0xdc18e85e30052 0x1f400b88bd102a) (w 0x1dc45d404f8016 0x954233847500c6 0xa411e8951107a 0x22f440a8037063a))) (q (q (w 0x4c005807d002e 0x1504250404f809e 0x19e40a89371a7a 0x67413a8237048d) (w 0x10d45cd85fd179e 0x3c1cc89570bae 0x108c03384df09a2 0x5c0278037063a)) (q (w 0x1fb203bc00b00fa 0xa6c0a78913104a 0x12c62f80470d36 0x6741418c851216) (w 0x175c5cd85ff0bfa 0x22ac26f802912ae 0xc7421180670026 0x1f400b804f006e)))) (q (q (q (w 0x5ba023c0770016 0x12e1cb839518b6 0x13fc0d4839d02dd 0x1a6c489804b1522) (w 0x17fc2fe82831216 0x5c45584df0052 0x1fb2063c00b00fa 0x3c0a88a7102e2)) (q (w 0x31c2ec81dd0ade 0x20540148077008e 0x4c26f8c1d1156 0xdc18e842300ce) (w 0x2c03e8017009e 0x3c2a08c7a801f 0x3e02784df183a 0x13fa023c4df18b1))) (q (q (w 0x244c02580678126 0xa40c5855d0d36 0x1f400b88ab09be 0x5943f6404b8016) (w 0x2f3c412824704f2 0x1bc41f080e90d62 0xbfc1c38007000a 0x17fc0258c0705c2)) (q (w 0x13ec00980470bea 0x13545dc851b099a 0x3c21f845d08d6 0xa445584230172) (w 0xc74005807d002e 0x3e02784df006e 0x15bc5488a891435 0x23042a18047872a))))) (q (q (q (q (w 0x11842388bab180e 0x107445d8bb307e6 0x2c03e8017001e 0x142c4404b809e) (w 0x175c5e7407789be 0x1dc0d0409387ba 0xc7426f8c1d008e 0x107445d8bb3006e)) (q (w 0x1f400b800f009e 0x20f2023c04b0016 0x5bc3568a7901aa 0x2a440ee81a90de6) (w 0xe541ce856f0026 0x20540148ce90732 0xe0c46183b31766 0x5c20e88bb006e))) (q (q (w 0x137c53e800b00fa 0x11c60383f105c2 0x17f2063c00f009e 0x162400682470532) (w 0x175c04984df063a 0x11c04780c71182 0x5c027800f0096 0x3e01b800b00fa)) (q (w 0x11e23284770021 0x105c01b831d057d 0xbc008404b801e 0x74449b820e805f) (w 0x15045d58c7b06d6 0x105c01b831d005e 0xbe02584df001e 0x15042b981bb0021)))) (q (q (q (w 0x75426f8c7b0f82 0x3c025802f03b2 0x10645398066805f 0x12c01b831d09be) (w 0xbe007802f082e 0x11c13f8377061d 0xa8436280f1087e 0xb74051817b053a)) (q (w 0x64c03188b50a12 0x1534609404b915e 0x141428183e50196 0x11dc53984b300fe) (w 0xadc36b404f808e 0xa84027809b0d2e 0x58c3f587cf0f12 0x12c0a8815902be))) (q (q (w 0x8f420581a9035a 0x2c03e80170052 0x1064456802f006e 0x12e00784171022) (w 0x2c412e8321039d 0x1d2462380e50236 0x1a0434589711226 0x18c02586d10d06)) (q (w 0x8f445a83b31076 0xdc005807d0bc6 0x22b401485c50c06 0x22c401788af0832) (w 0x132025c00f082e 0xb3c44684db0ac2 0x5f464389d902d6 0x9740e787eb054a)))))) (q (q (q (q (q (w 0x277c058817b0506 0x311c072811b104a 0x1a044b889031226 0x18c28686d10d06) (w 0x22c42e285e3047a 0xbc45780990b7e 0x12c0058017006e 0x1f4014800f082e)) (q (w 0x204406c806a802f 0x5ec03487ce809b 0x23a441d8063009a 0x22bc02580170352) (w 0xa403e823d115a 0x105c20c80370016 0x2d1a00bc02f001e 0xeec1418c450202))) (q (q (w 0x195c31e82391216 0xe4c3fe88930de2 0xc742b482e7178a 0x12e22781130172) (w 0x7f448582850ced 0x244c12989f507ae 0x1954329897112ce 0x2354420806301f6)) (q (w 0x102c0af8a710096 0x12e2e080b9047a 0x12b45458c830829 0x23a42b086df009b) (w 0x5f44ec88d714e6 0x105c20c87d50fe2 0x223a033c02f001e 0xe7c32b878102c6)))) (q (q (q (w 0x5f40358cf9087e 0xe4c3fe87c313b2 0x29fc033856905ce 0xdc18e80290096) (w 0xbc00784170832 0x1f400580170172 0x19e2b4883e8097 0x1f402580699192)) (q (w 0x3c20c80370016 0x462025c017005e 0x444035c63f14ea 0x22c06980db0c52) (w 0x171411e840b1232 0x3f4220844b0766 0x164035407f8172 0x65c087857a80d7))) (q (q (w 0x1b6c34885550a4e 0x14c35783c48117 0x29343b08b450cb6 0xab4035808b0cfa) (w 0x112c220807f0552 0x171411e840b01fa 0x1fe28483b30172 0xf141eb8cc50d51)) (q (w 0x102c33e8a4d0c52 0x24e17c898a8117 0x293404586551a8d 0xab46b286911932) (w 0x171411e840b0552 0xcca045c1970172 0x36c02989331322 0x17cc29a887a8133))))) (q (q (q (q (w 0x259c4818777153e 0x10a2063c6a90d62 0x3bc5e683330d9e 0x31c556825f13be) (w 0x1714205808b0132 0x1fc2e083b31026 0x8f405c85090126 0x256a03fc0930332)) (q (w 0x1b6c34883a30ab2 0x9403f408b96be 0x8f442188451082 0x1fe18e80870172) (w 0xe1c6b284bf07fd 0x24ec08d80fb04a6 0x197431e89671006 0x1b5436686cb0d62))) (q (q (w 0x171411e80d512f6 0xecc03185c10172 0x29cc026804e8127 0x2e8c00885b10136) (w 0x251c15b80cb0812 0x180c20c8a43059e 0x105c02582a10012 0xbc3f8800f13b2)) (q (w 0x2c03e801714fe 0x11dc29b40118052 0x176415985fd0bf6 0xb543c782a10022) (w 0xc740a8815f02c6 0xdc2b487f10096 0x1f400b8a7f005e 0x4fa008c0290016)))) (q (q (q (w 0x94c485811b0516 0x2d6c4b88913149a 0x345c32a865316be 0xba4171801101f6) (w 0x15a446a88d90126 0x8f4205807f00c6 0x12c2e080b90b8a 0x3c20b802f002e)) (q (w 0x2c03e85e3006e 0x15a442240118052 0x44034404b91b2 0xdc005807d002e) (w 0x46017800f0832 0xbc20c8069006d 0x5e03e800b001e 0x3c0088aed0025))) (q (q (w 0x1f0c06b88e0809b 0xa42b4831d0726 0x10fc5e286f10cba 0xdc03e800b0172) (w 0x4c2ea85fd009a 0x424023404d8022 0x17541d685fd009a 0x3c0088013015a)) (q (w 0x4400983ad0e66 0x2b9c57687f0808f 0x1f544e1815f054a 0x1efc46b84650956) (w 0x11c4a8843f0e66 0x1f405c85c1002e 0xeb4017800b0052 0x3c0088013015a)))))))) (q (q (q (q (q (q (q (w 0x11e03182dc802f 0x5ec3e7815f1076 0x2c014823d01b2 0x4400980ad006e) (w 0x5c4578419115a 0x1f40078417005e 0x4400983ad12a2 0x4605a806a801f)) (q (w 0x5e06d81ad03dd 0x244c62380eb04c1 0x1b44341868112e2 0x1b6a017c063047a) (w 0x16c06a862905ca 0x24ec53c898f0be6 0x964623869b0d42 0x8f420580d301d6))) (q (q (w 0xde2e2802f0766 0x75a026c217188d 0x2934130804f922a 0x8f420586910ed6) (w 0x2324033889c80b7 0x35c027882480cf 0x1a62858160809f 0x472035c50b038d)) (q (w 0x1fe45d87ef0936 0x1a6c489838b06b9 0x24e11e81d31216 0x262c1f583590871) (w 0xf4c0558bc91196 0x16ec11e854b026e 0x1a6c48689130172 0x2662ae86a31312)))) (q (q (q (w 0x1a742d08a2f022d 0x1da404c88bb089a 0x1574351863d1312 0x108400580290172) (w 0x3c09585bb0836 0x26e03e8193063a 0x13ac274852f05e5 0x188c13086bf037e)) (q (w 0x14402b89130e52 0x311c026869b0d42 0x64c2dd823d0816 0x2b62288b9e80a3) (w 0x13b4063c523022d 0x8a435f80ad05e2 0x1da405582610c46 0x1a8431e89130e52))) (q (q (w 0x16ec11e840b0d36 0x22c421088ad0326 0x14405a85a1083e 0x171c06f85a507b6) (w 0x3c095809b031e 0x2c03e8029063a 0x148c2858754815b 0x8a413081170d52)) (q (w 0x14405a80ad049e 0x16ec11e85a507b6 0x1f40c9800f0256 0x37c2e3841f1162) (w 0x2c18e809b031e 0x5e403540518052 0x2d6405380b5116a 0x1a1c4f5801304a6))))) (q (q (q (q (w 0x1abc240848b12e2 0x98451086a90d5a 0x3c09585bb047a 0x107c456807d0326) (w 0x63c06f85c70842 0xa4005831d0136 0x348c202406b80a2 0x39434d890d080e)) (q (w 0x2b60d685c70452 0x15e05a80570099 0x148c3a883530b05 0x1ca43a180a50872) (w 0x6fc0de8117121a 0x311c026869b0d42 0x6b402b80ad014e 0x171c06f805100d6))) (q (q (w 0x26c0c788ad1162 0x10840058029047a 0xc74007812b083e 0x108404a405180fa) (w 0x3c095841b083e 0x1ae005807d063a 0x107c41d405180a2 0x25409b883e812b)) (q (w 0x4ac210800b0052 0x25603e831d001e 0x21f412082430251 0x29fc0448a3d0fda) (w 0x11343e880130b96 0x14445e84df0172 0x108445d81810506 0x1f418e800f0256)))) (q (q (q (w 0x107c455800b0052 0x2eb42f440898836 0x18f44c48769070e 0x28f40c582530d46) (w 0x11342dd8029047a 0x14445e84df0172 0x1f4005841f1156 0x4ac20d84211176)) (q (w 0xb2204dc31d001e 0x5cc04784f503f2 0x138c2ae878b0316 0x244c32e863d0c2e) (w 0x179434e8a630de2 0x22404d85970b42 0x137c08b85750302 0x22f43e8844d0172))) (q (q (w 0xa411e88bb1156 0x106c20f84210016 0xc74007812b0b76 0x226035805100fa) (w 0x301c26f82e10041 0x4dc0c588cb1192 0xa403e80b90132 0x3c09584210016)) (q (w 0x2240358051063a 0x24415c87ea8043 0x3d43c4815102b2 0x984357865b0456) (w 0x2df40d381a9008a 0xcec19a833d1522 0x171c035807d047a 0xa4005808901be)))))) (q (q (q (q (q (w 0x1f3c21088ad1022 0x107c01088af09be 0xc4c5c240ad80a2 0x196c3b4830701ea) (w 0x18f45be890d06ba 0x94c002869b0d46 0x14840fb818b0342 0x8f40568bab180e)) (q (w 0xc74007812b0b76 0x2c04480df00fa 0x137c21088ad0052 0x14420f8021115e) (w 0x5a42b68a34815b 0x31dc3f584810026 0x22406f89070806 0x1f3c40880290016))) (q (q (w 0x22bc21088ad1766 0x366028841f0042 0x1ac431e824504c1 0x47a06ec5bb047a) (w 0x249c2b682bd13fa 0x3643f584810026 0xc1c483840318ee 0x1c00280e916fa)) (q (w 0x2ecc408841b0342 0x22bc26f8421115a 0x62c06e86fd00a2 0x22c405680a7016a) (w 0x171c06f841f0042 0x3c095806b0112 0xa403e800b063a 0x91c2198130800f)))) (q (q (q (w 0x2df42ed800d0bfe 0x33a417b833512de 0x7dc0f980131756 0x1ddc00380cf03aa) (w 0x106c0c5887d01ba 0x1ac18e800f0256 0xa404480df0b8e 0x154c26f87cf1162)) (q (w 0x22bc21088ad1766 0x28c028841f0042 0x1f405680b5014e 0x6c04640078016) (w 0x4c10482c90d7a 0x1ddc11580cf0f12 0x98435786b10cb6 0x2a445be81a9008a))) (q (q (w 0x13d419d8335067a 0x154c0038c07011e 0x22b44578bb309be 0x2242e380df0042) (w 0xa403e823d00d6 0x4ac20f84210016 0x1e028831d001e 0x3dc45681b90131)) (q (w 0x37c04a852d04c2 0x2c420f84210b8e 0x1a8c32d869b1226 0x4ac11e80070a56) (w 0xa403e831d001e 0x168434e40218016 0x8445d88ab0136 0x2c429586a31312))))) (q (q (q (q (w 0x106c09585bb000e 0x8f418e8421083e 0x3c005802900fa 0x198c137899a800f) (w 0x34c06d80190006 0x3d44ca812101ae 0x1a8c32d866901f6 0x102c295828f08a6)) (q (w 0x1f40588029047a 0x132a001c00b02be 0x1c5407d8387064e 0x229c005865b1312) (w 0x211a00cc00f000e 0x1c453800b00c6 0x301c56e4021801e 0x62c010889305c2))) (q (q (w 0x113c00c86a30aba 0xa40af8003116e 0x2c0588007001e 0x1064455401980fa) (w 0x10640334021915a 0x277c0d7837500a3 0x48c08381cd04da 0x190c330867b00da)) (q (w 0x2eac52b8a4d0c4e 0xf5417085f10a42 0x1c6c1c3859b0b42 0x34c06d802108ae) (w 0x102c0ae80f701ae 0x244c14780b1000e 0x2624334865b0d36 0x642b2852b0d46)))) (q (q (q (w 0xa403e823d001e 0x2f344ef40218016 0x1b40e6826d00ba 0x4943218661020e) (w 0x36c0778a4d0242 0xa3c058840b01ae 0x1a8c334869b1226 0x227a02ec23d0a56)) (q (w 0x81c5e68063018e 0x17413089330072 0x742f885211756 0x16841ea83d705c2) (w 0x115c38d83870b36 0x244c05880070816 0x14ac35189890d36 0x2c014807d047a))) (q (q (w 0x2264031883a803b 0x15940038021003a 0x66005800f0032 0x6420e84171175) (w 0x3c00188c4803b 0x6600c8417003a 0x229c46d8569108d 0x2c00788b7000e)) (q (w 0x52200ec41700fa 0x104c208829b02fe 0x137c11a8a73081e 0x2a6400d82ce8043) (w 0x15b425a82bb15b6 0x1c0b580210073 0x17626f800f1056 0x211c2ae8d6d01a9))))))) (q (q (q (q (q (q (w 0x195432c897114f2 0x1fdc06b815901ea 0xa42ba83b300ba 0x2e400388a7097a) (w 0x1f4005800f116e 0x17600e8bb3082e 0x14ec019c0331751 0x1fdc0b582cf128e)) (q (w 0x4c54c8a7f0502 0x17447581870ac6 0x1c415807d0052 0x3c20b88b70016) (w 0x1f6c00e8bb309be 0x341c57f401d801e 0xee2fc803a80bb 0x17a424282ad1895))) (q (q (w 0x172c12d8b830c16 0x61c2a980130b8a 0x16ec014840b1746 0x2934499406780fa) (w 0x14bc1ea86db169a 0x172c12d85e90b56 0x1ac42dd840b0b8a 0x26243b389670e1e)) (q (w 0x15740cb823d0232 0x2e45e286f10c7a 0x18c026406b889a 0xdc036c0a7009b) (w 0x1a201bc1ad0452 0x20e405c844d0326 0x1a629185bb1132 0x1340f780a70451)))) (q (q (q (w 0x22611e80d702b2 0x1954044897101c9 0xf5c0c6805a8113 0x45415382ab0b36) (w 0x35c0ac8ae713fe 0x23622680b90b76 0x1a74143859b0329 0x259c489890b093e)) (q (w 0x75c32a865312e2 0x25605c85bb047a 0x1faa034c069022d 0x15440e40998736) (w 0x15641087fd1022 0x26e3e78365074d 0x46c12d842712ed 0x244c38c83eb030a))) (q (q (w 0x194c32e8967123a 0x17142dd840b0caa 0x220a056c3b3089a 0x1214376862b14f2) (w 0xecc12d84c30b26 0x1c64358826a818f 0x75c06980db018e 0x23544208063015a)) (q (w 0x102c043804b002a 0x113405c85bb047a 0x560c08287051a 0x2c03e8069113d) (w 0x2934026404b800e 0x25c08d86910f22 0x1d5c15a80b3050e 0x22d429181930766))))) (q (q (q (q (w 0x5445888af1076 0x16ec11e840b010e 0x1714005800700fa 0xa1c2f640158052) (w 0x182c05f84bf0176 0x1a1c3b488f51672 0x18f40d582591276 0x311c017869b0d42)) (q (w 0x16ec11e804d008e 0x40a034c5cb0b8a 0x2584138893b131e 0xa1c64b82a90d36) (w 0x172c2e285bb047a 0x182c29880ba812f 0x1da4152811b1672 0xb3c489893b0e52))) (q (q (w 0x87434d86a10c7a 0x172c2e28c7301ca 0x1b44106811a815b 0x2b414682290d22) (w 0x64c2e28661012e 0xbc00b40978a1a 0x2d404b8629035a 0x1a60318069014e)) (q (w 0x102c45888af1076 0x19a04bc0790b8a 0x24ec387876709b6 0x1b9c4b3898900d6) (w 0x2e42b48bc51086 0x604143828d089a 0x19e03e800b0052 0x295c0c88641070d)))) (q (q (q (w 0x123c2c9406b8172 0xab435489bd12ce 0x36c02d876b0236 0x2104035809501a6) (w 0xa34143806711aa 0x25c05c844d0302 0x542ba8055036e 0x26404d816b0096)) (q (w 0x4c2e285cb00f2 0x3c014823d0816 0x105c03e801d0b76 0x80a00ac00b000e) (w 0x187c5ed84150632 0xaec25a816b0b5e 0x2543f880d10396 0x1f411e806b011a))) (q (q (w 0x227c1d6800b0052 0x210422688d5000e 0x105c00e88af0faa 0x1dec3de4055802a) (w 0x3ec06b805f0efa 0x19e202dc15101ea 0x187c043821d0aa6 0xaec25a8389059e)) (q (w 0x222a02fc007001e 0x17c1c980d702b2 0x1d0c24a828300b6 0x1bc4376865d0c7a) (w 0x2e422682e7178a 0x1c00e802900fa 0x20ec02a80150016 0x17e0038839082e)))))) (q (q (q (q (q (w 0x1e243f580890db9 0x5440b9816b0022 0x19e2b488b1047a 0x56402b80890c75) (w 0x1e22035c23d01ae 0x2a6440482cf1486 0x177445a856d0a46 0x72c15d8b210c3e)) (q (w 0x19c035809916c2 0x15a428688b10f9e 0x15402f81930096 0x1f400a8603075a) (w 0x1c20b801d0052 0x137c01c40158016 0x1c019403982d6 0x251c118403389be))) (q (q (w 0x12e2b1853b1532 0x8d435e83150075 0x137c003800f0096 0xee01c803302d6) (w 0x2b2428785f70af5 0x2b92025c00b116a 0x99c2b1853b1532 0x1e241da804b00ab)) (q (w 0xe401985210076 0x2ecc2a984bd02d6 0xc445a404b9022 0x19641048a790e86) (w 0x56403c863b0026 0x1f3c02587eb01ae 0x105c00e802900fa 0xc60058063002a)))) (q (q (q (w 0x56404682e91115 0x2e43fa88df01ae 0x34bc129404b889a 0x301c5d5818b0a42) (w 0xecc287809f05c2 0x137c2dd8029047a 0x2c05c8bb30aa6 0x1da202fc44d00fa)) (q (w 0x28f42f4818b17ee 0x4c01985cb0a42 0x137c2dd8029047a 0x1f400580b91766) (w 0xe40254067889a 0x19c1d681870fb2 0x1f4014803100be 0x137c0058417003a))) (q (q (w 0x172018c0151766 0xecc3f080d702b2 0xa43e188450072 0xc400a8bb3003a) (w 0x1f400580b90012 0x5420b801d00ce 0x12e01884171076 0x12c0c380671075)) (q (w 0x137c20b801d0062 0x19c44c4031802a 0x64443d404b800e 0x4540fe8491075e) (w 0x56411788f300ba 0xe441c87e901ae 0x45c05c844d0096 0x2264450880d0f9a))))) (q (q (q (q (w 0x105c00a8bb30062 0xa403e801d0b76 0x5600c80070016 0x1f4005800700a1) (w 0x15746b6832e803b 0x195432c897114f2 0xc6005807d0052 0x21415b803b0f81)) (q (w 0x2e5a01dc4df0292 0x1b9201cc4df0072 0x82025c4c11ade 0x1c007803300aa) (w 0x104401d40218072 0x845698c5f062a 0x172c02583d102fe 0x1fbc01c80130b8a))) (q (q (w 0x34406b80d301b6 0x18f432d81d700b6 0xa411e840b0d46 0xf8c00785650b76) (w 0x20fc40c84df09c2 0x2c05c81c10fa6 0x2dea010c01d00fa 0x143c467403982d6)) (q (w 0x75c00982090062 0xe43f780d7009e 0x2df41838315119a 0x23c0168177000a) (w 0x62c1418c27180e 0x18c010855d1216 0x1c01487d3107e 0x1f400581c107c6)))) (q (q (q (w 0x7620c801d09be 0x7420c84171159 0x20f200ac019002a 0x226c005841d00de) (w 0x4ca00ec007002a 0x30d412080050336 0xb2c236808f06de 0x5d4003800f00e6)) (q (w 0x107400c80150fa2 0x712010c01d09be 0x9a40198c350a72 0x137c0108147005b) (w 0x1c0ba841d003a 0x7600c80150fa2 0x18c31d823b0cb1 0x4c0a388c3107a))) (q (q (w 0x1f401e87ed00f2 0x22ec00788c50052 0x1c44d800b003a 0xee44604021802a) (w 0x30d42578423000a 0x137c0038ce90576 0x5400e88bb1766 0x6a44a28a908063)) (q (w 0x244c4998261054a 0x20f461a863b0ca6 0x226c005807d047a 0x22ec5d984df000e) (w 0x643e8816b003a 0xc400985c5002a 0x8fc50e40338052 0x1d3c1cc88c3029a))))))))) (q (q (q (q (q (q (q (w 0x643e8816b0aa6 0xc400985cb0b8a 0x20f4031800f118a 0xcc068800b1136) (w 0x8461a804502aa 0x1c00e88bb1766 0xce01484df002a 0xe61fa863500c9)) (q (w 0xcc2b987c90846 0x5ac40a81b31532 0x1401880190fa2 0x22ec5d98021186a) (w 0x137c00a8007003a 0x108c54c80388067 0x2f401cc5630f92 0xc461a80050066))) (q (q (w 0x2054003802102d6 0x2ecc26f80190fa2 0x8600a801d1176 0x643e888150071) (w 0x1fb461a800502a2 0x22ec5d9800b02b2 0x137c00a8007003a 0x2741f280ca8067)) (q (w 0xcc10c823517f2 0xc461a800500f6 0x5640b187ed0f16 0x1c007800b02a2) (w 0x137c00c87d1102a 0x5400e88bb1766 0x1ac41e40218042 0x231403e80290fda)))) (q (q (q (w 0x226c00588bf001e 0x22ec01088bd000e 0xff415d8015003a 0xc600a801d1176) (w 0x5ac0db80691079 0x4c2e280790fda 0x1f420585750062 0x205400788c50052)) (q (w 0x22ec00c87d1117e 0x1c44d800b003a 0x6600a8021117a 0x1f42e2802f1079) (w 0x8445e80130052 0x5400580071136 0x20f401b87568063 0xad445f823d0062))) (q (q (w 0x22f400788c50a46 0x6446180290042 0x2c00e88bb00fa 0x4c00380151136) (w 0x1a54156808a8063 0x18bc314844308a2 0x5c52a80a7050e 0x305402387570166)) (q (w 0x22fc11e840b107a 0x22f429182b50766 0x194c01f89cc8067 0x36c02980f906f2) (w 0x4c0188032806f 0x3c462802900fa 0x230c00e88bb0016 0x5444d80210032))))) (q (q (q (q (w 0x7bc41e4031800e 0x2c01088bd00fa 0xce00a80071136 0x15ec2c182050d29) (w 0x24743a182db07de 0x148c35486ad12e2 0x125416d82b08073 0x1c3c076863d123a)) (q (w 0xe0426489b70e32 0xecc1058551070a 0x293439b80d70a12 0xee29182b50816) (w 0xfbc34a82011079 0x1a2c31e891d05b6 0xec2bd87490e7e 0x34c317803913be))) (q (q (w 0xad445f840b0066 0x231401886030a46 0x22f42848037001e 0x6446183b30042) (w 0x5444d801d1176 0x2c03e823d000e 0x6ac41e40338052 0xee00a80330052)) (q (w 0xec3488639195d 0x18f448e82db07de 0x102c3a4873f0cba 0x231429182b5117e) (w 0x22f42848037001e 0x6446183b30042 0x5444d801d1176 0x2c03e823d000e)))) (q (q (q (w 0x336201dc0330052 0x102c02380b30f22 0x29c0f1403d847a 0x102c01e8caf179a) (w 0xfe11e8509006e 0xa1c07281a50929 0xdc291840b007e 0x32ba01fc23d0a12)) (q (w 0x1da41f78531007a 0xfc350863d0e52 0x8f428480370a46 0x13241c28c8a807b) (w 0x247438a83ef0a62 0xf435486af1206 0xec2bd85830852 0x14241d988bf0066))) (q (q (w 0x3c4628523056a 0x230c0148021117a 0x7445d807d0032 0x1c00a889b0016) (w 0x1b2019c0310c06 0x1d5c017822901a6 0x22fc11e8033107a 0x3c4628523056a)) (q (w 0x230c0148021117a 0x7445d807d0032 0x1c00a889b0016 0x1a2c10e85668067) (w 0x13a4141872d059e 0x20f460a80630eae 0x5440ac87ed0576 0x148c284807d0b76)))))) (q (q (q (q (q (w 0x230c01985990062 0x22f400788c50032 0x2c00e88bb0042 0xc600a80071136) (w 0x18a43b58cd9130d 0x2cc00b80a7050e 0x102c0c980470eae 0x148c28485bb047a)) (q (w 0xcc2cc8031107a 0x230c1d98523056a 0x22ec01088bd0032 0x226c46288bf003a) (w 0x2c014807d002a 0x7a00ac007001e 0x2f1c11e80110216 0x1c3a00bc0df0b8e))) (q (q (w 0x114417289e90492 0x210c00b40198a12 0x142400a807d0052 0x5e00580190766) (w 0x194c3b583fb1999 0x20dc38f8379050e 0x1d5c05981ef0c76 0x102c1d9801700c6)) (q (w 0x148c2dd80df0b8e 0x8f400a80110a12 0x5e005807d0052 0xa1c3b5813b0ca9) (w 0x7bc38f80f9051a 0x102c03181930eae 0x4428485bb01be 0xc9c1494019847a)))) (q (q (q (w 0x19ec1e286a90072 0x3d4029829d0c5e 0x1424291840b01f2 0xc5a00ec23d0022) (w 0x1d6417285a10b9a 0x25c448e829305b6 0x148c20586550ca6 0x29c00e401f8a12)) (q (w 0x37c2e3801f01ea 0x81c657401d8032 0x3d4329891304c2 0x8f400080a7122e) (w 0x14d41d2813c8003 0xc2c63680370626 0xb4c1038ca1179a 0x244c4868c5704c2))) (q (q (w 0x19543298903123a 0x16ec06f85c70816 0x8f400885090a46 0x240c557401f8032) (w 0x19ec1e286a90072 0x14c125829d0c5e 0x400f80f901ea 0x210c00e828d050e)) (q (w 0x142400880170032 0x37c2e3823d0816 0x16ec014800b002a 0xdca000c52300fa) (w 0x1d44432865b08a2 0x98439686a90d5e 0x15c38f876b01ba 0x37c2e3823d0816))))) (q (q (q (q (w 0xa1c67a81930b76 0x142c3ab8899051a 0x4450883905a2 0x2c014807d0a46) (w 0x322000c015000e 0x74454886d7072a 0x1404e81d5048e 0x1c61a800d001e)) (q (w 0x4626f801507f2 0x274c3c3817315f1 0x11413086af0cb6 0x27400d80110352) (w 0x1f3461a80050086 0x107444e80031766 0x1f411e82d11132 0x37c2e383f9001e))) (q (q (w 0x15d4014800b002a 0x4003889f09be 0xb3200bc0071072 0x3e407a89e908a2) (w 0x984357865b0e2a 0x20ec5d980110352 0x2f1c09b88411086 0x171c03e823d0816)) (q (w 0x42ba802901be 0x660058015002e 0x107441d80b90b01 0x2104421883f09be) (w 0x171c03e823d0816 0xa4005801501be 0x3d453a84948037 0x16ec00c801a803b)))) (q (q (q (w 0x10aa00cc00100fa 0x12a41ed862d0272 0x199425c8191018a 0x102c34886950f22) (w 0x9840d58c57121a 0x8f406f85c71226 0xf4c20e88b08037 0x8f42f08ccd1196)) (q (w 0xa400a85c700fa 0x174c2438458803f 0x18bc318870509ba 0x17b429480a70c52) (w 0x19341f7801d0322 0x6c1438c970b9e 0x14ac24f80ab003e 0x247448987430e32))) (q (q (w 0x194c32c865d12e2 0x18c28780f90caa 0x102c00080170032 0x5406f85c7047a) (w 0x16ec2ba80290016 0xc24628400180fa 0xbd419883d91106 0x188c26e86bf1052)) (q (w 0x17b429480a70c5e 0x19341f784950322 0x6c1438c970b9e 0x244c53c849f0156) (w 0x194c32c8971123a 0x171c11e840b0caa 0x5e28780630b76 0x1842c1835b05e9))))))) (q (q (q (q (q (q (w 0xedc2878a790e86 0x14a422c4019844e 0x643b283ef0bda 0x173c14385bb02ce) (w 0x1144294893c8033 0xecc07085510db6 0x1afc41483d90032 0x19cc39a870509ba)) (q (w 0xa74314862f0c46 0x315c05582a9054e 0x171c11e840b1226 0x75c28780630b76) (w 0x270405a80a701be 0x662e781cd002e 0x110c441868d13e1 0x13745f9401f81c2))) (q (q (w 0xf64212862f080a 0x1c0c19884590616 0x722010c5ed0d7e 0xc2c0d68b230af2) (w 0x14a400f80210c46 0x1a0436583ef0bda 0xa1c2e780190eba 0x16ec2e3823d0816)) (q (w 0x37c0eb850f00c6 0x5c4e080b5014e 0x18a418583308033 0x1b2c0e48cd90d82) (w 0x102c00d876b0d02 0x322200fc50f00c6 0x8940c6849f1346 0x85c29540218a1e)))) (q (q (q (w 0x29c00f40318162 0x644e080b503ae 0xc401085bb002e 0x5e11e80df00c6) (w 0xecc01584bf1279 0x1f42dd80150016 0x62c25c40198002 0x1cc458808f0172)) (q (w 0x137c00c88cb083a 0x144428b851311aa 0x2c014850f002e 0x541fc8007001e) (w 0x403e85bb0aea 0x25dc4d68142802f 0xaa43b886f70886 0x1d7438684c30c0e))) (q (q (w 0x122c0c182ad019e 0x16ec20585cb1556 0xae404840198766 0x10c03d85f90092) (w 0x20ec3f087810022 0x4c0118ce90f86 0x137c5d985530032 0x54400483f9000e)) (q (w 0x12f42ba80171086 0xa403e813702be 0x40b18159002a 0x6600b88410016) (w 0x340a00fc0171081 0x16ac1468287055a 0xf4c41a80930c9e 0x171c11e840b0172))))) (q (q (q (q (w 0x343c2e585bb01be 0x2c00a802900fa 0xdbc4d5403389be 0x34ec06683a708da) (w 0x20fc0068005083a 0x4c0da80230ada 0xa403e823d0066 0x241fc8007001e)) (q (w 0x6400f84df002a 0x5442ba80171086 0xa3418b40178002 0x24c3738455088e) (w 0x2e41e98a9f052e 0xa425e8d510816 0x5c00a807d0016 0x9c51340199086))) (q (q (w 0x20fc1d9802b097e 0x2c03e88430032 0x148c000801507f2 0x41200cc0170a12) (w 0x34c4013848108a2 0x50406087e10026 0x102c1d9815902c6 0x16ec01480df0b8e)) (q (w 0x2c00a800100fa 0x642d680170a46 0x20d4395401f9086 0x9441d84e70172) (w 0x7c41f841d1086 0x37c2e380070816 0x16ec014800b002a 0x5c284852300fa)))) (q (q (q (w 0x2c0a00cc01909b6 0x1cfc3b285e108b2 0xd1458989030e52 0x18a43b587050686) (w 0xc414381ad014e 0xbc0108057009a 0x18c2b481930eae 0x102c00b85090032)) (q (w 0x5406f85c7047a 0x16ec2ba80290016 0x3fa00bc00100fa 0x6ac3b582b10916) (w 0x1aa437a8c5704c2 0x37c2e3823d0816 0x20c2d2832a8033 0x1d4427480a7097e))) (q (q (w 0x644818b1b10ca 0x15c20e889d02b2 0x22842dd80df047a 0x2c00a82d11132) (w 0xa1c14681930052 0x142c3ab800700fa 0x5c03e80010a46 0x27415c8af88033)) (q (w 0x14021807b0092 0x1fa43c38c350022 0x5640b18bb30f9a 0x137c20e889d02be) (w 0xb4444c8019113e 0x3c005802900fa 0x2400a83f9000e 0x5c00081510aea)))))) (q (q (q (q (w 0x600380171072 0x1fac14781530039 0x7ba002c17b0f9e 0x3413b4009805e) (w 0x33a403b8589013a 0x98411d86ac801b 0x8f403180110352 0xa406f85c700fa)) (q (w 0x1c453800b0aea 0x2ecc00a83f90d0a 0x211c00780010aca 0x24c2008c00f0002) (w 0x3941698cd904ca 0x1a0434d87230ace 0xffc06140178b8e 0x5c486893b014a))) (q (q (w 0x28401781ad0c52 0x102c009848b106e 0x15c1d988e30b8e 0x29c284806301c2) (w 0x5406f8847009a 0x229c2b2801111b6 0x8f400780070002 0x5e005807d0052)) (q (w 0xb94366890309dd 0x18a436d82d90a4a 0x244c48680ab014a 0x3841d985c70816) (w 0x2c1c18040198a12 0x159c072821d0506 0x6432986810d36 0xd3c05387db002e)))) (q (q (w 0x18c02680570326 0x4446d85bf108e 0x42b288a711c6 0x1c007807d047a) (w 0xa4005801501be 0x211c2be80f28003 0x157c1fe82a50576 0x2c2b280150052)) (w 0x44758007114e 0x11801e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,113),(1,8389402653),(2,4300262072179287339365259423195158),(3,201),(4,2393574419183758345369718553255958),(5,24),(6,5172638443255343541758655729410248),(7,253),(8,2089084),(9,2080894),(10,86),(13,4605261792128860688716603029852557289625714713),(20,54),(22,5152328795645801955661518305034400),(23,2393574419183758345369718553321497),(24,37780887443024900887068680),(32,21103644608690191010825628886476464148),(38,250085952787434856848308748308),(43,30527332525343722908598277),(53,20771337619650504671431755893536186393),(58,527424421231330254857652379796),(60,38388006895662307666550809),(62,52),(63,4543789637312044228497149411106841),(64,8338892201599882748047),(82,12618104424505784590358),(84,1135039609061105761),(87,164643002063448911374425880595880630726846569729302553),(91,2150173128771892709854917366718489),(103,14093884498193632993367),(113,3456875508420666293881537633147545287926104068),(114,11363649245956488470569),(115,3813588059840100953665745122611838131057639428),(139,917576),(147,4685864846376405737503),(155,37782510923167361879416857),(163,1148550411500306632),(189,116558701731861),(191,76776087722471077386100891),(193,38388006895679900456771609),(195,17114734818),(209,38091780385588968790168711301945731456472478818310),(211,15168225431),(219,9298244506016820773021),(244,93091568245876895357747245),(253,138554371768461),(276,2535563662182935433296210846433284),(294,132506520510561),(299,67798375979971741878909431214751973442),(307,16175112369),(308,8892402626148500684960),(384,5679698671254388260722213331869718),(402,4685864854622742921247),(430,15238028470082760794137),(431,14362935459),(435,7010555477212431384733),(452,17114734782),(470,2089123),(482,767611684758356772547232710662),(500,1842030525603495980),(510,140203907334241),(513,1540282755446259734),(517,67),(557,69824827285535),(591,11363757328498919055401),(596,983027758704023976658423955460),(661,11363757328498918924313),(690,16912449632),(691,89464237222577361335427080),(725,129359564235807841105625138),(771,940940819941250617650820399181),(780,140204511731934),(788,1787965337157812228),(794,66196547783641049131622548),(795,28412966809694825110355993),(804,1769972931565568044),(813,3514649),(814,3547417),(834,138552828133500),(835,3481897),(840,1783483730447679532),(856,3547447),(880,126035018231867610875183154),(882,130568490055422470280331314),(901,1135026966690889852),(957,88521356574736),(968,4427119891651573693960647503465179189317148693),(992,15973761198),(1042,11437553313092724842521),(1050,583944150102290214421471279212986682753044),(1126,1008926177124515936),(1148,12618104422856248696854),(1157,11363577188362450542617),(1158,3383639),(1161,3383607),(1162,2547993),(1187,105014904504479),(1203,3416405),(1208,3416373),(1220,3514709),(1248,84628017435285879810891796),(1257,10330613552982870114321),(1269,3514711),(1270,2810167),(1293,11678310534),(1326,132507124736176),(1352,15369552038),(1356,103915527094429),(1359,12544240880419607224340),(1365,15237582615368918556697),(1379,1148550412103983266),(1381,6494006103054195196039),(1382,841834288699143239014478413833),(1432,140203907399846),(1439,72845418376549429549342860),(1443,1085471976418697361),(1452,140203907596385),(1470,15168225414),(1486,140203907227810),(1488,8265145769249180598430),(1492,15839568036),(1497,15973785697),(1513,8855432568010047725680),(1528,140202632405182),(1539,15369535652),(1579,11437373172956055117849),(1590,12617964804669790674951),(1593,257522055762161382530610438152),(1594,15237433991081509568537),(1595,103367843486942513972305945),(1623,32038674249289998237229062),(1636,88517128732700),(1654,124809201172684),(1682,132506319184038),(1695,8781614062669124649094),(1704,15100182568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1562888 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1fdc18089151049 0x18d42b0870a802f 0xc1c0db83510a0a 0x31dc26f81a901ce) (w 0x24341ae8c75014a 0x20ac06f85c70816 0x122c1fc868511c6 0x2cfc385401982d6)) (q (w 0x18d44a3807500e2 0x8e40548a99168e 0x6432989d30f26 0x2c43ed801702d6) (w 0x211c02080a3016a 0x1a1447580110026 0x159441588a711c6 0xfe4003800f00fa))) (q (q (w 0xa4005801501be 0x159c3c740118002 0x2d1c167821d04ce 0x6dc1268a98802f) (w 0x18c007807d002e 0x1c1af8001022e 0x5e00a83f90016 0x1a443c889ed0951)) (q (w 0x2d406f85c70816 0x237c00b87d68033 0x408b89c10032 0x1f44e980110006) (w 0x2c014801501be 0x1a6c4e9849f0ef6 0x1f411e86530d02 0x54001802901be)))) (q (q (q (w 0x122c55580110016 0x60c15682a9054a 0xa40058011002a 0x12a44f683c4802f) (w 0x37c2e3805900a6 0x154c1bb8d3e803b 0x18dc06782570352 0x27ac01a830b0eea)) (q (w 0xfa434884a90c52 0x37c2e383f90816 0x181c0c182ad0552 0x1c3424585cb0eba) (w 0x2d405385bb1556 0xa340f485ea803f 0x7407b40218b76 0x194c24580df003e))) (q (q (w 0x84324867b0d22 0x172c555875d0d36 0x60c15482ad047a 0x5c08b8843003b) (w 0x1c005802900fa 0x5e0088001002a 0x262407b8acd080d 0x1b842d5865d0dea)) (q (w 0x22c405c83d30dca 0x8f428a88cb083a 0x16ec01480df0b8e 0x2c00a807d0022) (w 0xab41468cae803f 0x315c130890b0552 0x354441a86af0d46 0x102c4e080f700a6))))) (q (q (q (q (w 0xa406f85c7047a 0x2c00a807d0b76 0x442e58017003e 0x2e40318d508047) (w 0xb3a012c07d0016 0x1a6c10e891301c6 0x6dc28680e518e6 0xb2013c40b115e)) (q (w 0x541fc800709be 0x8a4017402b883a 0x20ec01588af004e 0x5ec0b6802501f2) (w 0x8c05c80a7016a 0x37c2e3800f00fa 0x5c00f800b0052 0xd7c00880130b96))) (q (q (w 0x107400a83f9000e 0x16ec24f801a8047 0x68a00dc23d0a56 0x2a7c47c8c6d0932) (w 0x6c41d80b907a6 0x244c4868c570552 0x1954329897112ce 0x171c03e841d0046)) (q (w 0x7c005802901be 0x4400985cb002e 0x2dc41f401b802a 0x1f4014800b002a) (w 0x8e00885cb003e 0xb3c0a580811531 0x14ec1f8894702fe 0x301c26f82671752)))) (q (q (q (w 0x93c072818b1192 0x16ec0078029047a 0x1c1af807d0022 0x5c41f801507f2) (w 0x15843e040258026 0x251c03a82b7119a 0x232410e84df059e 0x8a431a802f0386)) (q (w 0x20fc03182830496 0x9e05a80a70146 0x69c5be80450289 0xc1c0bf89471522) (w 0x137c20183f10a76 0x23242408c071752 0x93c07280250316 0x27ac07b80f9004e))) (q (q (w 0x1abc4b886870cb6 0x171c00786a90d5a 0xfe4003835f0b76 0x33243e98023115a) (w 0x37c41f80630062 0x172c00f801b047a 0x2c03e80150022 0x4c00b81350052)) (q (w 0x99c69283668047 0x874639402589be 0x15c16780a70452 0x23240db850d009a) (w 0x98415281a9004a 0x1f4c664802318ae 0x6c41f80630062 0x171c007807d047a)))))) (q (q (q (q (q (w 0x2c09a802901be 0x4c2e58017003e 0xfe4003835f0022 0x107445a401b802a) (w 0x2c014807d016e 0x442e5801f002a 0x6c4228001119e 0x45c00980170002)) (q (w 0xc9444c40178002 0x2441d401b8fd2 0x9a428288af0352 0xc1c3bb86130aa6) (w 0x126c09381750d62 0x1fac0028825055e 0x172c06f85c707f2 0x107411e80070036))) (q (q (w 0x540088013002e 0x16014800b00fa 0x1405b83250fc1 0x12f420e801b003e) (w 0x2c00a8007047a 0x4c2e5807d0052 0x102002c0170022 0x1a6c00e80210032)) (q (w 0x1fcc15482ad0eba 0x122c03c81831556 0x1f403f85cb047a 0x541fc80070016) (w 0x4400980010052 0x408b8005002e 0x1422d87f4800b 0x4c00080150052)))) (q (q (q (w 0x12dc5f84005802e 0x1fd405782bb17a6 0xc3ec88df00d6 0x4dc45a8005108a) (w 0x54005802900fa 0x2eca004c0010022 0x2446c84df001a 0xfe4003800f116a)) (q (w 0xa403e81370002 0x54002800b0022 0x1f5c05787d48013 0x2e8421b812f0f86) (w 0x162c1c68ced03f6 0xb0c163858d14ba 0xff42118ac70576 0x51c0c3855f16b2))) (q (q (w 0x12f400181370012 0x1c007802900fa 0xeb4008800107f2 0xe0058015000a) (w 0xe341e781fb1595 0x163452e858b099e 0x84450d8b9d058e 0x27ac20183071662)) (q (w 0xa942408c570d5e 0x157c2d683890c32 0x3c03e8147030e 0xa406f83f9000e) (w 0x2c00a8005075a 0x22d405b8844800b 0x1446f88cf083a 0xa400580150006))))) (w 0x408b807d0002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h64 h96 h115 h116 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have good : Claims4 f s1562888 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3984 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1130 21),(R Z2191 u44 44),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z343,Z4083,Z343,Z343⟩,Z1496,Z2382,Z3508⟩,⟨(R Z639 u5 5),Z1761,(R (R (R u115 Z2642 115) u116 116) u123 123),Z3739⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1970 37),(R Z2884 u64 64),(R Z3900 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4007,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1189,(R u124 (R u108 Z2266 108) 124),(R Z3263 u123 123)⟩,⟨⟨(R u65 Z450 65),Z4108,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1542 96),Z2411,Z3568⟩,⟨Z694,Z1822,Z2753,Z3774⟩,⟨(R (R Z930 u84 84) u90 90),Z2011,(R u57 Z2924 57),(R (R Z3923 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4026 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1245 57),Z2330,Z3351⟩,⟨⟨Z480,Z4128,Z480,Z480⟩,(R Z1605 u91 91),Z2444,Z3635⟩,⟨Z753,(R u37 Z1875 37),Z2796,Z3828⟩,⟨Z1001,Z2051,(R u57 Z2956 57),Z3942⟩⟩,⟨⟨⟨Z160,(R Z4049 u90 90),Z160,Z160⟩,(R Z1365 u28 28),Z2361,Z3445⟩,⟨⟨Z528,Z4155,Z528,Z528⟩,Z1712,Z2541,Z3670⟩,⟨Z792,(R u37 Z1915 37),(R u115 Z2838 115),Z3875⟩,⟨(R u21 Z1077 21),Z2112,Z3155,(R Z3963 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3992,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1142 21),(R Z2195 u44 44),(R Z3232 u64 64)⟩,⟨⟨Z400,Z4087,Z400,Z400⟩,Z1510,Z2387,Z3514⟩,⟨Z645,Z1770,Z2659,Z3752⟩,⟨(R u85 (R u65 Z875 65) 85),Z1983,(R (R Z2906 u116 116) u128 128),Z3907⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4013,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1203 u32 32),(R u37 Z2287 37),Z3321⟩,⟨⟨Z463,Z4113,Z463,Z463⟩,Z1566,Z2418,Z3574⟩,⟨Z718,Z1837,Z2767,Z3780⟩,⟨Z936,Z2020,(R u57 Z2928 57),(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4033 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1294,Z2336,Z3410⟩,⟨⟨Z503,Z4133,Z503,Z503⟩,(R u96 (R u92 Z1643 92) 96),(R (R Z2460 u44 44) u64 64),Z3651⟩,⟨Z773,(R u101 Z1889 101),Z2800,Z3832⟩,⟨(R Z1014 u28 28),Z2055,Z3105,Z3947⟩⟩,⟨⟨⟨Z180,(R Z4054 u91 91),Z180,Z180⟩,(R u21 Z1455 21),Z2368,Z3456⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4161,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,Z1727,Z2563,Z3708⟩,⟨Z805,(R u101 Z1934 101),Z2842,Z3879⟩,⟨(R u21 Z1083 21),(R Z2139 u44 44),(R Z3179 u64 64),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3996,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1166 85),(R u108 Z2201 108),(R Z3236 u64 64)⟩,⟨⟨Z404,Z4099,Z404,Z404⟩,Z1520,Z2391,Z3521⟩,⟨(R Z670 u69 69),(R u115 Z1797 115),(R u37 (R u21 Z2710 21) 37),Z3760⟩,⟨Z897,(R u101 Z1988 101),(R u57 Z2915 57),Z3914⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4017 u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1218,(R u101 Z2304 101),Z3327⟩,⟨⟨Z471,Z4118,Z471,Z471⟩,(R Z1577 u32 32),Z2425,Z3579⟩,⟨Z722,(R Z1843 u44 44),Z2771,Z3813⟩,⟨(R Z962 u51 51),Z2026,(R u121 Z2942 121),(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z149,(R Z4038 u90 90),Z149,Z149⟩,(R Z1311 u28 28),Z2343,Z3424⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,(R u37 (R u1 Z1666 1) 37),(R u108 Z2468 108),Z3656⟩,⟨Z777,Z1905,Z2804,Z3840⟩,⟨(R u85 Z1060 85),Z2064,(R u57 Z3117 57),Z3951⟩⟩,⟨⟨⟨Z287,(R Z4059 u91 91),Z287,Z287⟩,Z1470,Z2372,Z3467⟩,⟨Z576,Z1734,Z2586,Z3715⟩,⟨(R u96 Z813 96),(R u101 Z1939 101),Z2852,Z3883⟩,⟨(R u85 Z1106 85),(R u108 Z2145 108),Z3183,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4000,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1170 85),(R u124 (R u108 Z2255 108) 124),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4103,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1530 96),Z2399,Z3545⟩,⟨Z677,(R u115 Z1811 115),(R u101 (R u85 Z2736 85) 101),Z3764⟩,⟨Z903,(R u101 Z1998 101),(R u57 Z2920 57),(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4022 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1228 96),(R u101 Z2320 101),Z3335⟩,⟨⟨Z475,Z4123,Z475,Z475⟩,(R u96 Z1588 96),Z2429,Z3610⟩,⟨Z740,(R u108 Z1853 108),Z2791,Z3823⟩,⟨Z992,Z2031,(R u57 Z2952 57),(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z156,(R Z4042 u90 90),Z156,Z156⟩,Z1358,Z2351,Z3436⟩,⟨⟨Z519,Z4144,Z519,Z519⟩,(R u101 (R u65 Z1692 65) 101),(R Z2485 u128 128),Z3663⟩,⟨Z784,(R u37 Z1910 37),Z2826,Z3866⟩,⟨(R u85 Z1066 85),(R u57 Z2076 57),(R u121 Z3138 121),Z3957⟩⟩,⟨⟨⟨Z300,Z4079,Z300,Z300⟩,(R u85 Z1484 85),Z2376,Z3491⟩,⟨(R (R Z590 u28 28) u44 44),Z1752,(R (R Z2593 u116 116) u122 122),Z3721⟩,⟨Z830,(R u37 Z1959 37),Z2875,(R Z3895 u76 76)⟩,⟨(R u85 Z1111 85),Z2170,(R (R Z3205 u122 122) u128 128),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3985 u91 91),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1131 21),(R Z2192 u44 44),Z3211⟩,⟨⟨Z346,Z4084,Z346,Z346⟩,Z1500,Z2383,Z3509⟩,⟨(R Z640 u5 5),Z1762,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3742⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1971 37),(R Z2885 u64 64),(R Z3901 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1194,(R u108 (R Z2271 u76 76) 108),Z3317⟩,⟨⟨Z459,Z4109,Z459,Z459⟩,Z1546,Z2412,Z3569⟩,⟨Z696,Z1825,Z2764,Z3775⟩,⟨(R (R Z931 u84 84) u90 90),Z2016,(R u57 Z2925 57),(R (R Z3924 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4028 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1248 57),Z2332,Z3375⟩,⟨⟨Z481,Z4129,Z481,Z481⟩,(R u96 (R u92 Z1633 92) 96),(R (R Z2456 u44 44) u64 64),Z3641⟩,⟨Z764,(R u37 Z1876 37),Z2797,Z3829⟩,⟨(R Z1010 u28 28),Z2052,(R u57 Z3011 57),(R Z3943 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4051 u91 91),Z161,Z161⟩,(R Z1366 u28 28),Z2362,Z3446⟩,⟨⟨Z531,Z4158,Z531,Z531⟩,Z1723,Z2551,Z3672⟩,⟨Z795,Z1931,(R u115 Z2839 115),Z3876⟩,⟨(R u21 Z1078 21),Z2117,Z3158,(R Z3964 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3993,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1144 21),Z2196,(R Z3233 u64 64)⟩,⟨⟨Z401,Z4088,Z401,Z401⟩,Z1517,Z2388,Z3515⟩,⟨Z647,Z1774,Z2660,Z3756⟩,⟨Z883,(R u101 Z1985 101),(R (R Z2907 u116 116) u128 128),Z3908⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4014,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1206 u32 32),(R u37 Z2291 37),Z3322⟩,⟨⟨Z465,Z4114,Z465,Z465⟩,Z1570,Z2420,Z3575⟩,⟨Z719,(R Z1839 u44 44),Z2768,Z3782⟩,⟨Z941,Z2022,(R u57 Z2929 57),(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4034 u90 90) u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1305,Z2340,Z3412⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4135,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,(R u96 (R u92 Z1644 92) 96),(R (R Z2461 u44 44) u64 64),Z3652⟩,⟨Z774,(R u101 Z1891 101),Z2801,Z3833⟩,⟨(R Z1015 u28 28),Z2056,(R u57 Z3106 57),Z3948⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4055 u91 91),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u21 Z1456 21),Z2369,Z3462⟩,⟨⟨Z566,Z4163,Z566,Z566⟩,Z1728,Z2565,Z3710⟩,⟨(R u96 Z806 96),(R u101 Z1936 101),(R u115 Z2849 115),Z3880⟩,⟨(R u21 Z1085 21),(R Z2140 u44 44),(R Z3180 u64 64),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1167 85),(R u108 Z2205 108),Z3237⟩,⟨⟨Z405,Z4100,Z405,Z405⟩,(R Z1521 u32 32),Z2392,Z3522⟩,⟨Z671,(R u115 Z1799 115),(R u37 (R u21 Z2716 21) 37),Z3761⟩,⟨Z898,(R u101 Z1995 101),(R u57 Z2917 57),Z3916⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4018 u84 84) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1222 96),(R u101 Z2307 101),Z3328⟩,⟨⟨Z472,Z4119,Z472,Z472⟩,(R u96 Z1582 96),Z2426,Z3593⟩,⟨Z723,(R Z1844 u44 44),Z2776,Z3816⟩,⟨(R u115 Z981 115),Z2028,(R u121 Z2943 121),(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z150,(R Z4039 u90 90),Z150,Z150⟩,(R Z1312 u28 28),Z2345,Z3432⟩,⟨⟨Z515,Z4140,Z515,Z515⟩,(R u37 (R u1 Z1672 1) 37),(R u108 Z2472 108),Z3658⟩,⟨Z778,(R u37 Z1906 37),Z2806,Z3841⟩,⟨(R u85 Z1061 85),(R u57 Z2067 57),(R u57 Z3118 57),Z3952⟩⟩,⟨⟨⟨Z288,(R Z4061 u91 91),Z288,Z288⟩,(R u85 Z1475 85),Z2373,Z3470⟩,⟨(R Z586 u28 28),Z1735,(R (R Z2588 u116 116) u122 122),Z3716⟩,⟨(R u96 Z817 96),(R u101 Z1941 101),Z2856,Z3884⟩,⟨(R u85 Z1107 85),(R u108 Z2154 108),(R Z3184 u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4001,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1171 85),(R u124 (R u108 Z2257 108) 124),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z429,Z4104,Z429,Z429⟩,Z1536,Z2401,Z3563⟩,⟨Z683,Z1813,(R u101 (R u85 Z2742 85) 101),Z3767⟩,⟨Z906,(R u101 Z1999 101),(R u57 Z2921 57),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4023 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1231 u84 84),(R u101 Z2322 101),Z3337⟩,⟨⟨Z476,Z4124,Z476,Z476⟩,(R u96 Z1589 96),Z2430,Z3613⟩,⟨Z743,(R u108 Z1855 108),Z2792,Z3825⟩,⟨Z993,Z2043,(R u57 Z2953 57),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z157,(R Z4044 u90 90),Z157,Z157⟩,(R Z1362 u28 28),Z2354,Z3437⟩,⟨⟨Z520,Z4146,Z520,Z520⟩,(R u101 (R u65 Z1698 65) 101),Z2488,Z3665⟩,⟨Z786,(R u37 Z1911 37),(R Z2829 u51 51),Z3868⟩,⟨(R u85 Z1068 85),(R u57 Z2080 57),(R u121 Z3143 121),Z3959⟩⟩,⟨⟨⟨Z331,Z4080,Z331,Z331⟩,(R u85 Z1487 85),Z2377,Z3500⟩,⟨(R (R Z591 u28 28) u44 44),Z1755,(R u115 Z2636 115),Z3722⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1960 37),(R Z2880 u64 64),Z3896⟩,⟨(R u85 Z1112 85),Z2181,(R (R Z3206 u122 122) u128 128),(R Z3981 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3986 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1133 21),(R Z2193 u44 44),Z3227⟩,⟨⟨(R Z349 u69 69),Z4085,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1506,Z2385,Z3510⟩,⟨(R Z642 u5 5),Z1763,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3745⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1972 37),Z2888,(R Z3902 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4009,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1195,(R u37 Z2278 37),Z3318⟩,⟨⟨Z460,Z4110,Z460,Z460⟩,Z1553,Z2416,Z3570⟩,⟨Z697,Z1828,Z2765,Z3776⟩,⟨(R Z932 u84 84),Z2017,(R u57 Z2926 57),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4030 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1251 57),Z2333,Z3401⟩,⟨⟨Z484,Z4131,Z484,Z484⟩,(R u96 (R u92 Z1637 92) 96),(R Z2457 u44 44),Z3644⟩,⟨Z771,(R u37 Z1885 37),Z2798,Z3830⟩,⟨(R Z1011 u28 28),Z2053,(R u57 Z3012 57),(R Z3944 u90 90)⟩⟩,⟨⟨⟨Z163,(R Z4052 u91 91),Z163,Z163⟩,(R u21 Z1449 21),Z2365,Z3447⟩,⟨⟨Z532,Z4159,Z532,Z532⟩,Z1724,Z2557,Z3680⟩,⟨(R Z798 u32 32),(R u101 Z1932 101),Z2840,Z3877⟩,⟨(R u21 Z1080 21),Z2135,Z3167,(R Z3965 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3994,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1156 85),(R u108 Z2197 108),(R Z3234 u64 64)⟩,⟨⟨Z402,Z4095,Z402,Z402⟩,Z1518,Z2389,Z3517⟩,⟨Z648,(R Z1788 u51 51),Z2663,Z3758⟩,⟨Z894,(R u101 Z1986 101),(R (R Z2910 u116 116) u128 128),Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4015,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1216 96),(R u37 Z2296 37),Z3323⟩,⟨⟨Z469,Z4115,Z469,Z469⟩,Z1571,Z2421,Z3577⟩,⟨Z720,(R Z1840 u44 44),Z2769,Z3783⟩,⟨Z944,Z2023,(R u121 Z2939 121),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4036 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1309 u28 28),Z2341,Z3415⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4136,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R u96 (R u92 Z1649 92) 96),(R u108 Z2462 108),Z3653⟩,⟨Z775,(R u101 Z1892 101),Z2802,Z3835⟩,⟨(R u21 Z1050 21),Z2058,(R u57 Z3111 57),Z3949⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4056 u91 91),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1461 21),Z2370,Z3463⟩,⟨⟨Z567,Z4164,Z567,Z567⟩,Z1729,Z2566,Z3712⟩,⟨Z807,(R u101 Z1937 101),(R u115 Z2850 115),Z3881⟩,⟨(R u21 Z1086 21),(R Z2141 u44 44),(R Z3181 u64 64),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1168 85),(R Z2222 u123 123),Z3251⟩,⟨⟨Z406,Z4101,Z406,Z406⟩,(R Z1524 u32 32),Z2394,Z3524⟩,⟨Z672,(R u115 Z1808 115),(R u37 (R u21 Z2719 21) 37),Z3762⟩,⟨Z899,(R u101 Z1996 101),(R u57 Z2918 57),Z3917⟩⟩,⟨⟨⟨Z88,(R Z4020 u84 84),Z88,Z88⟩,(R u96 Z1223 96),(R u101 Z2313 101),Z3331⟩,⟨⟨Z473,Z4120,Z473,Z473⟩,(R u96 Z1583 96),Z2427,Z3598⟩,⟨Z724,(R u108 Z1846 108),Z2778,Z3820⟩,⟨(R (R Z983 u84 84) u91 91),Z2029,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z151,(R Z4040 u90 90),Z151,Z151⟩,(R Z1314 u28 28),Z2346,Z3433⟩,⟨⟨Z516,Z4142,Z516,Z516⟩,(R u37 (R u1 Z1677 1) 37),(R u108 Z2474 108),Z3660⟩,⟨Z781,(R u37 Z1907 37),Z2814,Z3854⟩,⟨(R u85 Z1062 85),(R u57 Z2070 57),(R u121 Z3132 121),Z3953⟩⟩,⟨⟨⟨Z293,(R Z4063 u91 91),Z293,Z293⟩,(R u85 Z1478 85),Z2374,Z3471⟩,⟨(R (R Z588 u28 28) u44 44),Z1737,(R (R Z2589 u116 116) u122 122),Z3718⟩,⟨(R u96 Z819 96),Z1957,Z2859,Z3885⟩,⟨(R u85 Z1108 85),(R u108 Z2158 108),Z3192,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,(R u124 (R u108 Z2261 108) 124),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4105,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1540 96),Z2406,Z3564⟩,⟨Z684,Z1818,(R u101 (R u85 Z2745 85) 101),Z3769⟩,⟨Z908,(R u101 Z2000 101),(R u57 Z2922 57),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4024 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1239 57),Z2325,Z3339⟩,⟨⟨Z478,Z4125,Z478,Z478⟩,Z1595,Z2435,Z3620⟩,⟨Z747,(R u108 Z1859 108),Z2793,Z3826⟩,⟨Z995,Z2046,(R u57 Z2954 57),Z3940⟩⟩,⟨⟨⟨Z158,(R Z4046 u90 90),Z158,Z158⟩,(R Z1363 u28 28),Z2358,Z3439⟩,⟨⟨Z521,Z4147,Z521,Z521⟩,(R u101 (R u65 Z1703 65) 101),(R Z2511 u51 51),Z3666⟩,⟨Z788,(R u37 Z1912 37),(R Z2832 u51 51),Z3873⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2096 121),(R u121 Z3144 121),Z3960⟩⟩,⟨⟨⟨Z334,Z4081,Z334,Z334⟩,(R u85 Z1490 85),Z2378,Z3501⟩,⟨Z618,Z1758,(R u115 Z2639 115),Z3724⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1961 37),(R Z2881 u64 64),Z3897⟩,⟨Z1128,Z2187,(R (R Z3207 u122 122) u128 128),(R Z3982 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3990,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1140 21),(R Z2194 u44 44),Z3231⟩,⟨⟨(R Z352 u69 69),Z4086,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1507,Z2386,Z3512⟩,⟨(R Z644 u5 5),Z1765,(R (R u115 Z2646 115) u123 123),Z3746⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1974 37),Z2889,Z3906⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4010,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1201,(R u37 Z2281 37),Z3319⟩,⟨⟨Z462,Z4112,Z462,Z462⟩,Z1565,Z2417,Z3572⟩,⟨Z706,Z1831,Z2766,Z3778⟩,⟨(R (R Z933 u84 84) u90 90),Z2019,(R u57 Z2927 57),(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1282 u90 90) u91 91),Z2335,Z3403⟩,⟨⟨Z492,Z4132,Z492,Z492⟩,(R u96 (R u92 Z1638 92) 96),(R (R Z2458 u44 44) u64 64),Z3645⟩,⟨Z772,(R u37 (R Z1888 u5 5) 37),Z2799,Z3831⟩,⟨(R Z1013 u28 28),Z2054,(R u57 Z3015 57),(R Z3945 u91 91)⟩⟩,⟨⟨⟨Z174,(R Z4053 u91 91),Z174,Z174⟩,(R u21 Z1452 21),Z2367,Z3449⟩,⟨⟨Z533,Z4160,Z533,Z533⟩,Z1726,Z2562,Z3707⟩,⟨(R Z801 u32 32),(R u101 Z1933 101),Z2841,Z3878⟩,⟨(R u21 Z1081 21),(R Z2138 u44 44),Z3178,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3995,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1159 85),(R u108 Z2198 108),(R Z3235 u64 64)⟩,⟨⟨Z403,Z4096,Z403,Z403⟩,Z1519,Z2390,Z3519⟩,⟨Z654,(R Z1791 u51 51),Z2666,Z3759⟩,⟨Z896,(R u101 Z1987 101),(R (R Z2911 u116 116) u128 128),Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4016,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1217 96),Z2299,Z3325⟩,⟨⟨Z470,Z4116,Z470,Z470⟩,Z1572,Z2424,Z3578⟩,⟨Z721,(R Z1842 u44 44),Z2770,Z3810⟩,⟨(R Z959 u51 51),Z2025,(R u121 Z2940 121),(R Z3931 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4037 u90 90),Z141,Z141⟩,(R Z1310 u28 28),Z2342,Z3417⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4137,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R (R u96 Z1656 96) u128 128),(R u108 Z2466 108),Z3654⟩,⟨Z776,(R u101 (R Z1904 u69 69) 101),Z2803,Z3837⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2059,(R u57 Z3112 57),Z3950⟩⟩,⟨⟨⟨Z284,(R Z4057 u91 91),Z284,Z284⟩,(R u21 Z1467 21),Z2371,Z3465⟩,⟨⟨Z570,Z4167,Z570,Z570⟩,Z1732,Z2567,Z3713⟩,⟨(R u96 Z811 96),(R u101 Z1938 101),(R u115 Z2851 115),Z3882⟩,⟨(R u85 Z1103 85),(R Z2143 u44 44),(R Z3182 u64 64),Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3999,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1169 85),(R u124 (R u108 Z2252 108) 124),Z3257⟩,⟨⟨(R u1 Z408 1),Z4102,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1529 96),Z2395,Z3525⟩,⟨Z676,(R u115 Z1810 115),(R u37 (R u21 Z2720 21) 37),Z3763⟩,⟨Z901,(R u101 Z1997 101),(R u57 Z2919 57),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4021 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1224,(R u101 Z2317 101),Z3333⟩,⟨⟨Z474,Z4122,Z474,Z474⟩,(R u96 Z1587 96),Z2428,Z3602⟩,⟨Z734,(R u108 Z1849 108),Z2790,Z3821⟩,⟨Z990,Z2030,(R u57 Z2951 57),(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z155,(R Z4041 u90 90),Z155,Z155⟩,Z1353,Z2348,Z3434⟩,⟨⟨Z518,Z4143,Z518,Z518⟩,(R u37 (R u1 Z1678 1) 37),(R u108 Z2479 108),Z3661⟩,⟨Z782,(R u37 Z1908 37),Z2815,Z3861⟩,⟨(R u85 Z1065 85),(R u57 Z2074 57),(R u121 Z3137 121),Z3955⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4064 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1481 85),Z2375,Z3488⟩,⟨(R (R Z589 u28 28) u44 44),Z1750,(R (R Z2591 u116 116) u122 122),Z3719⟩,⟨(R u96 Z823 96),Z1958,Z2862,Z3886⟩,⟨(R u85 Z1109 85),(R Z2168 u122 122),Z3204,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1188,(R u124 (R u108 Z2263 108) 124),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4106,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1541 96),Z2408,Z3566⟩,⟨Z690,Z1819,(R u101 (R u85 Z2746 85) 101),Z3773⟩,⟨Z928,Z2009,(R u57 Z2923 57),(R (R Z3922 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4025 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),Z2329,Z3341⟩,⟨⟨Z479,Z4127,Z479,Z479⟩,Z1599,Z2439,Z3632⟩,⟨Z749,(R Z1867 u116 116),Z2794,Z3827⟩,⟨Z999,Z2047,(R u57 Z2955 57),Z3941⟩⟩,⟨⟨⟨Z159,(R Z4048 u90 90),Z159,Z159⟩,(R Z1364 u28 28),Z2359,Z3441⟩,⟨⟨Z522,Z4154,Z522,Z522⟩,(R u101 (R u65 Z1704 65) 101),(R u121 (R u115 Z2516 115) 121),Z3668⟩,⟨Z790,(R u37 Z1913 37),(R u115 Z2837 115),Z3874⟩,⟨Z1076,(R u121 Z2102 121),(R u121 Z3150 121),Z3961⟩⟩,⟨⟨⟨Z335,Z4082,Z335,Z335⟩,(R u85 Z1493 85),Z2381,Z3505⟩,⟨Z622,Z1760,(R (R (R u115 Z2641 115) u116 116) u123 123),Z3737⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1969 37),Z2882,Z3898⟩,⟨Z1129,Z2188,(R Z3209 u122 122),(R Z3983 u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
