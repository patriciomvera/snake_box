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
private def s1562534 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125353990062096) (lf 57349) (lf 57349)) (lf 53328528777241) (lf 1564861) (lf 62129454227497)) (node (node (lf 110510650499207) (lf 1597603) (lf 110510650499207) (lf 110510650499207)) (lf 1384489) (lf 12101532530700077006856) (lf 7852564565)) (node (node (lf 46730922074117) (lf 14362001475) (lf 46730922074117) (lf 46730922074117)) (lf 8781505959783715618958) (lf 114912858284177) (lf 3309863)) (node (lf 1261025489527685140) (lf 828762948696850582) (lf 14698569883) (lf 3539287))) (node (node (node (lf 2483200005) (lf 117657945423896) (lf 2483200005) (lf 2483200005)) (lf 303139) (lf 811075) (lf 68727060930637)) (node (node (lf 24740152582149) (lf 1335408) (lf 24740152582149) (lf 24740152582149)) (lf 828759099802173604) (lf 1794253) (lf 8389615677)) (node (node (lf 99516339626117) (lf 125357748158536) (lf 99516339626117) (lf 99516339626117)) (lf 1466419) (lf 14698569875) (lf 3375413)) (node (lf 87421711769747) (lf 12416622745) (lf 53332690034775) (lf 3424613))) (node (node (node (lf 4764803079) (lf 109961632350236) (lf 4764803079) (lf 4764803079)) (lf 55528894275589) (lf 125907840344261) (lf 131407344681134)) (node (node (lf 927837190414786694) (lf 11275206696) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094042157) (lf 1695823) (lf 3350935)) (node (node (lf 47830433718279) (lf 15772336214) (lf 47830433718279) (lf 47830433718279)) (lf 11363716799950764785700) (lf 52232641470535) (lf 3350935)) (node (lf 103914386186381) (lf 1548349) (lf 122610177982622) (lf 3359091))) (node (node (node (lf 7305658333200028598407) (lf 117658348077086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8412526040113556504708) (lf 13893181639) (lf 1007699)) (node (node (lf 14161191059) (lf 12214362166) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 16040845519) (lf 3424537)) (node (node (lf 118209782145171) (lf 1925232) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 972895731106496662) (lf 3244363)) (node (lf 87421577519247) (lf 34638576148511) (lf 107598678076771388835266596) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 9664708624) (lf 1204357) (lf 1204357)) (lf 10625756950164884652048) (lf 1548473) (lf 893035)) (node (node (lf 84122371432581) (lf 14228414548) (lf 84122371432581) (lf 84122371432581)) (lf 10920688686960707141640) (lf 119311039013061) (lf 8523800631)) (node (node (lf 86321931657363) (lf 15301640259) (lf 86321931657363) (lf 86321931657363)) (lf 62125695672361) (lf 114912656949392) (lf 3424553)) (node (lf 119307280507029) (lf 101717107974313) (lf 8389402715) (lf 3211615))) (node (node (node (lf 10000343173) (lf 15771828248) (lf 10000343173) (lf 10000343173)) (lf 1351843) (lf 1859779) (lf 110016824868412175078228012)) (node (node (lf 112710479126669) (lf 1335422) (lf 112710479126669) (lf 112710479126669)) (lf 385059) (lf 1925327) (lf 14093884496544902529086)) (node (node (lf 6641530511650192507012) (lf 13422805064) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 5704933397) (lf 3506485)) (node (lf 102815008776339) (lf 12416524441) (lf 53332690001951) (lf 3228009))) (node (node (node (lf 4764917767) (lf 125354795368476) (lf 4764917767) (lf 4764917767)) (lf 125905692598437) (lf 125908377247941) (lf 13577312605488510992432)) (node (node (lf 6493974569610265067656) (lf 12080144436) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315365933) (lf 6375989319) (lf 3514795)) (node (node (lf 47830836371463) (lf 15301640288) (lf 47830836371463) (lf 47830836371463)) (lf 11363716799950764670996) (lf 12618104422856248672326) (lf 3342661)) (node (lf 846764701413228692) (lf 68723570810909) (lf 6510338081) (lf 3252619))) (node (node (node (lf 40134925950983) (lf 10604118046) (lf 40134925950983) (lf 40134925950983)) (lf 10846892702916925472774) (lf 14430101703) (lf 679987)) (node (node (lf 12013756563) (lf 117659958689846) (lf 12013756563) (lf 12013756563)) (lf 4228243495) (lf 1712209) (lf 3293467)) (node (node (lf 118209782145159) (lf 1925246) (lf 118209782145159) (lf 118209782145159)) (lf 11437512784544503578646) (lf 14564384981) (lf 3359055)) (node (lf 7010483411371519295630) (lf 69823216672815) (lf 129757741858980) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 10939990040) (lf 1335431) (lf 1335431)) (lf 88521357598865) (lf 1515697) (lf 1941739)) (node (node (lf 110511187370117) (lf 1335392) (lf 110511187370117) (lf 110511187370117)) (lf 10920940892388331929608) (lf 972888033719779464) (lf 2056315)) (node (node (lf 117108525670547) (lf 1597552) (lf 117108525670547) (lf 117108525670547)) (lf 11879702697) (lf 5704933395) (lf 3162411)) (node (lf 6789122479188201341064) (lf 1515703) (lf 6510256157) (lf 3440993))) (node (node (node (lf 11074117765) (lf 86871887822876) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 55531042054213) (lf 130307833036972)) (node (node (lf 9961593105863934074886) (lf 13087604776) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532077) (lf 630853) (lf 3162371)) (node (node (lf 1237015) (lf 14227955796) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 119311307530389) (lf 3424567)) (node (lf 981886983952621714) (lf 12685107379) (lf 52232909938719) (lf 3342703))) (node (node (node (lf 11208302727) (lf 10470015004) (lf 11208302727) (lf 11208302727)) (lf 99517413499013) (lf 8412634141899923931268) (lf 1007733)) (node (node (lf 7674638256168252850312) (lf 117659824472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686285) (lf 100949364644900102929432590) (lf 3178761)) (node (node (lf 100615582834835) (lf 1015904) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447589) (lf 12618104422856248573974) (lf 3375433)) (node (lf 1302559) (lf 12685107381) (lf 13060772240729089523746) (lf 3375485))) (node (node (node (lf 40134925950981) (lf 11275624488) (lf 40134925950981) (lf 40134925950981)) (lf 100616656707719) (lf 1646665) (lf 2056371)) (node (node (lf 15944596496403) (lf 15772074038) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 53331750412305) (lf 3244321)) (node (lf 7896026202252887867526) (lf 101717107957927) (lf 14564368537) (lf 3473749)) (node (lf 8191210140627843072142) (lf 11732696719070832476190) (lf 15235342503) (lf 86871082516496)))) (node (node (node (node (lf 873787397950718084) (lf 10201096216) (lf 873787397950718084) (lf 873787397950718084)) (lf 10805813401) (lf 1597507) (lf 1941613)) (node (node (lf 7379382255801213173892) (lf 1925155) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 92919941079177) (lf 876635) (lf 8523833435)) (node (node (lf 117108525703317) (lf 1597566) (lf 117108525703317) (lf 117108525703317)) (lf 97318390276241) (lf 14698586323) (lf 3309867)) (node (lf 7969822190145161560200) (lf 12416622745) (lf 8389304349) (lf 3539297))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (lf 55528894308389) (lf 97926090784102505085681668) (lf 69826438094895)) (node (node (lf 113810124972175) (lf 11275075624) (lf 113810124972175) (lf 113810124972175)) (lf 1532067) (lf 15906480325) (lf 3252619)) (node (node (lf 17044108140551) (lf 14228111444) (lf 17044108140551) (lf 17044108140551)) (lf 6863008549520194945170) (lf 972894631594852500) (lf 3178813)) (node (lf 4093911069) (lf 16845889723) (lf 105785658228184424664121374) (lf 3457393))) (node (node (node (lf 13355835527) (lf 100066161770526) (lf 13355835527) (lf 13355835527)) (lf 6641602578041397330052) (lf 47833655336967) (lf 974947)) (node (node (lf 82814444134824463330082835) (lf 15772057652) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906218149) (lf 14027448463) (lf 3358995)) (node (node (lf 100615582834823) (lf 15301738596) (lf 100615582834823) (lf 100615582834823)) (lf 846777897163571348) (lf 118211661586583) (lf 3490121)) (node (lf 86441664369572614550798350) (lf 12685058205) (lf 57731139018789) (lf 3473789))) (node (node (node (lf 40134926082057) (lf 12215148598) (lf 40134926082057) (lf 40134926082057)) (lf 12282355879) (lf 12101532530700077023300) (lf 137454121795762)) (node (node (lf 15944596496389) (lf 13422362691) (lf 15944596496389) (lf 15944596496389)) (lf 16040452263) (lf 62128917192777) (lf 3227941)) (node (lf 13745439023113) (lf 100617327796375) (lf 778331) (lf 3408215)) (node (lf 18144022437905) (lf 12819292319) (lf 15168225446) (lf 109960827043856))))) (node (node (node (node (node (lf 155655) (lf 9664552976) (lf 155655) (lf 155655)) (lf 53328528777233) (lf 1564857) (lf 57731139051561)) (node (node (lf 92919001325703) (lf 13422362659) (lf 92919001325703) (lf 92919001325703)) (lf 22542605918217) (lf 119310502125765) (lf 7852564533)) (node (node (lf 46732801155093) (lf 14362894422) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 114912724066449) (lf 3326247)) (node (lf 1261021641035644936) (lf 855785096552431766) (lf 16846119067) (lf 3178845))) (node (node (node (lf 4630683653) (lf 10201333784) (lf 4630683653) (lf 4630683653)) (lf 319523) (lf 1614019) (lf 68727060930605)) (node (node (lf 86321394720901) (lf 1015843) (lf 86321394720901) (lf 86321394720901)) (lf 828755251310133384) (lf 1925325) (lf 8389500989)) (node (node (lf 117108525670533) (lf 13422649416) (lf 117108525670533) (lf 117108525670533)) (lf 3691421747) (lf 8043744303020015894674) (lf 3391797)) (node (lf 102815008792731) (lf 12416524441) (lf 69825498701915) (lf 3457381))) (node (node (node (lf 1543626759) (lf 116558702215196) (lf 1543626759) (lf 1543626759)) (lf 88255274378863047984037892) (lf 125908377215173) (lf 62129856913457)) (node (node (lf 927837191354310790) (lf 11275305000) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315267629) (lf 5436465223) (lf 3416479)) (node (node (lf 47832447000599) (lf 14362214486) (lf 47832447000599) (lf 47832447000599)) (lf 11363716799950764785684) (lf 47834326425623) (lf 3547567)) (node (lf 103914386137229) (lf 68723570860085) (lf 122610177917086) (lf 3391859))) (node (node (node (lf 1122313) (lf 10603986974) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 14430052551) (lf 1007667)) (node (node (lf 10403111059) (lf 13087719478) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 14966972559) (lf 3473689)) (node (node (lf 100615985488007) (lf 1015915) (lf 100615985488007) (lf 100615985488007)) (lf 34638307581975) (lf 999917878962077846) (lf 3260747)) (node (lf 105014032031895) (lf 69823216705591) (lf 107598678076773038304034852) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 85772107743256) (lf 1335429) (lf 1335429)) (lf 88521357631641) (lf 12685025441) (lf 909419)) (node (node (lf 92918464454789) (lf 14362001443) (lf 92918464454789) (lf 92918464454789)) (lf 10920940892388331929636) (lf 119310502109321) (lf 7986667575)) (node (node (lf 99516071190675) (lf 15302418532) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672337) (lf 1728595) (lf 3457321)) (node (lf 119307817394327) (lf 12416639157) (lf 8389353557) (lf 3318163))) (node (node (node (lf 11074084997) (lf 10201464856) (lf 11074084997) (lf 11074084997)) (lf 1368227) (lf 1613893) (lf 130307497500845)) (node (node (lf 95118293049477) (lf 98967321215016) (lf 95118293049477) (lf 95118293049477)) (lf 483363) (lf 1053962173398220994) (lf 14093884496544902398014)) (node (node (lf 7822122132367603810436) (lf 117661971955796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405331) (lf 5704818709) (lf 3522869)) (node (lf 120407194820755) (lf 1531963) (lf 69825498701903) (lf 3178861))) (node (node (node (lf 4765048839) (lf 10469859356) (lf 4765048839) (lf 4765048839)) (lf 99517145063557) (lf 125907840311429) (lf 13577312605488510795824)) (node (node (lf 7674566190327676371080) (lf 13087703092) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 90673421238059478307602444) (lf 7449731143) (lf 3547567)) (node (node (lf 47832447049751) (lf 876640) (lf 47832447049751) (lf 47832447049751)) (lf 101716973740181) (lf 12617996332616565440534) (lf 3227975)) (node (lf 846764701413228684) (lf 68723570745373) (lf 6510223393) (lf 3449251))) (node (node (node (lf 40133315338245) (lf 10604216350) (lf 40133315338245) (lf 40133315338245)) (lf 10846928735012479320070) (lf 13893165191) (lf 111830139851395718072385586)) (node (node (lf 14161240211) (lf 12214599734) (lf 14161240211) (lf 14161240211)) (lf 7449468967) (lf 53331750412361) (lf 3359007)) (node (node (lf 6715326495144419672198) (lf 1015920) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437512780695877238806) (lf 14564384969) (lf 3375445)) (node (lf 8191075032088930599054) (lf 69823216672799) (lf 125909249589412) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 92369177608216) (lf 1597575) (lf 1597575)) (lf 10805829785) (lf 1515681) (lf 1958123)) (node (node (lf 92919001391241) (lf 15301640227) (lf 92919001391241) (lf 92919001391241)) (lf 10920940892388331913224) (lf 972891882211819656) (lf 8523849851)) (node (node (lf 117110136283283) (lf 1015875) (lf 117110136283283) (lf 117110136283283)) (lf 97318524493969) (lf 6107619411) (lf 3195179)) (node (lf 7969822190145161576596) (lf 12416639145) (lf 8389402701) (lf 3473761))) (node (node (node (lf 13221601413) (lf 10469269532) (lf 13221601413) (lf 13221601413)) (lf 29140078370853) (lf 46734143692805) (lf 1957999)) (node (node (lf 9961593105864873607183) (lf 109962437656616) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 1433763) (lf 7315497029) (lf 3187075)) (node (node (lf 17044108140563) (lf 15772319828) (lf 17044108140563) (lf 17044108140563)) (lf 12550856883) (lf 119311307415701) (lf 3473719)) (node (lf 1286173) (lf 12685107355) (lf 69825364418639) (lf 3375473))) (node (node (node (lf 13355786375) (lf 10603487262) (lf 13355786375) (lf 13355786375)) (lf 125906229502117) (lf 8412670172895966150788) (lf 958547)) (node (node (lf 7674638256168252833928) (lf 12080382004) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906250925) (lf 14027448519) (lf 3211535)) (node (node (lf 87421443301511) (lf 1032288) (lf 87421443301511) (lf 87421443301511)) (lf 101716973625493) (lf 119311441748167) (lf 3408201)) (node (lf 34636831121431) (lf 12685107357) (lf 1876195) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 12080021539) (lf 22541666230281) (lf 22541666230281)) (lf 12282306727) (lf 57729259987013) (lf 1859795)) (node (node (lf 29138736029715) (lf 12214730806) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 53331750395977) (lf 3293473)) (node (lf 7896026205551489900678) (lf 105015777091751) (lf 14564270233) (lf 3490133)) (node (lf 8191210140077751713934) (lf 12819325111) (lf 16040648871) (lf 92368640737296)))) (node (node (node (node (lf 1089541) (lf 13087473688) (lf 1089541) (lf 1089541)) (lf 10805813393) (lf 565315) (lf 68727060930661)) (node (node (lf 7379454313395251101828) (lf 1335403) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101716168335497) (lf 12175328519692063703106) (lf 8523833403)) (node (node (lf 99516071190661) (lf 116561655005256) (lf 99516071190661) (lf 99516071190661)) (lf 11879686289) (lf 14295916691) (lf 3326251)) (node (lf 32437673631771) (lf 1515701) (lf 8389238813) (lf 3309923))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528088969221) (lf 97926681079912863791333380) (lf 13503521126143666798638)) (node (node (lf 96217938911367) (lf 125355600674856) (lf 96217938911367) (lf 96217938911367)) (lf 1053944579064430754) (lf 13758931085) (lf 3260675)) (node (node (lf 30238650343447) (lf 14362083414) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 117112082825364) (lf 3277117)) (node (lf 4093878293) (lf 12550824091) (lf 122610245099679) (lf 3482023))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (lf 8412526040113757855906) (lf 12027628456416746422278) (lf 974931)) (node (node (lf 10134659219) (lf 12080513076) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 14966972615) (lf 3277077)) (node (node (lf 118209782161559) (lf 15301836900) (lf 118209782161559) (lf 118209782161559)) (lf 828761849185206420) (lf 122609976533143) (lf 3539273)) (node (lf 86441664369572614550765582) (lf 12684992669) (lf 107598678076773038304280644) (lf 3506557))) (node (node (node (lf 79791760605864921497911300) (lf 548899) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745419399) (lf 12101424440460528091144) (lf 8389566565)) (node (node (lf 29139004497941) (lf 13423370312) (lf 29139004497941) (lf 29139004497941)) (lf 12819226767) (lf 53331750363153) (lf 3309861)) (node (lf 18143619768329) (lf 105015642742935) (lf 6376087579) (lf 3424599)) (node (lf 53328528793625) (lf 12819226783) (lf 15973531814) (lf 116557896908816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9664593936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528744465) (lf 1564849) (lf 62129453998121)) (node (node (lf 110511187370119) (lf 13423108168) (lf 110511187370119) (lf 110511187370119)) (lf 26940786663433) (lf 119311039013063) (lf 7852433461)) (node (node (lf 46732801122309) (lf 786499) (lf 46732801122309) (lf 46732801122309)) (lf 62125695688745) (lf 114912791199944) (lf 3375401)) (node (lf 1261025489527685128) (lf 855784546461073558) (lf 1126021967331868826) (lf 3244381))) (node (node (node (lf 4630814725) (lf 125354526933016) (lf 4630814725) (lf 4630814725)) (lf 417827) (lf 1630403) (lf 62129722466349)) (node (node (lf 95117487743109) (lf 1335420) (lf 95117487743109) (lf 95117487743109)) (lf 828759099802173576) (lf 1695939) (lf 14020088513050675347516)) (node (node (lf 117110136348821) (lf 13422690376) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 1744981) (lf 3424565)) (node (lf 120407194837147) (lf 1515689) (lf 53332690001999) (lf 3506533))) (node (node (node (lf 4764852231) (lf 117658213859356) (lf 4764852231) (lf 4764852231)) (lf 99517413531813) (lf 117111478853765) (lf 62129722499121)) (node (node (lf 26940249612297) (lf 11275321384) (lf 26940249612297) (lf 26940249612297)) (lf 4094009381) (lf 7449747535) (lf 3449251)) (node (node (lf 47830836371475) (lf 14362312790) (lf 47830836371475) (lf 47830836371475)) (lf 11363716796102272647188) (lf 65427317907527) (lf 3178821)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 122609909481630) (lf 3473779))) (node (node (node (lf 22541666164743) (lf 125354929586206) (lf 22541666164743) (lf 22541666164743)) (lf 30239724216359) (lf 118210990497927) (lf 811091)) (node (node (lf 12013723795) (lf 109963377180726) (lf 12013723795) (lf 12013723795)) (lf 4228259887) (lf 16040714383) (lf 3490073)) (node (node (lf 118208171532423) (lf 1925244) (lf 118208171532423) (lf 118208171532423)) (lf 11437260579116744491030) (lf 999917328870719638) (lf 3293515)) (node (lf 105014032031887) (lf 69823216705567) (lf 125909316706469) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 86871619387416) (lf 1597573) (lf 1597573)) (lf 88521357631633) (lf 1548465) (lf 876643)) (node (node (lf 110510650499205) (lf 14362632278) (lf 110510650499205) (lf 110510650499205)) (lf 89464347790445215167578120) (lf 972891882211819716) (lf 1777849)) (node (node (lf 117108257235091) (lf 1597547) (lf 117108257235091) (lf 117108257235091)) (lf 62125695639569) (lf 5839167571) (lf 3506473)) (node (lf 119307280507017) (lf 12416639145) (lf 6510256205) (lf 3375457))) (node (node (node (lf 13221568645) (lf 10201563160) (lf 13221568645) (lf 13221568645)) (lf 1466531) (lf 46734412161093) (lf 130307833233612)) (node (node (lf 112711552966797) (lf 100066832859176) (lf 112711552966797) (lf 112711552966797)) (lf 10994736881380318609442) (lf 5436448837) (lf 14093884496544365527102)) (node (node (lf 7822230218758660702340) (lf 14227865684) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12282405043) (lf 12544308434414017740820) (lf 3359031)) (node (lf 120409073901723) (lf 4228358203) (lf 69825498701855) (lf 3211631))) (node (node (node (lf 79187223900077411688054791) (lf 10469900316) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 125906229469349) (lf 125908377182341) (lf 13577312605488242360368)) (node (node (lf 7674638247921714299016) (lf 109963242962996) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686309) (lf 5302181903) (lf 3383707)) (node (node (lf 47832446984199) (lf 1925216) (lf 47832446984199) (lf 47832446984199)) (lf 103915996995749) (lf 12618104422856248672278) (lf 3293511)) (node (lf 846763051944411276) (lf 11658617006051033448476) (lf 1585320401457250336) (lf 3187075))) (node (node (node (lf 22541666164741) (lf 10604232734) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 14430036103) (lf 2056419)) (node (node (lf 7748434236364146507923) (lf 125356540198966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449600047) (lf 62127843434569) (lf 3522847)) (node (node (lf 7895918115861830975622) (lf 1032304) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437512784544503480342) (lf 14564384921) (lf 3391829)) (node (lf 8191210140627843104918) (lf 69823216607263) (lf 16040878279) (lf 83572547584016)))) (node (node (node (node (lf 1335443) (lf 98966247473176) (lf 1335443) (lf 1335443)) (lf 10805829777) (lf 1450145) (lf 1925347)) (node (node (lf 110512261177481) (lf 15302156388) (lf 110512261177481) (lf 110512261177481)) (lf 97318121824421) (lf 972891882211803272) (lf 8389615707)) (node (node (lf 86321931657349) (lf 1597564) (lf 86321931657349) (lf 86321931657349)) (lf 11879702673) (lf 5839151123) (lf 3244331)) (node (lf 7969822186296669536392) (lf 12416639129) (lf 8389402653) (lf 3490145))) (node (node (node (lf 11074183301) (lf 10940022812) (lf 11074183301) (lf 11074183301)) (lf 55528357437477) (lf 55530236715013) (lf 69826572574799)) (node (node (lf 87420906365063) (lf 116559507521576) (lf 87420906365063) (lf 87420906365063)) (lf 1532079) (lf 14027432133) (lf 3195139)) (node (node (lf 30238247673875) (lf 14227996756) (lf 30238247673875) (lf 30238247673875)) (lf 12282388627) (lf 118761551708356) (lf 3506487)) (node (lf 33537319477269) (lf 16845873339) (lf 52232641437727) (lf 3408241))) (node (node (node (lf 10134610055) (lf 92369580261406) (lf 10134610055) (lf 10134610055)) (lf 125905692565637) (lf 1630279) (lf 958515)) (node (node (lf 1543675923) (lf 125356405981236) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 14966989007) (lf 3244303)) (node (node (lf 100615985504407) (lf 15301697636) (lf 100615985504407) (lf 100615985504407)) (lf 103915996881045) (lf 122610110881991) (lf 3424585)) (node (lf 52231030431771) (lf 103916399665309) (lf 1876069) (lf 3416479))) (node (node (node (lf 40133852274697) (lf 12080930868) (lf 40133852274697) (lf 40133852274697)) (lf 11342766215) (lf 40136939708425) (lf 1859763)) (node (node (lf 46730922074131) (lf 12214829110) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 62127843418185) (lf 3326241)) (node (lf 1253401) (lf 101717107859607) (lf 977398781112287384) (lf 3539285)) (node (lf 1318945) (lf 12819325087) (lf 15973761222) (lf 98965710602256)))) (node (node (node (node (lf 1409359877) (lf 109961363914776) (lf 1409359877) (lf 1409359877)) (lf 10805780625) (lf 581699) (lf 62129722662989)) (node (node (lf 7379454317793297612932) (lf 1925283) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318121808009) (lf 1695949) (lf 16846119099)) (node (node (lf 117108257235077) (lf 117661166649416) (lf 117108257235077) (lf 117108257235077)) (lf 11879653521) (lf 14698602707) (lf 3457325)) (node (lf 50029859676187) (lf 101716973658265) (lf 12839366270349736509468) (lf 3375461))) (node (node (node (lf 1105927) (lf 10469531676) (lf 1105927) (lf 1105927)) (lf 29140078338053) (lf 97926681115943859833552900) (lf 13503584176538449985582)) (node (node (lf 113810124955783) (lf 11275165736) (lf 113810124955783) (lf 113810124955783)) (lf 1417261) (lf 15906480269) (lf 3293443)) (node (node (lf 47830836387863) (lf 125358687682646) (lf 47830836387863) (lf 47830836387863)) (lf 33538661720085) (lf 118761551593620) (lf 3277119)) (node (lf 88521223397525) (lf 16845856923) (lf 122609976598687) (lf 3506545))) (node (node (node (lf 13355901063) (lf 109961766567966) (lf 13355901063) (lf 13355901063)) (lf 8412490009117514285188) (lf 12027664488512300269574) (lf 974899)) (node (node (lf 10403094675) (lf 12080611380) (lf 10403094675) (lf 10403094675)) (lf 15906218125) (lf 16040714439) (lf 3375385)) (node (node (lf 100615985488019) (lf 15301853284) (lf 100615985488019) (lf 100615985488019)) (lf 846776247694688404) (lf 999917878962176198) (lf 3162443)) (node (lf 88521357615255) (lf 103915996946589) (lf 107598678076773038304280612) (lf 3539325))) (node (node (node (lf 84122371432583) (lf 1597475) (lf 84122371432583) (lf 84122371432583)) (lf 12282290311) (lf 12101532526851584983048) (lf 8389566549)) (node (node (lf 46731190542357) (lf 14227767363) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 62127843385361) (lf 3211559)) (node (lf 10330320810210796666888) (lf 855785096552530086) (lf 16846151899) (lf 3473751)) (node (lf 53328528793617) (lf 105015911309471) (lf 130857051930790) (lf 117657408552976))))) (node (node (node (node (node (lf 1106053) (lf 9664692240) (lf 1106053) (lf 1106053)) (lf 10625473221738958618640) (lf 1564833) (lf 1621353596925313064)) (node (node (lf 110512261111943) (lf 14227767331) (lf 110512261111943) (lf 110512261111943)) (lf 57727112241161) (lf 119310502125705) (lf 8523800663)) (node (node (lf 83418980840616371454885892) (lf 1597536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 62125695688721) (lf 114912791167120) (lf 3408169)) (node (lf 1261025489527668744) (lf 12416639157) (lf 6510305365) (lf 3293533))) (node (node (node (lf 9463472261) (lf 10201423896) (lf 9463472261) (lf 9463472261)) (lf 811043) (lf 1728707) (lf 68726792429645)) (node (node (lf 95118293082253) (lf 1032227) (lf 95118293082253) (lf 95118293082253)) (lf 828759099802157192) (lf 1794255) (lf 14093884496544902529118)) (node (node (lf 117110136283269) (lf 13422788680) (lf 117110136283269) (lf 117110136283269)) (lf 3557187603) (lf 5704933445) (lf 3473717)) (node (lf 102814874558611) (lf 1515673) (lf 69825498701911) (lf 3539301))) (node (node (node (lf 2617434119) (lf 10469769244) (lf 2617434119) (lf 2617434119)) (lf 95119098552453) (lf 125907571875973) (lf 13577312605488510992464)) (node (node (lf 82209907429036952849055752) (lf 100067638165556) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7315234853) (lf 5436465167) (lf 3482023)) (node (node (lf 47832446984211) (lf 14362329174) (lf 47832446984211) (lf 47832446984211)) (lf 93091568025196665124454420) (lf 52232641372183) (lf 3227973)) (node (lf 720662262378037388) (lf 68723570810925) (lf 6510338129) (lf 3506547))) (node (node (node (lf 40133852209159) (lf 10604077086) (lf 40133852209159) (lf 40133852209159)) (lf 30239321546759) (lf 13490512007) (lf 811059)) (node (node (lf 14161207443) (lf 116560447045686) (lf 14161207443) (lf 14161207443)) (lf 7449485359) (lf 8781650092566125265038) (lf 3522841)) (node (node (lf 118209782210711) (lf 1032299) (lf 118209782210711) (lf 118209782210711)) (lf 11437512784544503578662) (lf 119311441764553) (lf 3342667)) (node (lf 122606218043535) (lf 34638307647519) (lf 129757741859012) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 10200834072) (lf 1204359) (lf 1204359)) (lf 10805829789) (lf 1548449) (lf 1007723)) (node (node (lf 92919001325701) (lf 786467) (lf 92919001325701) (lf 92919001325701)) (lf 10920940888539839889416) (lf 936859236700815496) (lf 1769656)) (node (node (lf 99516339626131) (lf 917571) (lf 99516339626131) (lf 99516339626131)) (lf 11215841098488869093392) (lf 6107603027) (lf 3522857)) (node (lf 119307280490633) (lf 12416639129) (lf 8389402709) (lf 3408225))) (node (node (node (lf 10000375941) (lf 10201579544) (lf 10000375941) (lf 10000375941)) (lf 1859747) (lf 55530505183301) (lf 130307833233580)) (node (node (lf 918828891648401540) (lf 11274838056) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433773) (lf 663629) (lf 14093884494345342271550)) (node (node (lf 7822230220957683957892) (lf 125358553464916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550840499) (lf 119311307530437) (lf 3408183)) (node (lf 981886983818403986) (lf 12819341499) (lf 69825364451415) (lf 3285391))) (node (node (node (lf 10134560903) (lf 10469998620) (lf 10134560903) (lf 10134560903)) (lf 125905424130181) (lf 7822338331541218279556) (lf 13577312604388730732592)) (node (node (lf 7674638256168252850316) (lf 116560312827956) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685025453) (lf 7449731087) (lf 3408135)) (node (node (lf 87421443301523) (lf 917600) (lf 87421443301523) (lf 87421443301523)) (lf 99517816152213) (lf 12618104419007622332438) (lf 3342663)) (node (lf 846764701413179532) (lf 11658900734477227884572) (lf 1859683) (lf 3219847))) (node (node (node (lf 40133852209157) (lf 11274616867) (lf 40133852209157) (lf 40133852209157)) (lf 11745435815) (lf 7896134315035445444742) (lf 2056403)) (node (node (lf 1220629) (lf 12214689846) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 62128917192783) (lf 3211553)) (node (node (lf 7896026205551489900690) (lf 1032316) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 93696104730988573316399126) (lf 14564368585) (lf 3424597)) (node (lf 8191210140627843104910) (lf 11732412989545260630046) (lf 16040878247) (lf 85771570872336)))) (node (node (node (node (lf 1597587) (lf 100065759117336) (lf 1597587) (lf 1597587)) (lf 88521223381137) (lf 855787295642878112) (lf 2056427)) (node (node (lf 110512261243017) (lf 876579) (lf 110512261243017) (lf 110512261243017)) (lf 101716168335525) (lf 876621) (lf 8389615675)) (node (node (lf 99516339658901) (lf 1032259) (lf 99516339658901) (lf 99516339658901)) (lf 11879686313) (lf 14430150867) (lf 3260715)) (node (lf 7969822190145161576584) (lf 12416622761) (lf 8389304397) (lf 3514795))) (node (node (node (lf 13221666949) (lf 92369446043676) (lf 13221666949) (lf 13221666949)) (lf 29139809902597) (lf 55531042021381) (lf 69826572574767)) (node (node (lf 96217938927759) (lf 117659019165736) (lf 96217938927759) (lf 96217938927759)) (lf 1925295) (lf 15906513101) (lf 3227907)) (node (node (lf 47830433718291) (lf 14228095060) (lf 47830433718291) (lf 47830433718291)) (lf 12550824083) (lf 118761551708308) (lf 3522871)) (node (lf 2214830101) (lf 12819325083) (lf 69825364418591) (lf 3441009))) (node (node (node (lf 11208351879) (lf 98966650126366) (lf 11208351879) (lf 11208351879)) (lf 125906229436549) (lf 47834058006599) (lf 1007735)) (node (node (lf 5570224147) (lf 12080472116) (lf 5570224147) (lf 5570224147)) (lf 11611185293) (lf 16040730831) (lf 3440913)) (node (node (lf 118208171548823) (lf 15772450916) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163571364) (lf 119311441649815) (lf 3457353)) (node (lf 86441664369572614550798358) (lf 12685058221) (lf 55531981545509) (lf 3441021))) (node (node (node (lf 40134926016521) (lf 12214255651) (lf 40134926016521) (lf 40134926016521)) (lf 100617059360903) (lf 44535120437257) (lf 1728691)) (node (node (lf 46732801122323) (lf 12214845494) (lf 46732801122323) (lf 46732801122323)) (lf 11745419407) (lf 62128917192781) (lf 3178789)) (node (lf 18143619768341) (lf 105015642841255) (lf 1794139) (lf 3359063)) (node (lf 53328528793629) (lf 12819292335) (lf 15973761190) (lf 100065222246416)))) (node (node (node (node (lf 4630585349) (lf 116558433779736) (lf 4630585349) (lf 4630585349)) (lf 1335331) (lf 680003) (lf 62129722662957)) (node (node (lf 1155085) (lf 917539) (lf 1155085) (lf 1155085)) (lf 6789194545579406164104) (lf 1679555) (lf 138004414546106)) (node (node (lf 117110136316053) (lf 13422559304) (lf 117110136316053) (lf 117110136316053)) (lf 797232803100295312) (lf 14430134419) (lf 3178801)) (node (lf 10404369013426501156891) (lf 12416622761) (lf 1826911) (lf 3391845))) (node (node (node (lf 2617319431) (lf 13087506460) (lf 2617319431) (lf 2617319431)) (lf 55528894341157) (lf 117111747322053) (lf 16040714415)) (node (node (lf 113811198828687) (lf 15771959336) (lf 113811198828687) (lf 113811198828687)) (lf 3288703013) (lf 1062963875027648652) (lf 3326211)) (node (node (lf 30238247673863) (lf 14362173526) (lf 30238247673863) (lf 30238247673863)) (lf 11363464594523139899412) (lf 1761367) (lf 3309887)) (node (lf 86322065875085) (lf 9224227824150620029082) (lf 122610177982670) (lf 3539313))) (node (node (node (lf 13356032135) (lf 116558836432926) (lf 13356032135) (lf 13356032135)) (lf 8412526037914533249156) (lf 118211393167559) (lf 1007715)) (node (node (lf 12013707411) (lf 12080627764) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488437388) (lf 13893165199) (lf 3408153)) (node (node (lf 118208171532435) (lf 917611) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163456660) (lf 999917878962176150) (lf 3195211)) (node (lf 122606352326811) (lf 1564735) (lf 107598678058756990325784612) (lf 3359103))) (node (node (node (lf 92918464454791) (lf 1335363) (lf 92918464454791) (lf 92918464454791)) (lf 6715398561535624495238) (lf 12101532530700077023240) (lf 8389566517)) (node (node (lf 29138736029701) (lf 14228676692) (lf 29138736029701) (lf 29138736029701)) (lf 16040452239) (lf 62128917192721) (lf 3227943)) (node (lf 10330320810210796666888) (lf 855785096552530070) (lf 14967070875) (lf 3490135)) (node (lf 18143888220177) (lf 105015642808479) (lf 62129454227529) (lf 9664462864))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b844b8c7cb0f21 0x9441ee835e92e7 0xcb41bf42518242 0x484125835e92eb) (w 0x25e634986aa92ef 0x15324bdc68907d6 0xb5c0e2497d8a1a 0x1984355497f85aa)) (q (w 0x1f543cf49818cb6 0x152a4c2c7b51307 0x1ddc2a5c5510cb6 0x15460c286dd0d9a) (w 0x12ec05749878b52 0x26262d4854a815f 0x1a144c5c1030685 0xe641ac498d8646))) (q (q (w 0x1dda4c8c3d9131f 0x26563a889938fc2 0x1f8439649978a96 0xda44cdc6dd1333) (w 0x40c4cec3230302 0x26862d6897a933f 0x124d1c7d50fa5 0xd9a4d2c06500da)) (q (w 0x90c15683e904ca 0x1acc35c86f70e2a 0x1a2400286b10d6e 0x269e33a85f68def) (w 0x6c24d4c1430301 0xece0e381cf0766 0x15344d5c9930db9 0x1aac3318368935b)))) (q (q (q (w 0x1b1436487e50e6a 0x15324d7c77b0efe 0x624d8c65d0cd2 0x14d429b80370222) (w 0x26d619183689367 0x26de085811b0031 0x1f444dcc7e10fbd 0x68408781c49377)) (q (w 0x26fe2228538937b 0x26224e0c0fb0685 0xfec15d4989827a 0x84c0cb49c387ea) (w 0x23342b788ce938b 0x15c42b9891a938f 0x20742b7881e9393 0x15cc48f49cb9392))) (q (q (w 0x1f3c3af49cd9046 0x27461098862939f 0x1f7c4e9c7e10f19 0x1f0433549d58b9a) (w 0x1f2c39247c18d9a 0x275e33285de8e4b 0x1dda4ecc7d50ed9 0x9cc2fc49d393a6)) (q (w 0x27763cb879493b7 0x204a4efc4630ac1 0x1dba4f0c3a7074a 0x1984353476f8f96) (w 0x7a24f2c54913c7 0x91415d49e78416 0x27ae18b82ba93d3 0x7aa4f6c43f0a79))))) (q (q (q (q (w 0x195419f49ef8416 0x1f843d9433f8692 0x237c08f89388693 0x27c63c685cc8cab) (w 0x126c38c878b0ec9 0xcc41ac49f3855a 0x624fbc11313eb 0x133c4f249f98226)) (q (w 0x9141af44cd899a 0xab4360871a899f 0xfe413883828e37 0x124425a849284e3) (w 0x27ee3ea872293cb 0xd143b987970e51 0x1eec3b849fd8a5a 0x177c29689ff8f46))) (q (q (w 0x119623285609403 0x2092501c2730bf5 0x1e5c3b94a058c36 0x27f634289fc8ee7) (w 0xa8a503c20b10c5 0x1aaa504c2290456 0x19dc1c046998d32 0x2836334852c9417)) (q (w 0x1f7a507c7190559 0x9d415243498692 0xc5c12282a69423 0x28564c0854c9427) (w 0x247250bc3110549 0xce250cc46908c2 0xe941cd827f056a 0xdc29a4a1b8456)))) (q (q (q (w 0x157c29b80db0032 0x1c9639287d6943b 0x27e250fc7cb0fad 0x165449349f9824e) (w 0x246c28b89b31082 0x17c115842508de 0x10fc091853c9443 0x146428d84ab0032)) (q (w 0x3443fe4a239366 0x289e2f4893c944b 0x1a7a514c3a70d1d 0x28ae15b82b50afa) (w 0x1f424ddc9bb0d49 0x186c49a4a2d9332 0x28be352858f125e 0x28c617a82ef082d))) (q (q (w 0x28ce08a81090031 0x28d639187d50e0d 0x28de51787250681 0x18c251cc1150331) (w 0x15fc2df4a3b8972 0x16fe0f881e909b6 0x19e251ec4430bd5 0x16544164a3f8d3a)) (q (w 0x290e1cd868e9483 0x29044054a458ade 0x1094230856f1446 0x291e414805f0456) (w 0x287628b857d1439 0xdc450d80df0a6d 0xad434f43718a2e 0x2782524c22b04fe)))))) (q (q (q (q (q (w 0x273c3d64a4b8502 0x7224e7c63b0936 0x5c409181f10362 0x136c4d9851b0032) (w 0x293621284a708d2 0x109423785171365 0x2932527c05f0456 0x104c2048403056a)) (q (w 0x1a3c02f822b04fe 0x29044058a4f09be 0x1a3c1c88281148e 0x7d406887ec9483) (w 0x1a3c52089e0949b 0x29063e5877a93c3 0x1f2c3aa4a518fca 0x11fc52ac79114a7))) (q (q (w 0x1f2c3984a578b9a 0x1aac1b387318fca 0x18c03b8a4c94b3 0x1d443c6847f0b9a) (w 0x1b143aa847e949b 0x17343f6879100ee 0x296e0f881f5042a 0x152c4d08131101a)) (q (w 0x293436687770fbe 0x9e440988170c0a 0x169c17a82ef04de 0xfb41564a5d89f2) (w 0x1dc3f64a5f87ca 0x293423f831b14c3 0x1f2435b4a638ea2 0x297c002871514cb)))) (q (q (q (w 0x152c35580d70292 0x1b343bb87df0a92 0xaec00d82bd14c6 0xcd4199880d0032) (w 0x1154212837f14b6 0x2064413880f1052 0x281206bc5a70d0e 0x18c4215864f0bce)) (q (w 0x293453184790606 0x13e441487510f66 0x35a502c605105a 0x152c355813107be) (w 0x281436687770fbe 0x1154140860504fe 0x169c343805f0456 0x35e416869309f2))) (q (q (w 0x7c410785951015 0x268409883df101a 0x1ddc3ef854b0d56 0x281634985a70d0e) (w 0x31431b82c1061d 0x19ec32786470d4a 0x1c7c3a2843d0c36 0x162424d875d0d66)) (q (w 0x11e42e6801f0b26 0x1e343d987d108fe 0x209c50286cd0ea2 0x1a4c27c85a71032) (w 0x17ac16c8630818b 0xb6415342c18bce 0x732187c63105a6 0xaec05783d3034e))))) (q (q (q (q (w 0x17a414a824901a2 0x202c23d8063061e 0x1e342e681f50b2a 0x20b427c822b0ea2) (w 0x2be41482c10856 0x3a40d4869f0cf1 0x4c41ef880d03e6 0x1f7c2a586ab1342)) (q (w 0x6405786cd0eee 0xb04299852f089a 0x205c06285ff104a 0x297406b881304e6) (w 0x20a4115882d0d26 0x1304253849d0a4a 0x137c26984db0d1a 0x291c40e842508de))) (q (q (w 0x1a1c22a805f0be2 0x27842b488210b4e 0x15243348344815f 0x1b3436187770e46) (w 0x8e414587050e0e 0x1f2c38440c58d06 0x1d820d3c7b701af 0x14be24d800514ca)) (q (w 0x1a7a38fc9dd0b99 0xcd433c837f0772 0x2be057882a9053 0xd6a4f0ca2d06d5) (w 0x1cb41b549e993d2 0x11341604a058d9a 0x291e1918340945b 0x1772526c7c90ec1)))) (q (q (q (w 0xcb41ad4a5b8cbe 0x2be057882e94bb 0x1a1c531c5a70a91 0x1db43ea875294cb) (w 0x22e04582a694cf 0xd9a534c32f0575 0x8e42ef4a6b8646 0x29be4cc875094db)) (q (w 0x3b235fc6c10d7d 0xb4c51d46c18662 0x9342f482a70bd6 0xe941874a3b873e) (w 0x29ce33285da94e3 0x19e253ac10f0031 0x160c34f4a778666 0x15643478a1b0cf2))) (q (q (w 0x7bc0f880e30aae 0x264c3e8455980be 0x286e3cb877e8b07 0x38c0b84a798e6a) (w 0x27d608789f494f7 0xa2a53ec9770032 0x2a063008a7f8472 0x20b2541c3330575)) (q (w 0x2a1e40f8a858b1e 0xfac52c40af815e 0x2a2634986890b5a 0x23ca545c68b0a91) (w 0x2a2a546c8ed0c36 0x26244a14a8b8a1a 0x186c5134a8f90d2 0x16fc42c4a278c32))))))) (q (q (q (q (q (q (w 0x1734098814303ea 0x1ddc3c889890a96 0x1d443aa86cd0d8a 0x13e403c860508fe) (w 0x29e41b54a9188aa 0xc8c54ac54b1527 0x169c5484a978286 0x1a1c2d38a969523)) (q (w 0x261e09e89869533 0x1c3454dc7970eb1 0x2a7e148847f153b 0x24d2373c6cb0dcd) (w 0x24aa550c3031502 0x199448d854908c6 0x177427c85c70cb2 0x24d430d86010c9e))) (q (q (w 0x1b143bb879f0f6e 0x1c1c38486cd0d86 0x11541818aa10e0a 0x171e45a823904c6) (w 0x342550c4ff0b99 0x3f441c40c38186 0x1ae435b80049547 0x2a9e1e0898c954b)) (q (w 0x11f2554c39b11bd 0x1cc0c24aab8c06 0x2aae03c8aaa955b 0x8ac13c8a8306fd) (w 0x12842518828955f 0x17a401c8019089e 0xcb41ab44a38bce 0x1c264b887089563)))) (q (q (q (w 0x2abc19983b90cf1 0x25c613c822b0576 0x1cda387c6cb0e1d 0xcc400c47378d96) (w 0x2ad613782ba9567 0x2ade46a861b11b5 0x1a3c2ab85530945 0x186c4604ab9884a)) (q (w 0xf7c3544abb9176 0x13e4302847e957b 0x72a560c079157f 0xc8c1a24ac38346) (w 0x1b2c3954ac58206 0x10dc21989208d97 0x2b2618e8416958f 0xab252ec38b14b9))) (q (q (w 0x9cc47247158e2a 0x197c2ed4acb9166 0x2b3e3018958959b 0x2b4603c8abf08fa) (w 0x29f2569c7610935 0x8540604ad587b2 0xf461e882ba95af 0x2b664728a8910b9)) (q (w 0xf561ee83d50575 0xd7c1ac824b1565 0x19c41da89e89567 0x1eec3dc46718c2e) (w 0x10c42ff84788f73 0xd9c32d852c93d3 0x1b34361872d0eda 0x161256dc7510ea6))))) (q (q (q (q (w 0xc6415d4585834a 0x201c118826f054e 0x1e403a85df1186 0x14b40c3866500c6) (w 0x259421886810456 0x17ac25c8a7095bb 0xa5e14b829b0bd2 0x12e4227802d14e1)) (q (w 0x1b7a538c5e90bd6 0x61c56fc7230faa 0x2b8e4c1875295c3 0x1c1a572ca0d0689) (w 0xd41ac4ae79306 0x276015809c95d3 0xd12575c2d506b1 0x267a576c6850206))) (q (q (w 0x2bbe344813b07d6 0x1b8c578c7bb0ead 0x2a8e0818aa295e7 0x1732074c0e90671) (w 0x7ec5774af594aa 0x2be605181ce95ef 0x34a57dc38b1561 0x1d43f94afd8a0a)) (q (w 0xe2c4ba4aff80f2 0x1a2409d836c9603 0x1bde11b86f69607 0x1ac635986b10009) (w 0x1562359c39f14f9 0x2bdc4354559842a 0x2bde2c8884e94fb 0x2b72582c42515aa)))) (q (q (q (w 0x1e7c37181ed0346 0x1b1c1ef820f0eda 0x1d5c56d884f0d86 0x17fc4f485910ea6) (w 0x13e4131895b0862 0x237419181030d0a 0x7b456b81f28edb 0x6415d89c30352)) (q (w 0x1db4538824f0492 0x11542128aef10d6 0x14942f8805f0456 0x2594231892708d2) (w 0x9bc47a896f12d6 0x6840f641a991ba 0x93c12480191386 0x2a9c20b476d94e2))) (q (q (w 0x2b6c36183df0e46 0x256c21889e90ea6 0x21ac403831d0eda 0x8040fd8205109e) (w 0x40c19181a903ea 0x109458288dd0d0a 0x17c131822b08aa 0x13e44b285250be2)) (q (w 0x23d4231892712d6 0x6a634785570aaa 0x21ac3b6c3eb1605 0xa4418688070ab2) (w 0x1b34364872d0e1a 0xbdc17a87510eb2 0x181403c8abf056a 0x15540d488c304fe)))))) (q (q (q (q (q (w 0x98c11584550d1e 0x249c4b785f100be 0x23d44b5896508c6 0x1bde11c86f68353) (w 0xf8c09a813f058a 0xd9c1b5898d158a 0x1b34361872d0e46 0x1a1419187510ea6)) (q (w 0x230c46e8079157e 0x11540d483a50736 0x258c231892704c6 0x1a244b589131146) (w 0x105a0d4c96f11ea 0x128c43582db07f2 0x61c4ad81f503f6 0x1e429281030472))) (q (q (w 0x2bea251c391124e 0x25c425188dd07ae 0xc0c34785570aa6 0x1c3414782910462) (w 0xe4436386c90dc6 0x1e455f87570eb2 0x6a413988c30c0a 0x163c493896512d6)) (q (w 0x8ac22a842508c6 0x2bc2f8805f04c6 0x2b54518827e8353 0x7d4100884f07b2) (w 0xf6442744a38456 0x3bc07e83590d8f 0xc841cd84a30302 0x1b2436e873506d6)))) (q (q (q (w 0x153c3bb877f0d9a 0x109447a868b0286 0x143402f826308aa 0xd6401a8a748947) (w 0xcb41c583d515f6 0x109413c8af70e47 0x128c4b2805f0456 0x128e0d48945015e)) (q (w 0x1c2a3cfc9930e41 0x29d6371870b8f76 0x50c4d489ab0a9d 0x2a5c2e4850d0d16) (w 0x11541c888f50d16 0x40c0d4894504c6 0x2a9e05784a311ba 0xcfc15d83c11585))) (q (q (w 0xb0411882d90152 0x105a56ac5eb0bce 0x2a0419f83030782 0xfe456a895b0472) (w 0x7ec102886b100e 0x2a064b5896503ea 0x19403681370a5d 0x17340c3818109de)) (q (w 0x1c843c688c31502 0x9cc13c86dd0e0a 0x1ddc47a884f0d9a 0x2a5c2c8858d0b0e) (w 0x1a1c2d38a6312d6 0x258c131822b12de 0x40c28689131146 0x2a9c34785750906))))) (q (q (q (q (w 0x17c422a84a311ba 0x6a44a28525015e 0x128e549854e8353 0x298e34581430646) (w 0x2bb2540c1310a95 0xe443474aa78d96 0x101c20280c295ab 0x163c0d440c387f2)) (q (w 0x8ac13c87228353 0x2b5e10a84168e47 0x8dc1448643051d 0x1d8435c86b7000a) (w 0x1b82321c6350936 0x143453246e18f96 0x251c4c4886c95b7 0xdb432e836495bb))) (q (q (w 0xdb609e885886cb 0x1094495856f08dd 0x2c1656f83449607 0x2c1e27c8af5157d) (w 0x1fdc215807508f5 0x6f60de820d0a76 0x2c26231856f1255 0x4fc1f183090ded)) (q (w 0xd9c148828f026a 0x1b24396870d06d6 0x2afc3a887590d9a 0xc8c03c86050d12) (w 0x234448e89470def 0x222c49f88b711d2 0x145c2af4b0b9202 0x2c1e03c8b06961b)))) (q (q (q (w 0xf7c2df81bd03e5 0x216428589810262 0x1d544c48a650a96 0x1b3436287770fbe) (w 0x13e42e6878d0f22 0x115447488e511e6 0x2a5e3458a96837b 0x62587c56f0d1d)) (q (w 0x19dc198853b005a 0x914167835b054e 0x62167c9f91566 0xd6c33c824b0a36) (w 0x12a41678a6913f2 0x19c42b4856f08de 0x9bc1cf8ab30d1e 0x8ac02f89f90be2))) (q (q (w 0x165441b42cf884a 0x109413f87230ce3 0x29a645f805f0456 0x1f4433d8abb0d49) (w 0x1ddc12b86cd1176 0x231453280190d26 0x109433c850b0a36 0x27e41ad869f08aa)) (q (w 0xf0445f88c3084a 0x215420781f0917f 0x1dec36287e51342 0x5c446285a70a96) (w 0x230c22a88bf0662 0x11bc26d84df094e 0x22dc4568143084a 0x6401c853a917f)))))))) (q (q (q (q (q (q (q (w 0xd641af86770662 0xbd413c88bf1577 0x1a3c2b48a69056a 0x17c4fc80af0be2) (w 0x230c52284250456 0x19a41b548bf859e 0xe6c45f4a698a9e 0x2c4622685ea917f)) (q (w 0x218256ccad91251 0x2b745478a891522 0x2b443a886cd0eee 0x25ba547c45515b2) (w 0x2514493896b1522 0x14ec2158a8f15a3 0xf6420781af03de 0x19dc19880191622))) (q (q (w 0x129c4fc835b0642 0x2a3e212846f09b6 0x29944d783eb10d1 0x11540a185a71522) (w 0x16544224ad98d12 0x261a56ccad915bb 0x251c428886d0402 0x2b6622a807915b2)) (q (w 0x2b64589c5951081 0x103c0d781ef15a2 0x19e4285851b07b2 0x109423784db094e) (w 0x29141cd8a8f069a 0xad417b82f504f2 0x17c2f880af117e 0x153a0d7c22b04c6)))) (q (q (q (w 0x1ddc534434d8cd2 0x6ba534c68b0e5a 0x11bc25382b50d3e 0x17c15b8a45084a) (w 0x23a454888f6835f 0x2bc0d788e511e6 0x9e417a82f7117e 0x15a452141af948a)) (q (w 0x2aea0d7c1af056f 0x17c4fc81af0736 0x6120d7c4250456 0x12a41e848bf80f2) (w 0xb542b4856f08de 0xcb452e868f06b2 0xb3c0d7827f0716 0x17c115842513f2))) (q (q (w 0xb3e0a18a68835f 0x8ac13783d50d65 0x27e61ec83588d67 0x6042ca80ef1086) (w 0x81406887fa948b 0xdac1908a4503ea 0x121c3bf86c90e6a 0x169c2ba854b090a)) (q (w 0x1a2422a853f0286 0x2c24560891a8eff 0x115436e87510efe 0xe6c347893904c6) (w 0xbbc17b8937126a 0x9e4473826f116a 0xbbe05781a9035e 0x181403c830d153d))))) (q (q (q (q (w 0x156448d87fb09f2 0x11544958b090aaa 0x1a3c49985f104c6 0xbdc15a89350736) (w 0x2bc13788b505ea 0x1b343ef89a110be 0x239c49b893905de 0xb3c0d481af04f2)) (q (w 0x9e447382ef0d9a 0x6a4057826308aa 0x165442142cf835e 0xbba2acc72305df) (w 0x1ace49b89330d66 0x1094359855904fd 0x24dc499805f0456 0x6be16781a9035e))) (q (q (w 0x15d2167ca991271 0x179c1c8868f0906 0x14fc30c861b125e 0x6bc46782cf11ce) (w 0x98c2f880af126e 0x73a2acc1a908aa 0xd4557816d041e 0xaec12c83f30012)) (q (w 0x17ac16084bd05b2 0x1a3c2ba84830bce 0x9cc2f8805f0456 0x86c3fd46b38722) (w 0x3141bb830d082e 0xec29180ef0cf2 0x98c22a84250012 0x73201dc6010a7e)))) (q (q (q (w 0xcd433c80eb01c2 0xb6434f803b0032 0x12f425082b105a6 0x8ac212862d0c5e) (w 0xee497893300be 0xfcc2a88131155d 0x1fec15d820500e6 0x8ac25f80a9015a)) (q (w 0x2b613988b51266 0x31c14480d70dad 0x81403984ff061a 0xb7c04f80a70ff6) (w 0x148433c869d0576 0x6412f83350b8e 0x17c131822b084a 0x8e433f89330be2))) (q (q (w 0x9cc45a88cf125e 0xfe410785be813f 0x261c2a8885f0262 0x1fec060820500e6) (w 0x312063c53f08aa 0x28c0e7830301de 0x31c061821b082e 0xec05684ab013e)) (q (w 0x121424384610906 0x17c212868f0aea 0x24e42d386870722 0x210c359892f0c02) (w 0x156435283c10b2a 0x22d4499853f0cfe 0x233c16788e704e6 0x17c40578937035e)))))) (q (q (q (q (q (w 0xee0d4845504c6 0x16fc18d84df0181 0x210c1ed820f082e 0x152c0988595155e) (w 0xe441fc89390b4e 0x239c29f893300be 0x233c1318937059e 0x2bc4c4885f035e)) (q (w 0x1b343bb81a908aa 0x24e201dc03b0fa2 0x6a449b803b0d26 0x27e07f81868077) (w 0x239c49a82790075 0x2bc1318455059e 0xee0d481af119e 0xdc421821b039d))) (q (q (w 0x113c1e083c9014a 0x186425c86a50c62 0x24bc3fd8ab90bd6 0xa441188239061a) (w 0x1f4c3868391051e 0x1bdc36186c911ce 0x24e43a987590d26 0x11542128abf0c0a)) (q (w 0x24cc49888fd110e 0x246c03c89370cfe 0x8e4301828e814b 0x8ac0528934815b) (w 0x2bc2f8805f04c6 0x24ac23181af119e 0x217a052c1a90076 0x105c4218a89041e)))) (q (q (q (w 0xed41dc85951272 0xaec2a983370cf2 0xa54124868f0032 0x10945388297049e) (w 0xc8c499805f0456 0x30e131893711ce 0x210c1ef820f082d 0x16541b3885f0782)) (q (w 0x1a4c3448a89145e 0x239c191867f074a 0x24e4131893704e6 0x1f4c3db864f0606) (w 0x1b3436186c50e5a 0x186c3a887530eaa 0x31649b8935125e 0x72a063c67f146d))) (q (q (w 0x270c05380c903ca 0x8c406383c1082e 0xc74421820f054e 0x1a4c544859510be) (w 0x1d43fd8939074a 0x17fc062847f00c6 0x24d427c80c3125e 0x9cc13788e70646)) (q (w 0x118c48d80a5116a 0x24dc467803b1256 0x98c11584551266 0x6bc0d480af0be2) (w 0x212c37b884c8077 0x26cc41b8833107a 0x8ac22a8425074a 0x25aa052c05f04c6))))) (q (q (q (q (w 0x244c1d288c30dee 0x2942ca89631146 0x2922052c26308aa 0xe941b88679143a) (w 0x8ac21280a511e2 0x1a3c28b856900be 0x118c23485691442 0xec0d480af0be2)) (q (w 0x251454c88f4814b 0x2c0c511846e8187 0x250402f822b084a 0xf7c09885be818b) (w 0x289a063c36706d6 0x19fc1a086a50462 0x18c03a8a2483cb 0x17fc327847f0606))) (q (q (w 0x6840e442898c36 0x28b42998019052f 0xf04144893d0582 0x1d443d987d103ca) (w 0x31c39686cd0e42 0x2c2c27c83a50d1e 0x137c26984611432 0x83c4a180c5093a)) (q (w 0x16544a08861108a 0xc8c54c86891512 0x17c402f822b084a 0x1a4c01d81af0352) (w 0x98c05780a50186 0xc7406840c588aa 0x1d40fa88ad0fee 0x11ec2e6860500c6)))) (q (q (q (w 0x239421584f908f2 0x137c26984610582 0x1d444788455093a 0xf2435240c78f1a) (w 0x288c2f3883b0c32 0x31c237856f0886 0x17c11584250fa2 0x19fc01d80af0be2)) (q (w 0x15bc4d940c791e2 0x83c2df84df08de 0x4c41ef85951076 0x152c4bc88590a16) (w 0x1ddc3ef898914ca 0x169c3438455084a 0x15bc51141a991d2 0x17c115842508de))) (q (q (w 0xc0c03180d083cb 0x814327847f0fee 0x6f427c85ff03ea 0x134c23084db11ca) (w 0xf2441d81e509be 0x31c4768a8d0d4a 0x1b343a887b30fa2 0xec02f822b0352)) (q (w 0x2bc06186930cfe 0x169c478845504c6 0x23cc05280c511d2 0x29c06740a5818a) (w 0x118c2b48a4e8187 0x29447b40c583ca 0x6a62c9852e818f 0x6040c280ff00ce))))))) (q (q (q (q (q (q (w 0x145453486cd0dba 0x251c4948a630286 0x314260846908c2 0x11542ca858910a2) (w 0x259c01d80af04c6 0x6f64b48917114e 0x11a44a385c9152d 0x6f41008851018a)) (q (w 0x294063896f12d2 0xec057826308aa 0x2ac18d80ce814b 0x5740d180190576) (w 0x31e1fc85bf03de 0x1094428886d1012 0x1fe20dec05f0456 0x8ac420885d018e))) (q (q (w 0x136c26984df0952 0x79602f842508de 0x211443080c70ff9 0x31e02f822b084a) (w 0xaec1ed80ab039d 0x7bc00c81a30246 0x215441b828982ba 0x1ddc36687511582)) (q (w 0x1094098837b0a96 0xb3e02f822b08aa 0x190a1b8c3f90b7d 0x152c35385150282) (w 0x1ddc3ef870d14ca 0x1d443ac86cd0d92 0x216c42980791582 0xb3c1b8885510ce)))) (q (q (q (w 0x98c22a85930b12 0x169c34381e50d26 0x7ec10281bd018e 0x134c26d81f50402) (w 0x109423784a909be 0xa241b840c780be 0x31c426886907f2 0x8ac0fa820103f6)) (q (w 0x11bc26d84df0952 0x1542063c05f084a 0x230449285a700f2 0x17320dec94312da) (w 0x2142167c54b13a6 0x17c11584250512 0xb3a1bdc37107f2 0xa24422447b8b4e))) (q (q (w 0x109427c837b08f6 0xfe402f822b08aa 0x11ea144c3710262 0x286449481e509fe) (w 0x12a413c84550512 0xdc409881d109b6 0x17c212846f09be 0xdc409881bd0b2a)) (q (w 0x11bc26f827308aa 0x6120f2c05f084a 0x1e4560828995e6 0x22dc2d482ce86e3) (w 0xdc627c837110aa 0x1b744d280f30301 0x1ddc35c86cd0d6e 0x126c4c489870ec2))))) (q (q (q (q (w 0x248c47c8a1910ba 0x16241b888b31106 0xdc626084550b26 0xdee50c813d10b9) (w 0x21b456085a715e9 0x12fe27c813d10aa 0x218456085ad15e9 0x13e425f8947116e)) (q (w 0xdc622a837106f6 0x250c434813d0379 0x21320dec45506e2 0x2c1c41b43718b2a) (w 0xdee2d385951082 0x2b7225fc59510a1 0x83c1b884bf06f6 0x11bc06381bd03ca))) (q (q (w 0xe4434785690ade 0x2bc02f8455084a 0x29413c82730076 0x7d41fc81f0818f) (w 0x152c2e6886b0262 0x1b143bb87911312 0x2b043a887550d9a 0x169c26f84db09f2)) (q (w 0x15bc4a2846f124e 0xe444b5868f0ad2 0x1094063896f1186 0xec057805f08aa) (w 0x1732063c0a504e6 0xac434f41bd8f1e 0x796337861712e2 0xdee45b85a71189)))) (q (q (q (w 0x156628d83350cf1 0x171e08881a101d9 0x215a317c51b066a 0x7d41ef813103e2) (w 0x1734355854b1312 0x1eec3c887e50efa 0x2b043aa87570f96 0x1a4c2d3868709f2)) (q (w 0x233445588df11b6 0x115406388d111ba 0x137c26d81af015e 0x7c2321c46108d2) (w 0xf7c42b81ef14f6 0x11ec4d781f503f6 0x236c2d384f90a96 0x231c345814311be))) (q (q (w 0x9cc05288cd11a2 0x2bc02f84550c86 0x11a426f84db035e 0x165441c40a588c2) (w 0x31c46e88d9018a 0xee01d80a5035e 0xec052c5711451 0x3161d3803a815f)) (q (w 0x1a3a063c0eb0a45 0x190e1ca81af8ada 0x25aa359c60512d5 0x148c33c46b789f2) (w 0x1b0e2b8868e8d73 0x1a3a362c20b109d 0x1b361ca86c98ae6 0x1b5e39687e10e09)))))) (q (q (q (q (q (w 0xec37bc56d1451 0x1cb60d281c88e47 0x18c23abc5731451 0xcc2f481cf05b6) (w 0xb04519844f0072 0x17344ad884f03ea 0x1d443c689e90b22 0x2b6c27c87770fc2)) (q (w 0x2514493849d0b4e 0x24dc2b6857308de 0xe9c361868f12d6 0x8ac4b2842508aa) (w 0x1a2c251475980be 0x17c43ac896e8947 0xddc35c47598076 0x82c4f785bf0342))) (q (q (w 0x163c3ac4377884a 0x1a7c06386788d73 0x16fc0f583b701d2 0x129c26f8213084a) (w 0x1d5c23740c788de 0x7941bb82ee876f 0x11bc25384db09be 0x1a3c42f856d0ae6)) (q (w 0x17c21283950d86 0x7963ac803b0be2 0x217c2b68573018d 0x8ac361868f1266) (w 0xe9c19d805f084a 0x109437b83b6818f 0x1b0a1bbc4db00be 0xddc063477f8752)))) (q (q (q (w 0x1ae401d85f103ca 0x1a242d38a94818f 0x55c473892b0646 0x1154131885f02aa) (w 0xeec33c41578262 0x163c0ab41e5877a 0x31c3ac803b015e 0x31e1d486c8815f)) (q (w 0x55e21284a9076d 0x239a1bbc3231511 0x1b0c1bb83b78b1e 0x1d6401d8263074e) (w 0xaf45574377815e 0x152c1ef8a5f0262 0x1f843f4877712f2 0x1a1c3ca878d0f2e))) (q (q (w 0x188c1e386a4877b 0x1c64156863b0953 0x1e2c1f683e50f5a 0x1d9435389790f9e) (w 0x126c3e887e50ebe 0x164c2c487e10f96 0x19fc2a587770ef6 0x23f449886870d26)) (q (w 0x1e562d6858f110e 0x74c2e684f91269 0x164c24d47ad8b5a 0x6a23b0c7610fa7) (w 0x144c41480190036 0x1f2c3bd8a650a16 0x1a4c3d686ab0fca 0x23f449886870b5a))))) (q (q (q (q (w 0x5240a28131110e 0x1d9428987d28353 0x1c643bb878b14ca 0x6a43c683bd0fc2) (w 0x23f4443891b0f2a 0x1154115858f1262 0x2bc2d687590be2 0x130425386c302ae)) (q (w 0xe54347857308de 0x17c212803b06ee 0x55e2c7892a815f 0xddc1ca86c3015e) (w 0xec37b87590076 0x6a65158678815f 0x1b0c1bbc58f1271 0x1d6401d80af018a))) (q (q (w 0xea404b8198815f 0xea434743bd8ae6 0x1dde1ca868e8e33 0x233a3bdc3a10d1d) (w 0x2bc3ac87958b1e 0x2be01d80c50d86 0x217a1e8c3d707a1 0x7d4109847b0296)) (q (w 0xcb4473827f1462 0x26dc22a8ab306b2 0x11ee212805f0456 0x11ec3d6c3d905dd) (w 0x24e448d893509f2 0x1b0c3ac86b91256 0x2bc3bd8573018a 0x192201dc7230076)))) (q (q (q (w 0x18dc18286a70692 0x17ac25c85e8815f 0x11ee01d8952818b 0x125235cc70f0515) (w 0x15d434747238056 0x1f4e3f0879c8eb3 0x20a61ca815506fd 0xd14429c6670bb9)) (q (w 0x1f2c39587a111b3 0x1cae3ee87d70e86 0x178c333852b0689 0x19fc390879d0bba) (w 0x23c630d86010472 0x15d24b8c5690d1d 0xa424c3c46908c2 0x27ca4d2c60500f2))) (q (q (w 0x1f7a0cdc19b033a 0xd24326419d8fa6 0x17e23efc6a70fa7 0x1c0b649b38ba6) (w 0x287c3d049b78012 0x2bea4e9c5e30d4a 0x15824f4c32d15d2 0x28660b089ef8a3e)) (q (w 0x1fe24ebc9d70a59 0xaea50ec07900e6 0x5fa50fc3d307b6 0x1a042964a218dce) (w 0xcbc12e83569447 0x17c1c04a258562 0x8c41af4a2780ba 0x28de26e86409467))))))))) (q (q (q (q (q (q (q (q (w 0x17da522c99508f9 0x1f2c3db4a498ba6 0x29762db897a949f 0x1e923d0c7cb0f41) (w 0x27fc2ed47cb8f2e 0x1f7e34987de94bf 0x1a92048c0911471 0x186c4e94a638c36)) (q (w 0x11dc2f149d38862 0x1e8e3dd87a294d3 0x29c60cb80290325 0x193c3aaca4f0ea9) (w 0x293e03b84fd0902 0x28ce1e080ef1465 0xd7a53dc0b70601 0x11542fc4a8987b2))) (q (q (w 0x9e41be4a8d84c6 0x2a460d183be951f 0x16dc52e8a5112f9 0x17e252ec68b0296) (w 0x47c29c4a9580a6 0x2a6633a8356952f 0xd6a54fc4fd0901 0x1afc0024ab38cea)) (q (w 0x2ae613e83808d7f 0x2aee4b6830d1011 0x34255fc30d0ff9 0x95c1ad4ad1816a) (w 0x2ba617c837c95b3 0xcb44ba82f50701 0x2bce233849285eb 0x1532575caeb06b5)))) (q (q (q (w 0xc344154a5194a2 0xc344b547ed8fda 0xc3449a4af5900e 0x9e41e84b038ff6) (w 0x1f2e3e586e4960f 0x2c2602880570191 0x2c2e4ac830d1001 0x5be0b9800f02dd)) (q (w 0x2a3a0b9c05b06f9 0x19f44e94b1587fe 0x2c5e2e985f493a7 0x25e2376c7430dd9) (w 0x29343a347439376 0x256a4ddc43b0936 0x25e2526c9270862 0xb5c12e4b198b6e))) (q (q (w 0xce258dc2290062 0x185c34f4339845a 0x11be212846e8c2f 0x114a291c4270a45) (w 0x108c22744538846 0x11462118450889f 0x190213fc22b04fd 0x184431646418c26)) (q (w 0x18c630886308c5b 0x96212ec22904b9 0x8a412f42598452 0x986114826084bf) (w 0x3a212dc22904b5 0x184c51b40e98776 0x1a7e08b89908777 0x9aa314c6090c51))))) (q (q (q (q (w 0x88c134426b8446 0x10f620d843c84d3 0x117221dc41b0875 0x107422d445d883a) (w 0x10e620d843888b7 0x18ea31ec60b0c79 0x18342e8463b8c16 0x90e11082428ba3)) (q (w 0x2842138c16304e1 0xe5c5094991810e 0x28de3428ac49427 0x1a3a4f4c38b13d1) (w 0x15ac3474ac58726 0x2c663438b18963b 0xc3a4d7c689135d 0x1a0c395430f8c22))) (q (q (w 0xae615c8a248c23 0x2962266c5b30999 0xc34527472b8d12 0x274e2ff89d2944b) (w 0x1235ec6bd0009 0x1aec00246b58d6a 0x136367804c800b 0xab206cc6d901b1)) (q (w 0x1c4c15646bb8e22 0xab638b82ac8d9f 0x126a165c71d0595 0x1d7c24d46d98eba) (w 0x1c4e3b1849a8e23 0x126a38bc7650935 0x1da4268449b8ece 0x17463cd85d089a3)))) (q (q (q (w 0x19aa38ec7c30cd5 0x1f14335475d8f8e 0x1bae3f086ea8cd7 0x134206cc7e101b1) (w 0x1f5438e44d18fc2 0xb2e3dd82ca8e3b 0x1aea372c7970dc9 0x1f3436c46bb8f9a)) (q (w 0x1ad63e786b48db3 0x1c42367c7cf0d9d 0x1f2437c47118f9e 0x1bfe3e486fe8df3) (w 0x1d2a3a3c7c90e8d 0x1f243d4474b8f92 0x163d780048ebf 0x1c4a156c7af0559))) (q (q (w 0x1e2c37447138f5e 0x1bce3c586f28dd3 0x1e1a3a6c78b0e99 0x1e2c35e47638f16) (w 0x1c5e3c587168d7b 0x1bd2381c7410e05 0x129400c46f58e82 0x109e2138018894b)) (q (w 0x62211c4230031 0x243400c474190fa 0x106620c80188ecb 0x62212c4250031) (w 0x127c00c44298852 0x1d9e4588018893f 0x623b4c90b0031 0x23fc00c478791f6)))))) (q (q (q (q (q (w 0x1e5e48a80188f17 0x623cdc9190031 0x240c00c47a99222 0x1eee47180188f5f) (w 0x623e1c81b0031 0x232c00c47c5920e 0x6641f80188f8f 0x12aa00bc0170955)) (q (w 0x3425547c99102 0x4e00984aa801b 0x3a2255c89d0f91 0x87c3a040e9845a) (w 0x1d9644d87648e83 0x10a220cc87f0831 0xe341384429845e 0x174611385d084e3))) (q (q (w 0x1da23b3c8710ecd 0x22143c34769912a 0x1e2e444878a8f0f 0x1e6a3cbc8a50f2d) (w 0x22843d4479b9152 0x1ebe44687ae8f53 0x1f0a3ddc8790f75 0x22443e247c39022)) (q (w 0x1f1e43a87c68f8b 0xe0a00cc8350031 0x1a1c26647c9955e 0x1f363028a24899b) (w 0x178a3e7c23911b1 0xac12e47d58472 0x17723f0c35b15d6 0x214c1a0481b9306)))) (q (q (q (w 0x1f743eb86cb0f42 0x8e4300861b0d4a 0x19ec531483f8cfe 0x21f639b836890e3) (w 0x1164552487f8fd6 0x22062a6854b0a2a 0x16c62da85b10e2d 0x25f22dac24b06b5)) (q (w 0x9cc2fb4885935e 0x22860d3864e913b 0xc3403984ff0526 0x1c9c3d185dc9163) (w 0x180441f83410cbe 0x198c30d82390d06 0xd41ab483f907e 0xae615c832f1197))) (q (q (w 0x23661af8b1b039d 0x143e288850f0a5d 0x1e4297c4f90901 0x238e49b8a4d124e) (w 0xd0a47dc59f0ac9 0x23fe4fd89d9141a 0xae619782b906b1 0x240e18d83150575)) (q (w 0x1a62483c1351549 0x13dc24d490b8b46 0xd8c14844f789de 0x57c076490d830a) (w 0x43c0d083310a3e 0x1c3c373890c9223 0x104415c8902921b 0x1fdc10d883a922b))))) (q (q (q (q (w 0x3d409f86be9233 0x28360c381850202 0x289609a80f50301 0x283403680650d7d) (w 0xcac1b44a0d944a 0xdfa527c135144b 0xe1c0b38a5987f2 0xfe44364a63865a)) (q (w 0x4cc0c04aaf91ee 0x1436d40f581ea 0x84083813f000b 0x61c0c28293149e) (w 0x1c3c3738737121a 0xfac2d686ae8db7 0x2c7e07886bc921b 0x18d434d858d13e5))) (q (q (w 0x2c8648586af0d56 0x1e6a591c26706d5 0x2c964b4800d0026 0x2d4593c0a70191) (w 0x2cae53188ec9653 0x6121f2c3e50d55 0x224a596c0650272 0x2cbe11082270bba)) (q (w 0x1572483c13f120d 0x2cc628b856708c6 0x2cce10d820f0fe1 0x23d259ac13b06d1) (w 0x2ce64738b378b1e 0x2424489861b0bb5 0x21c259dc41b0842 0x24dc4978b3d8d26)))) (q (q (q (w 0xf3639c83cc967f 0xeb41f882ad0e79 0x12ec019845087e3 0x1ce609281cf0a76) (w 0x1aa2232c16508c9 0x1aba5a0c2e505ce 0x126a5a1c2e505ce 0x8c2f14a0d941a)) (q (w 0x10e435f8748968b 0xd625a3c41b0046 0x29ea5a4c32d070e 0x18342ee4a7b87fe) (w 0x5a40b087969697 0xb941718364969b 0xb961728366969f 0xd9e1118221051d))) (q (q (w 0x61a002c005020d 0xa3a083c06d0202 0x8ec5a24b5180f2 0x10e422e847e968b) (w 0x183c30586a696a7 0x14ae2958b4696ab 0x1d243a7858716a5 0x2d4e55286bf15a6)) (q (w 0x1a9a5abc07908fd 0x2d662d585cd098a 0x1a925a5c6091695 0x13ac23f4acd959a) (w 0x131e26385cc96b7 0x1da25aec0390845 0x2d7e00680170026 0x159e28b856713bd))))))) (q (q (q (q (q (q (w 0x1ce25b0c1270f2d 0x83c0d84b638436 0x2d761148b5c96cb 0x12025b3c69b0d51) (w 0xa3a52ac5cd14aa 0x195c3564b6984c6 0x2bc424046ad8d5e 0x4945a446af8dc6)) (q (w 0x10d45a94b6b87b2 0x120423f80450962 0x266457881db149e 0x61436e86e30dd6) (w 0x1e430183eb0276 0x18cc35340458d12 0x2dbe39889a096db 0x44c29b476d8eda))) (q (q (w 0x2dce1c5897096e3 0xe2c55889e904b9 0x157402e816a96eb 0x145c2b48b710abe) (w 0x3d40838aa496ef 0x10ac23e4107965a 0x49c5788539165b 0x11540c284250dc6)) (q (w 0x157c2ae813102ca 0x2de628b856916e2 0x2dee2d585a315a5 0x1bac3c884c703b5) (w 0x4ec0c286dd0dc2 0xd9c57385de83b7 0x2c921b3c221044e 0x14d2263c969002e)))) (q (q (q (w 0x14da370c5170ad2 0x2b3a375c5170ad2 0x2dcc5bb49698c0a 0x29d40c24acf82ea) (w 0x2b3e5bc8ace94eb 0x2b9e370842b14a9 0x275a592c43114a9 0x61c36f89d91306)) (q (w 0x2ac45a4823101de 0x8a41ab49d78d02 0x2b3c1bb4b77845a 0x24a4454860500f2) (w 0x249a567c96f12da 0x2df648d8b798b1e 0x61c5bfc9730b99 0x2e0e07785ad1703))) (q (q (w 0x2e165318b4910be 0x1b6e32786db0f7d 0x2e1e2b286730bf1 0x1e2c0b2846d1612) (w 0x24444e18251014e 0x2e2610d89331112 0x217c2d681db0089 0x86c20b83df1712)) (q (w 0x210c36d83031606 0x221c03c833b0b2a 0x186c27c88fd1262 0x2e144738689126a) (w 0x24dc27c80790736 0x24bc49b87ad126a 0x275c59b404592d2 0x2e0c5a441db8862))))) (q (q (q (q (w 0x23b4595886509f2 0x28320edc1db12b2 0x29543ad85ab0dce 0x244c4b584f911c6) (w 0x161c2c7858d12c6 0x1e4218868106ce 0x163c4ad436792d2 0x1e40ed83670f5b)) (q (w 0x1b1a0edcb7d12d2 0x1140ed85910b1e 0x2b3c15b8b7d0736 0x29542188938808b) (w 0x181427c807915ce 0x76e4b6892912ba 0x76a1b3cb7f0309 0x11b42b041db8b3e))) (q (q (w 0x25aa506c16513af 0x2b9e49a8acf8b1e 0x35402481bb0009 0x19ec0c28187145e) (w 0x24dc37389a30d26 0x10d43cc878f110e 0x173452b841b0862 0xcec57384f914aa)) (q (w 0x1263d6892e800b 0x2df403c8969000a 0x1140ed859f056e 0x4940938018800b) (w 0x2dc423686eb0033 0x20c2022c5170ad2 0x1bac092801902ca 0x15a45b880450ac2)))) (q (q (q (w 0xddc4b740458a2e 0x10d431a8b528377 0xf452784810c8e 0x1e2c39b8a530f72) (w 0x9443f587e50fce 0x1a241ef89c312f2 0x244448a88e7082e 0x1fec30d859314c6)) (q (w 0x24c447e893710be 0x24d449788871266 0x8140fd81f50502 0xf645bb896900f2) (w 0x76e2e485cb0736 0x1ab415e86371641 0x105c34483df1386 0x298c48a89b91672))) (q (q (w 0x228c43588070ea2 0x238c4b289631226 0x17240ed858f12d6 0x1140dd8b7d12d2) (w 0x7d410081fb040a 0xe6c1ec8b770502 0x163c42741bb800a 0x80402281bb1086)) (q (w 0x2dda002c00503f6 0x1ea2022c83507b2 0x6ee4b080170026 0x76e22f85bd0ab9) (w 0x6222fc0810925 0xbe413f40198226 0x12322e5c5f90bea 0x123241ac493005a)))))) (q (q (q (q (q (w 0x44c29c448d88a6 0x232e465835891c7 0x1a9a488c51f084d 0x15ac52149658d26) (w 0x2a40e74005800a 0x4941ea8358945f 0x2c6c33b835c94c7 0x2cae09d88609643)) (q (w 0x2b7236bc6d7051d 0x55a59bc57516d6 0x5d459b8b39961e 0x2514002839b0d1e) (w 0x19dc5b14b37800a 0x49418683590ffa 0x24ac42286db07b2 0x1e427c858f0b2a))) (q (q (w 0x2404445833b123a 0x250c30d86010736 0x2cdc4748689127a 0x141cd8b39000a) (w 0x2cde26b86408db7 0x17f433a8a6302ad 0x33c0648053166e 0x26f43d780b51612)) (q (w 0xfec4e18251014e 0x1ff41ec8915082e 0x7ec102884510c2 0x251c36d81f50402) (w 0xe6c44689410502 0x160028945000a 0x117236dc4550ab9 0x2456240847900ce)))) (q (q (q (w 0x25060688027019d 0x26f604a82630549 0x17da531c26d06f9 0x156c237447b88f6) (w 0x148a2adc05d09b6 0x13ec2e64b3981ce 0xbec0604b53840a 0xe025b1c1ed03d6)) (q (w 0x14454a4b7d865a 0x2e0e0168766952b 0x15825c2c27d1415 0x662505c15b1416) (w 0x10ea5c4c193009e 0x97221dc6b10e8a 0x34a5c5c35b15d6 0x1a6c4f94b8d814e))) (q (q (w 0x1ab435584cb0c6e 0x2e3e4c989b90a92 0x105a5c8c31b082d 0x269c1be4b9387b6) (w 0x17d401d85f6972b 0x17a25ccc633172f 0x2240c84b9b8ba6 0x174c2f34b9d822a)) (q (w 0x25e25d0c619173f 0xbf45744ba38d0e 0x5740b1876695d3 0x2e9e28b8560974b) (w 0x2c025d4c27d1365 0x2ae20b9c32d02e6 0x16c3b34bab82c6 0x1d9e1bf837d01b6))))) (q (q (q (q (w 0x18cc5d6c5d3172d 0x2ec631a86a6975f 0x220409b81410d7d 0x13425d9cad30936) (w 0x264c31a8457099a 0x2ebc35344cd9372 0xd261a4864689a3 0x2ed610a8903082d)) (q (w 0x2ede01580310191 0x2a7a586c5691619 0x1d4423f4bb980ea 0x297e52f852c9777) (w 0x2e9a5dec9930a9d 0x50c2a74bbf82d2 0x2f0e2e986789783 0x2f1629a80370a6d))) (q (q (w 0x28e25e3c39b1191 0x10745e04a39811e 0x14f25e4c68b083e 0xd7a222c123088a) (w 0x9625e5c39d049a 0x84c0c94bcd85b2 0x110c29c4bcf8746 0x2f4e231849097a3)) (q (w 0x1062246c8350919 0x21f43c044198246 0x108420d8a6c906b 0x1ae635c87a690fb) (w 0x1e9a465c39b1195 0x2f561a28a6d8d96 0xd625ebc1f5039d 0xc8c59a4bd98736)))) (q (q (q (w 0x844049819097b7 0xe9c10c81928423 0x2f7e23189e497bb 0x2f86484867b1675) (w 0x2f6a5f1ca1b0eb9 0x19fc3ae4bdb87d6 0x1a24210841f0646 0x286c5e38be58d26)) (q (w 0x21f411c8bd4978f 0x157402e855e90fb 0x245a5eac5170ad2 0x40c296877317ca) (w 0x2f9e33e841b083e 0x17d413d84e10c81 0x14740094be98bf2 0x27942b0856309aa))) (q (q (w 0x14402d856b0926 0x2fae22785ea93cb 0x295a5f6c05b0ac1 0x26143234bef80f2) (w 0x2fce315825897e3 0x243c40c8ac1115d 0x2fd620e83a7074a 0x1ab45fbc6330bf5)) (q (w 0x244c5f288c897f3 0xe9c40c4be58736 0x11e45718b3a97f7 0x106c20e89090bfe) (w 0x2ffe03a818497fb 0x107c20e8bc71781 0xe8c1524bc78d16 0x160429b43a38106)))))))) (q (q (q (q (q (q (q (w 0x300e191871c9803 0x14da602c51b084d 0xb743184c078a36 0x302e2e985ea9813) (w 0x244a606c2db0c61 0x23e448485ff17c2 0x23f4319856f175a 0x260c3f4858f0d4e)) (q (w 0x10742a487791436 0x169c470868b083e 0x244c48b8693120a 0x23845e38bfa97c3) (w 0x245c4898be10d1e 0x2f9454d8bf4978f 0x2f8648b890511c2 0x2f844b8858f11f9))) (q (q (w 0x2f1c480890511f2 0x24243008b3a97c3 0x2f4408884189677 0x268442d84651676) (w 0x1e7441e87e30a2e 0x1f042ca871d11fa 0x1a4c191867f17ce 0x206445788c90d12)) (q (w 0xe9c1d2839b122e 0x24144708421083e 0x1a3c5e389010ad6 0x2f1c4808be10ad6) (w 0x172c4f285f88833 0x2754356483d88c6 0x106620c891290b7 0x243a470c5d31079)))) (q (q (q (w 0x28c0e244198832 0x275613a82a29203 0x179a4f2c2730701 0x19cc59dc5eb179a) (w 0x2f3613982a2978f 0x2160ac8085032d 0x2f862e9824f0bd5 0x241447e858f1225)) (q (w 0x2f9e01d856097cb 0x65601680370329 0x282e02880531415 0x1b0a5fac4a10b85) (w 0x19d41c04bfb872a 0x2f960528be4981f 0x3046126810b06b5 0x9aa609c097032d))) (q (q (w 0xb5c12c4c158dfe 0x306629985ea982f 0xdaa60dc1031351 0x5c3c54c1d9362) (w 0x24ce4998013001a 0x42e085811b0f15 0x158c2af846d1221 0x42408a878a9223)) (q (w 0x30861798640983f 0x27ca4f5c31113d5 0x962611c3e307d2 0x174c4ed4c258072) (w 0x3dc08286be984f 0x1a2c4d883689853 0x30ae4c989990286 0x6ee4b0800d0375))))) (q (q (q (q (w 0xce606f834b0671 0xd2e27d81fd0b99 0x1be40a68b230485 0x1be650787150d7a) (w 0x25f24b0c6010bb9 0x163c4434c2d9436 0x1d72618c571185f 0x143434385a7185a)) (q (w 0x20ca3aec227044a 0x9cc1be48338b2a 0x30ce22a854a985b 0x27a41ac80db0e81) (w 0x226410f8b06986b 0xe2c196805b186a 0x221c0928832960f 0x222c44786930eba))) (q (q (w 0x1d0444981690cf6 0xd641ab80db04a6 0x229c1e882bb13d2 0x2c1c1be83f707e6) (w 0xe2c1968899043e 0x298a3a0c1311146 0x22641e8483387ee 0x87c1c5874105ea)) (q (w 0x165413e8018843f 0xe04447858f110e 0xcb410f874106b2 0x177200cc8a30716) (w 0x15c454b421f8c36 0x298e0ad85608e83 0xa9a2dac1270b69 0x9e45244a9780c6)))) (q (q (q (w 0x278e4f1854c9493 0x61a583c5df1125 0x282c0cb4c3580e6 0x30de33b835a9417) (w 0x269a61cc14306d5 0x1a244534c3b85e6 0x6ba61ec01910ee 0x12e42274c3f8742)) (q (w 0x228c2b48c2e9883 0x30be447839b0d1e 0x89433e850d0e39 0x30e44074c43844e) (w 0x163c622c8870d86 0x6443b82250446 0x223c617888b187a 0x186c2ee87a70e6e))) (q (q (w 0x228c33d8221044e 0x1a4c6218c44988f 0x1f8c39b839b114e 0x21dc11282230fd6) (w 0x222c61e88a30032 0x169c3534c43985e 0x229c624c693188b 0x222c4478c43187a)) (q (w 0x311a621c8a3185e 0x18cc5d688930736 0x221a621c88f1886 0x17fc3ae88830ade) (w 0xdaa3aec6930cf6 0x224c26887eb0e6e 0x30c440781430eba 0x894111839b0d1e)))))) (q (q (q (q (q (w 0x310c61e801910ee 0x222c2d388a30d26 0x227c453888f185e 0x17ac25c830e8033) (w 0x186c597475d8bd2 0x2944434c2f9126 0x30f626e846e9863 0x18cc3234c438bee)) (q (w 0x1f9c5d687b9188f 0x19fc3518b2f09a2 0x1732597c01910e6 0x29044ee854b02ee) (w 0x309c3f287e908aa 0x1814449886f09a2 0x13e42d38b2f0bfe 0x2cba625c89f114e))) (q (q (w 0x2cbe27c88a70b4e 0xd141a08c4b111d 0x19fc4c189fb0442 0x312e112801910e6) (w 0x312e6258b0f1105 0x64439867f185d 0x203c6258886985f 0x2c1a625c3911862)) (q (w 0x15bc29c8bd10856 0x2d42583c2270442 0x227a5a8c2210446 0x2c1c441888f165e) (w 0x2c1e00c88730cfe 0x224c45385a709a1 0x2cbe447889f0bfe 0x2f444498601113d)))) (q (q (q (w 0xe945874bd18ade 0x220c5e8886f189b 0x1cdc3f58b07165e 0xd141a0836b01de) (w 0x203c62588770286 0x88c38e850b1862 0x19fc1138221044a 0x27ec443801910e6)) (q (w 0x1a4c45342279306 0x2cbe5028704960f 0x21da113cb07044d 0x89411183911872) (w 0x203a43bc2270e5e 0x11ba43bc877074e 0x21dc3614b0784ea 0xf7c5ca4bd1910e))) (q (q (w 0x30725cac63304e6 0x1c4c39e83ef0286 0x18d42c4859303f6 0x169c62489790b9a) (w 0x21ec15582a90446 0x1e3c3bc872f112e 0x13e45e8880f0fc6 0x89c5878883111e)) (q (w 0x229c44f888710ee 0xdf2113c88f0b1e 0xc7415242a98666 0x1c4e36583408557) (w 0x2992113c2271145 0x21de5ac84c30cc2 0x89e1138687114d 0x21ee21580ef0a71))))) (q (q (q (q (w 0x19fc1a280ef0a6d 0x145c11082251146 0x21cc113888b0ad2 0x110c5e940198032) (w 0x18c44188a3185e 0x884111828f16a2 0x89c4458569113e 0x6439387a30e16)) (q (w 0x23841ba89b28033 0x224c441856708c6 0x64300860512e2 0x89c44588990502) (w 0xe944b84019913e 0x6443782271116 0x64052880e8033 0x228c2c7888e8033))) (q (q (w 0x19e200cc019110e 0x79407481a50c2e 0x8865f2881881d3 0x3022111c4210ba1) (w 0xe2c0b94225897a 0x89e5e4822082e7 0x2f7a085c11f0215 0xe7460844218ad6)) (q (w 0x17461d086c2873b 0x1f52407c6891219 0x1a2c5e047d58d06 0x21be34288fe9033) (w 0x1f3a439c68310f9 0x19ec56647cf8d06 0x13362d984cc90fb 0x278a441c68b1839)))) (q (q (q (w 0x127428348878d0e 0x129c2e245078a12 0xcc41ce45098b82 0x170628d8b70873b) (w 0x13322e2c6871891 0x36c4f744cd89da 0x161c2c6849a9117 0x6407c8b1e911f)) (q (w 0x2874530881c9127 0x22661208344912f 0x220a21dc0190875 0x223a44fc9991326) (w 0x64342852d1852 0x145409b854e9147 0xd1453685de914f 0x26ac4be48ff8d06))) (q (q (w 0x20c213490d8302 0x8a433b802b0fc2 0x26ae0a181828fc3 0x2d1a4abc95716bd) (w 0x640c3818501aa 0x278e09b854c81ab 0x16e638887890b71 0x194c217861d0bb5)) (q (w 0xcac1b5461d8cca 0x47c29b4789828e 0x15c41cc85b50cee 0x27be211853a8b6b) (w 0x28762d685a9128d 0x287443085a710d9 0x47c3f089ee943b 0x165440347e18452))))))) (q (q (q (q (q (q (w 0x296c43849ef8fde 0x298633b853694b7 0x2b361cc811f06b2 0xe6415283a30fc1) (w 0x6622dac24d0b6a 0x16d214ec40b053a 0xe642b8829d0b82 0x103c0cc429d823e)) (q (w 0xe6408f829d0532 0xd6a14cc571159a 0xe6408f829914c2 0x80c418411f8ae2) (w 0x7f43f742998fe2 0x193214cc29903ee 0x2ec214ec2e305d6 0x1f3a175c6610cb6))) (q (q (w 0x1f4c356440b9306 0x12cc30f89f2881f 0x16d600c85df0bba 0x1f3e09e85b7110d) (w 0x27ca3a7c74f08b5 0x1f4e00c85af0b66 0x14ea3f0c3251315 0x12bc2e6498b8ce6)) (q (w 0x66e00c819a94c3 0x1ad2358c0190d61 0x6428746b58032 0x1afe00c86be8a1f) (w 0x1af2552c0191549 0x6450746bd8032 0x1c6e00c871a941f 0x1aea38ac0190e29)))) (q (q (q (w 0x6436746bb8032 0xab600c82ac8d9f 0x27ca440c0191101 0x6408349f38032) (w 0x14ae00c852a820f 0xfc2566c019168d 0x6448343f18032 0x2c7e00c8b8e920f)) (q (w 0x308a5a3c0191765 0x646144b518032 0x6600c86f896bf 0x208237cc4eb13e5) (w 0x176a5b8c5690ae2 0x207a5c7c9f3085e 0x24d25d8c92b0ada 0x9a25d9c82b0ae2))) (q (q (w 0x7625e0c6bd0e02 0x283a021c1d70086 0x2dc45d841d78d7a 0x2f264d383809763) (w 0x22720d7c3a9035d 0x6c40e6489d8ba6 0x1ec35886d097a3 0x90c35e86fa80f7)) (q (w 0x1b462b58ac48487 0x1932207c4f9081d 0x169c35646fb89f2 0x1a2c0a1890c97a7) (w 0x3400987c497bf 0x126a5f2c94d002e 0x115c23c4c098d7e 0x73a60ec4eb1823))))) (q (q (q (q (w 0xd120efc1cd03be 0xac1504c238472 0x3ec4214c29854a 0xb7416d81ce985f) (w 0x2ad61158ab49863 0x30e636c87830b39 0xd041a180210485 0x90e1c48ab08043)) (q (w 0xe2613a846d0bf1 0x2ac62d285a115a5 0xe0c1bf826d1505 0x19d41df4a838726) (w 0x50c1b44c498cda 0x17f2625c3230d16 0xf0c4f94c4f84fe 0x314e029846e98a3))) (q (q (w 0x116a62ac2390525 0x66262bcad30e96 0x61262cc19701b6 0x40c0c141f983f2) (w 0x188e31189f298b7 0x227a35cc6b90bb9 0x50c2a54c5d8286 0x1d3e35f874e98bf)) (q (w 0x2a061c284551501 0x2062630c037089d 0x179a631c36b0cd2 0x1532632c5e9184a) (w 0x16c13f4c67828e 0xb1416485dc98d3 0x4240a782108593 0x1c4e38987ea98d7)))) (q (q (q (w 0x2fb2636c0790525 0x2e5c4a64bed80be 0x1c02309c6150c26 0xeb44f946158d7a) (w 0x31be08c8192929b 0x26bc43fc9b110fd 0x8e4341834098e3 0x317e2d38c5e98e7)) (q (w 0xd0263ac0f31811 0x10c44374c77864a 0x1aec3d54c798206 0xcd40ae85c68f57) (w 0x12c424045c78a36 0x98c1be44f389e6 0x31f603c848098f7 0x31fe38a82671549))) (q (q (w 0x1734640c58909ed 0x4dc0a086be9907 0x321e0368aa4990b 0x322634b83c30d49) (w 0x1c52645c4ef13e5 0x241c1b44c8d8c6e 0xfc6314c8f96a2 0x1bf2631c1430082)) (q (w 0x14f2648c2690d9e 0x5345524c93805a 0x31be10c8c6e992b 0x60a64bc1051549) (w 0x1da264cc0650282 0x1afa64dc121021e 0x132c4b24c9d829a 0x126a64fc5b30a92)))))) (q (q (q (q (w 0x9aa650c6bf0b16 0x328e147829305c6 0x257a652c0730525 0x83c4314ca78c8e) (w 0x7c23a843a9953 0x7c23a89ba9957 0x11d62a781830992 0x11d2656c1a303d1)) (q (w 0x14b4258897d0af2 0xab439d44758a1a 0xf6446c43cf879e 0x30221ccc399022e) (w 0x1c52219c43308ae 0x8641cc473b982a 0x17e260ac84f0733 0x8ac15d4caf84fa))) (q (q (w 0xdfc1c083f307ee 0x18343e04cb18c26 0x132c3234cb38c1e 0x1a6c1f24cb58986) (w 0x74e0e985cc87cb 0x32de34d83ad0d55 0x1c5265cc4c30b99 0x2b4a65dc309060a)) (q (w 0x31da65ec5970b16 0x1c0c1354c778786 0x305a381c4570936 0x8ac1be4c178062) (w 0xc341034cbf845a 0x1164034847c9983 0x33160ac87969987 0xaea512c1471449)))) (q (q (q (w 0x184c4e142bb8c26 0x28b63098a2c9387 0x28ea3e4c6130f91 0x184c1ea4a3b8c26) (w 0xb0630982c087ab 0x287a1e8c61307a1 0x184c0064a1f8c26 0x240e3098902801b)) (q (w 0x5a009c6130025 0x184c5da40178c26 0x20f6309883c976b 0x23824f5c61313d5) (w 0x184c54148e18c26 0x184e3098ab49507 0x193a55ac3290f81 0x18f6323863d060a))) (q (q (w 0x2ad2663c14f0f2d 0x27444114ab58d2e 0x332e10c88469993 0x211a666c1630705) (w 0x333e41188d30732 0x16e21e6c6bb0799 0x16e65a889f307c2 0x1aee00680170f75)) (w 0x668c0170f2d 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8412530502476195242009),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,231980319633811849511895247523618401842687926962634756),(16,419247151880939454853230208444748456411142),(29,13356032097),(33,86441664369572614550798343),(34,101167217795100),(36,125358553464929),(38,125730867955240634914242567),(61,178283314408939000453610389508),(66,65289410679070554162667655),(69,6789194545579271790725),(72,65289410679057909577621637),(78,7379454324941129851014),(79,10330415389651463372805),(82,1745049),(86,89464237222577360865640456),(87,2576168112700828905866535981408297),(97,62870636653085369849487502),(98,125909249663140),(99,13490266265),(106,5679282685921314877181950060199942),(107,3449129),(108,124824616366432827151122451),(116,68312057260491605282103451),(122,10330559504839942021139),(131,983009019136208714960300400665),(133,815235655193903188),(143,117110136447129),(171,963886876879233110),(183,963870386419859607),(185,104465887043719),(202,7969880750134456926341),(205,2150128559605231334346751075393563),(206,3137893),(211,3023145),(212,1017936125426548911),(215,14429790361),(221,119860593524848),(222,1873550777608962080),(233,106389051217820016693207063),(235,262463237744553761983627837444),(237,7969961829225025052831),(239,8228094621026117386380),(242,124258908332187),(252,10330316306611169271816),(264,55616823417926319323906193),(271,881451091183207301929778298916),(272,548888),(273,27112800355),(274,1941645),(275,188022327369783),(289,846777347407683748),(296,828761848849604741),(300,810742502202318980),(301,1026919682631073957),(302,1026915284316102788),(303,1026919682362613892),(304,1026919682631049348),(308,1324083581899038726),(309,1324087980348203014),(312,100616656642183),(319,819750800968704134),(324,1481701871268839432),(331,6936696435076882399379),(332,711654512695975969),(334,13577312602188096593959),(340,855786745887121574),(341,828755251309977736),(342,1806001728584532012),(347,14430150837),(348,8412562077158187901096),(349,102266259734690),(352,125909249654980),(356,107598678058756990325727277),(357,128452353101016640017170444),(359,29319919505397767626555414),(370,93696104699460627078701094),(373,14093884491595489370191),(375,954848891298914388),(378,828762948898250902),(391,1067465274222256264),(412,837771247731761301),(415,1387141674136010772),(420,14130714927699797540944),(421,12986944728737324982289),(422,12618104419006816870422),(434,1396149973036613654),(435,29319919473846178935914504),(438,6715326459403781218327),(440,85770296492129),(443,116556689285217),(445,963862685744357416),(452,124259243729031),(460,1026920232118362265),(462,1031423831812808851),(465,792726454291079303),(473,65892360838755939798630540),(475,954863184950075446),(477,16040648878),(478,905316444572688532),(486,32038784983802034472189980),(487,37480611392548597035008028),(488,103915996954786),(490,851279847053607069),(498,14093884494344268242975),(504,38085074311364760144543774),(517,1032535084037082625523725967380),(519,2576145827361938038853907807453232),(524,1491011),(528,118211258949768),(529,887298196832829572),(530,896305396087570564),(531,950348591616016516),(532,124804368744580),(537,144294679154210597108698960016868626284550),(540,11953868503918762827780),(541,247610980104290664207699984388),(542,11953940565911115702276),(546,972894630990553221),(551,954875284611965060),(552,1026932878649892996),(553,1026937276964839556),(557,1468216364308684806),(558,1468220762757849094),(559,7969930299079226695815),(562,7969961829224622055559),(567,963883583378350214),(570,31243389005767659499948718497799667717289587949588),(573,130857051938942),(582,68916741666351189388239046),(589,15053020595190753755202),(591,923326993851793540),(593,26297162157928486757777430),(594,932334193106534532),(596,114852565098911132782338093),(597,119860593524899),(607,85770363707489),(611,119860593524862),(614,15237582624165011775561),(615,6936804533563641110676),(616,115460864954007075964067934),(633,12101532540046194319368),(635,123314603042287727034376258),(643,14027391120),(644,14967029918),(647,262468981064678267941168398340),(657,981902380739747986),(661,2804229396311583113222),(663,99136086640987943144554504),(677,1540282755446259734),(680,28412966809682178847457288),(684,1126024165952250003),(685,122608969900183),(691,118211795820694),(705,3121495),(706,9224371956382669463709),(728,122407650373614628820762655),(730,32519705027659348935003224510071125509804759826468),(732,144295676237479092629783422816950273032236),(735,64684874009295898050478222),(736,118761551470739),(738,14093884498193632993367),(739,959367336615452819),(741,1017922379652071558),(744,14295670937),(776,115154169283443240294711316),(777,102266125492391),(778,1328598175166021636),(779,16846110906),(782,107598567378292547061915721),(785,20771479616327491572077834781940203566),(788,13429788191944442740780),(790,15906668748),(791,7859137221553789517971),(792,15906472108),(797,1648379043718479918),(798,7464832944337904382841231724101673),(800,16040706222),(801,14429905049),(810,689132665060360244),(821,128150638416193211930918962),(824,756690507694612520),(844,14093884494344268505150),(847,99517748977817),(854,1720444884026638398),(855,10367538587771379154952),(856,1751936540138848260),(857,68176767950889),(858,1769950938648330244),(859,68176231145545),(860,2353026940507877404979661744947236),(861,8043708269823003770934),(862,1823994134176776196),(863,1842008532686258180),(864,7748447747163028619411),(865,14295695513),(866,725166961449730076),(867,103915996545052),(868,13490389145),(869,3547445),(870,13490380953),(871,1769972931565568044),(872,118210990366889),(875,11474343210751126437896),(876,14352044320389790793794),(877,999917878962176071),(880,14430150852),(882,3514649),(883,3547417),(884,3318043),(885,14430150804),(886,3547423),(889,3318049),(890,3350817),(891,1761433),(892,17614238560735380151456110419145769004),(893,111225344864159682557190192),(895,3252519),(897,144294679154188313281223648958407906746374),(900,2892073),(901,3481897),(903,3547433),(904,14499618272979467206722),(905,14130728411007197528100),(906,1783483730447679532),(907,14942340130748496445506),(908,14496899225),(909,1842030525603495980),(910,126035018231867610875183154),(911,1932097572764778528),(913,7969930299079092641925),(914,3121461),(917,38387896201690914952200230),(918,8080520668986331078804),(920,3137847),(923,3547447),(924,564565040962561218607280554141),(925,32038674285319895036256262),(928,959382182505652377),(929,2576175541550174941234547688718396),(931,3252549),(933,3252551),(934,3318087),(935,23576710133423741717233668),(938,3023177),(939,1646745),(940,963886881913110680),(942,8449626700441172869256),(943,3252585),(944,119688268305301608539471938),(945,3318109),(946,80273342496875),(947,470472832268456841484048564264),(948,1026900988382969956),(950,38388006895662306659917849),(951,3449173),(953,3514709),(955,14497013913),(957,14496997529),(959,14295572633),(963,900800198816596040),(964,11437512798288398827539),(965,954843394345042004),(970,954862085438447668),(971,80273342496892),(973,80273342496894),(975,2810165),(976,3449189),(977,3481957),(980,80273342496880),(981,1643872141999194156),(982,125351037247573),(983,963850593599782998),(988,3481969),(989,819735405523927094),(992,124826092412252981700476978),(993,684627416702812184),(994,80273342496864),(995,810728206269186100),(996,855785096552480918),(997,2924825),(998,4169450589554852831249),(999,115465033918161135172050969),(1001,2576128491667288936085707345477676),(1002,107598382910851808959569961),(1007,2576175540341064627155384631164976),(1008,93091568137790504703533081),(1014,684626311486185496),(1031,14093884489946423025695),(1036,12617964804669589348377),(1037,126034796825896133218549796),(1044,855784546461016217),(1049,828762948696924329),(1050,12654997893409333985302),(1054,1017931726776090792),(1055,4612194980714644938793),(1065,107598678076773038303895588),(1069,38387453493361538668937248),(1079,15384967400829514850324),(1080,14020088513050473963580),(1081,31435797854053563319525396),(1083,63477777053699592938987387461638414368),(1085,972894631593811989),(1086,940942028867007175288410374204),(1087,948365437604033328960510550038),(1088,8052963399303364416785811996065796),(1089,103374594981762691779313686),(1090,314472436758544967143413702678),(1091,115465033918161135642271766),(1093,972895730300788883),(1095,15053020599039514230850),(1097,14942159953224739758086),(1099,900803498021822473),(1100,93091568209844249846513669),(1102,130857253134505),(1103,15237433991081509568534),(1104,10957874945921974403120),(1105,56494339996462971996124668918069895174),(1107,12618104419006816657427),(1112,279807093712985176152765308945),(1119,10330505466592283009046),(1125,103366241173637),(1132,564557484216872355952596328596),(1136,1031442525658202280),(1137,7969952822025031950483),(1144,124523971615287521317396521),(1149,968389381894357087),(1151,257522057164172478927826354196),(1152,56825417187140972093513861),(1153,102266460979345),(1155,14647012062339038109700),(1157,14093884494344469831742),(1158,292182262238226981049451331604),(1160,8191327264454925795460),(1162,6653437518338606477285825278672921),(1164,819743646491574288),(1177,981901280825409620),(1184,7674638256168252850309),(1190,2150158270771006118244577354039340),(1195,1026940575633997924),(1200,881448370989410184924271812644),(1202,14093884498194169970782),(1204,125351372595241),(1208,14430150840),(1209,2892057),(1210,855785096552554646),(1211,6936804533563372576901),(1212,14093884498194169839678),(1213,14093884498192558907423),(1214,12618104422856248696854),(1215,6383316631413488566420),(1216,1720444882952806462),(1217,3416421),(1218,3023205),(1219,977397681265107096),(1220,12618009843414641926169),(1221,124808865546388),(1222,11363577188362450542617),(1223,846776247694598292),(1224,905324691983769735),(1225,3383639),(1226,2810185),(1227,1481735960290443286),(1228,3383607),(1229,2547993),(1230,292172589650934328110566522900),(1231,292179541232660548004851425302),(1232,14093884498192760234015),(1233,3416445),(1234,89464679944432381115809817),(1235,15973376166),(1236,10330568524683647590420),(1237,10330568524683177787400),(1238,10367601645863683375126),(1239,12655038443398636167190),(1240,1540282755446104086),(1241,15369552038),(1242,11437512784544503603222),(1243,963857191877664901),(1244,3383679),(1245,2150183033198643116711202311913476),(1246,7416419876731041751079),(1247,7969952822025367224453),(1248,93091568025196665124397081),(1249,105014904504479),(1250,7969822189595405762696),(1251,977380080823631924),(1252,119307279958088),(1253,119302649348120),(1254,119303454654488),(1255,277332120402534598015944507438),(1256,88520954478622),(1257,309521886228262385869476298788),(1258,828755251175686279),(1259,972895731106103431),(1260,3416405),(1261,124258102993065),(1262,3514721),(1263,972895731106521238),(1264,14056950439162633568278),(1265,103367511432038389123325971),(1266,828762948696875158),(1267,57429843203460139597349006),(1268,103366375415941),(1269,102266461036706),(1270,972894631259349140),(1271,85771571437584),(1272,1855536379099480096),(1273,262470492037476332793191841836),(1274,846777897163399315),(1275,959370087072440467),(1276,828761849185149076),(1277,3416373),(1278,25692699239112873404039188),(1279,2924885),(1280,2353017036080758018233946767392788),(1281,130855172759721),(1282,15237542059880044871702),(1283,725165861937872926),(1284,101166412488840),(1285,534855083523314630902685024391),(1286,972895731106177159),(1287,1819512527466643500),(1288,828759099801927815),(1289,99517413531784),(1290,945889557857612051978509598742),(1291,828758550046359688),(1292,972895730301067411),(1293,3514711),(1294,117658348167263),(1295,103915527094429),(1296,15975024496765919461384),(1297,12544240880419607183380),(1298,11437512798288868728851),(1299,896317493198864519),(1300,1769625),(1301,16846151855),(1302,1031448573777641605),(1303,7564011834922329342097),(1304,846777896760828064),(1305,828761841332428821),(1306,2531625),(1307,11363577185613537116185),(1308,65288783422205409042309253),(1309,1031448571629871240),(1310,1031448573777617060),(1311,1017933926403367090),(1312,3449175),(1313,1769653),(1314,12654934849062871531528),(1315,11363716799950899028004),(1316,130857253134511),(1317,12416524312),(1318,1026930674525446213),(1319,11437512784544503373843),(1320,14130737436900431904790),(1321,3449161),(1322,257520848090832965900827885576),(1323,257520848090832965900962103304),(1324,828762948696793238),(1325,63145550647122476797166260155119534116),(1326,4686035992510107934751),(1327,2353026940507877405000005461770260),(1328,1585320401457225760),(1329,7969961829224420925593),(1330,12618144956902162448454),(1331,2793801),(1332,7220825053633943386419414843031561),(1333,11437512784544503603238),(1334,2924853),(1335,2695479),(1336,7969822190145161576581),(1337,107598678076773038304157764),(1338,1337586683192983560),(1339,1126024165750956215),(1340,2810167),(1341,71937838568131166416920721),(1342,391227440384182357521179516953),(1343,89464348029142593159110694),(1344,846811137941312940441556729943),(1345,7010587001310781128854),(1346,83569393967128),(1347,116558433886232),(1348,828761848245624980),(1349,12617996332616766767159),(1350,15167184935),(1351,855785096552530095),(1352,75564874335441879278280861),(1353,12654997889560707645462),(1354,15167725703),(1355,828759099802157065),(1356,1022420481855627428),(1357,3514697),(1358,2695465),(1359,99136086640974748669059080),(1360,12987016787982039646225),(1361,810733700538114069),(1362,1787965337157812228),(1363,15975263202941212065817),(1364,12416172084),(1365,99135643779503741924089881),(1366,10330361346455935041553),(1367,105011816611870),(1368,119687567288493311217205314),(1369,1022418282630906004),(1370,1022576255735541137062188507191),(1371,1026919679476473908),(1372,828762948696719495),(1373,79173293318185),(1374,14094172729670101811310),(1375,7895855044022208176169),(1376,99136086609449551411879961),(1377,6936818032816711508108),(1378,14497013929),(1379,1026930671908069381),(1380,7010609525905987731601),(1381,900811739527299112),(1382,25390246441303524251942918),(1383,7516987477),(1384,62870636594538024132477063),(1385,14610298737421724516418),(1386,1769655),(1387,7010609525906457485457),(1388,8449437547608159715461),(1389,12618144956902162473030),(1390,963856090553655382),(1391,2531609),(1392,1391629878721413128),(1393,2924873),(1394,841892318282196381833751724052),(1395,14227996769),(1396,1076461478293684399),(1397,828761849185280148),(1398,11363577184513824161817),(1399,38386530966984125631946777),(1400,3481929),(1401,972891882211311751),(1402,79173159100457),(1403,85770229260373),(1404,6936696433976766767237),(1405,103366375415972),(1406,510092958781867370335249203336),(1407,756683907134595081),(1408,104465887043734),(1409,954842291477291049),(1410,10367592616121956859924),(1411,7896134315035445239975),(1412,6494006103054195196039),(1413,1026899886588960809),(1414,122060220833942),(1415,14295834808),(1416,1031448573777313925),(1417,900805695770468424),(1418,828762948696924319),(1419,15973785798),(1420,14093884498192089202719),(1421,125355601207437),(1422,14430052536),(1423,37726427271556092952993696872520710163372324667436),(1424,68916557090809215412502669),(1425,93696104699460626541625351),(1426,2109620691987628867296612329979912),(1427,53199119357155448965939336),(1428,435807185773826451725500874887),(1429,7895918079571503816727),(1430,12101951378659562012680),(1431,10957897434779428896790),(1432,122060220833993),(1433,88521222373392),(1434,93696104730988573316341785),(1435,16040730798),(1436,981902380739747991),(1437,8449626707038980866180),(1438,14020097521898996146236),(1439,114856365533520330727522364),(1440,14093884496544902029359),(1441,14093884494344268161071),(1442,881448370804924729784841445381),(1443,3813588059840100953665745196412329075820142596),(1444,103366375415956),(1445,13134604256868827963428),(1446,968374535333118076),(1447,1396146124343336982),(1448,2576128490155799620174094440783916),(1449,12986944728737324933137),(1450,1720444884563615838),(1451,99135754491495030974652441),(1452,945892580172179116144766607392),(1453,99135754568059523376398344),(1454,108312969494662),(1455,15089819494550180372486),(1456,7859128208856238309500),(1457,549707643026093256057979797638),(1458,8043618174189278814354),(1459,14093884494345342009403),(1460,10921224649951181832200),(1461,117110270763165),(1462,14094388902452215595102),(1463,11474446839726003904543),(1464,119311306506264),(1465,118211795673269),(1466,8412562074958963245224),(1467,103366442524835),(1468,109957673033800),(1469,119688342092277903713206338),(1470,828762948898177174),(1471,1265564827913945120),(1472,29319919473846178935898120),(1473,7268773850052505419816),(1474,950360688727081095),(1475,999917328065151126),(1476,7969822190145161560199),(1477,68915560935102388437680260),(1478,62870636653085369849487496),(1479,266401423530833523479219857332663364526229284976967724),(1480,7010609525906256167057),(1481,7010591507109700173981),(1482,828762948092420159),(1483,15973761121),(1484,15167512673),(1485,15839568036),(1486,55616491367525793297211525),(1487,15839568068),(1488,15369535597),(1489,14093884498192559169598),(1490,6752265023136403062824),(1491,972895731307823254),(1492,125907370434695),(1493,828762948696793223),(1494,15973785697),(1495,15368839265),(1496,119302783664152),(1497,119304528494616),(1498,57430913245237297223557265),(1499,6493997095854940471429),(1500,99136086640974748669124625),(1501,15200585535083281694728),(1502,15237542077474378661910),(1503,7969961830873688367239),(1504,19948973304261589440970756),(1505,137454323122354),(1506,118761551708293),(1507,8449559153044570308740),(1508,1071957878666215574),(1509,8449455562006065258644),(1510,828762948092854408),(1511,7969754635600995205268),(1512,539798683504848137909903179916),(1513,14093884489946423287870),(1514,122060220833927),(1515,846763051541692449),(1516,103366241173652),(1517,93696437024583479422345241),(1518,972863841443692692),(1519,28412966877248818111520788),(1520,125907236102277),(1521,103669890568996971143118898),(1522,119860593524832),(1523,7969961829222340280417),(1524,124259780837511),(1525,69219342056134121580953732),(1526,972895731106242695),(1527,2109610787560103656660682154442777),(1528,13171484235866900856912),(1529,71637304344289428509073540),(1530,122609372602526),(1531,13288915055),(1532,14094204276308305494078),(1533,14295687321),(1534,8412237777296106790979),(1535,10330505461644010897425),(1536,986407079945396372),(1537,1032478869355459468289500438581),(1538,959382729979379844),(1539,118761551200403),(1540,262470492037476332790507159556),(1541,15369535652),(1542,15906472125),(1543,1022418282765140118),(1544,99135754523024077261185092),(1545,65289410679062857581273238),(1546,8412530541513355001884),(1547,98967322140813),(1548,8449626718586067517589),(1549,84628017489329076144701465),(1550,99135754568063921825587268),(1551,7822126636516986896468),(1552,16040706225),(1553,93091568209844249846685716),(1554,887308094182588581),(1555,125907370434729),(1556,828759099802173573),(1557,15237433991081979469849),(1558,855785096552530089),(1559,7822122094977765023765),(1560,1067448230181314708),(1561,1540340480276619286),(1562,10330361346455935025169),(1563,950360688592978068),(1564,262472305868963647901279993884),(1565,98418170388646),(1566,1076477972109123718),(1567,14429888665),(1568,1067469673342738564),(1569,8338892201601493418118),(1570,115457101795695841518559319),(1571,13577880060690827116624),(1572,1022421581635739802),(1573,11437373172956055117849),(1574,14295834793),(1575,71939425087204546068152454),(1576,20771337592410081520240228794185924652),(1577,963883583378350217),(1578,89464348029142593159110664),(1579,262470492037476336092599304198),(1580,7969822190145161552008),(1581,10330559516384411435016),(1582,15237433991081509568537),(1583,103367843486942513972305945),(1584,954875284611965077),(1585,846844682976043686593323671559),(1586,8707894651362471149736),(1587,103367511432038389123571731),(1588,819750800968704151),(1589,55616823417928518548480145),(1590,89464347903039054343864345),(1591,7969952807728763314326),(1592,948300457841229042642370093078),(1593,11363649245956354228265),(1594,17614096554156082120614521895129235460),(1595,11363757363134139375652),(1596,126034243319974085320417305),(1597,855785096552529959),(1598,99135754491495030840434713),(1599,17613609726801645310645872814238875652),(1600,123315045795675641727295554),(1601,8276094665860639745236720700375072),(1602,15089828501747556081668),(1603,119988322751631005075972102),(1604,14020088509751603191861),(1605,18777495616067495222851165422361100332),(1606,119688342123810798424244268),(1607,297098986820909888007771796829231373442270896157040644),(1608,32038674249289998237229062),(1609,972894627433619589),(1610,119989097627488584571437060),(1611,119989023840511190087385094),(1612,10330568516986596392967),(1613,8412530535465772695652),(1614,123615875086332472095555588),(1615,945889557857643590370040889423),(1616,2535563669437339004807910449528836),(1617,732949363141852782238491541510),(1618,89464347790445215033270289),(1619,13577299093590050144336),(1620,88521222914078),(1621,247610980067397176060280905734),(1622,57430876234641815261855886),(1623,124258102993031),(1624,828762948696899734),(1625,15237542093418975084594),(1626,13577312604388730724423),(1627,14093884494344268259387),(1628,12986944728737727963168),(1629,14610330271413866733609),(1630,14610384314611207356482),(1631,104465954168995),(1632,713087616590748736568294604824),(1633,99135754523020228232028167),(1634,6752197464743610450044),(1635,5866753749204746666108),(1636,88517128732696),(1637,88520954478620),(1638,7010591510957521100935),(1639,8412471955129001803800),(1640,8043708269819782529148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562534,get4 s1562534 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562534 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fba669c20f1099 0x211a3f7c215041e 0x27ac20b4cd59952 0xd0266cc9c319af) (w 0x4c6684cdb8cc6 0x40c4694cd1801a 0x11642a74cdd9046 0x8b4114835a99bf)) (q (w 0x23540818824845b 0x337e0a68cde86b7 0x178a670ca07108d 0x9346054ce38c36) (w 0x42408a87c499cb 0x33a60d182ba99cf 0x33ae1ff83fd0575 0x2e4a66bc1a319ad))) (q (q (w 0x9141214b93862e 0x33b611885dc8487 0xa7a662ccc511e9 0x4c35d429f809e) (w 0x33be1f982ba8d77 0x9a2678c32d13c9 0x1e24512826985d2 0x7bc02a81ec944b)) (q (w 0x33660d18cd899e7 0x33ce66c89c319e5 0x276c67ac67506f9 0x72267bc3f904e6) (w 0x105c18b8cf999b2 0x20c0a9819099f7 0x33be1fb8cee99fb 0x33fe0ae81630f89)))) (q (q (q (w 0x2272680c6370d51 0x982681cc270776 0x287c66b4d05814e 0x192631b864899af) (w 0x3dc0828aa51979 0x32d43a74d078a5a 0x30a413082a09a13 0x12be25784789a17)) (q (w 0x17da621cc430bf1 0x3f44114d0d8776 0xcb44fc4d0f908e 0x34462c788dc93f3) (w 0x20cc1e84d1391a6 0x345e19683591a2b 0xffc67583d50485 0xbc414f816c8487))) (q (q (w 0xf54136837d0486 0x33ac6164243865a 0x43c1aa8242853f 0xbc61228cee8487) (w 0x33bc0b9829f02d9 0x2bec122832d0a7e 0x43c08b853f0486 0xf541788afa82db)) (q (w 0x1140b68b0105ea 0x3452022c1b313f2 0x6243bd416d865a 0x36c0b689e90256) (w 0x2dda095c5251a2e 0x33c40958cbf0802 0x314c1524045808a 0x276c17e83ba8257))))) (q (q (q (q (w 0xe0433a8383134e 0x6ce2b98c1282db 0x1161c980451a25 0x90e1ec84cf19f1) (w 0xa7e0a585b71109 0x27643728a1b08e9 0x90a178c72f0e6a 0x1fc59442f5822e)) (q (w 0x133422b8bba86ab 0x27e62c788ea899f 0x2eee0228b2991ea 0x253a609c1171511) (w 0x1f144fa83c113a6 0x163c503886319fa 0x8c452e8693022e 0x82c17a4cbf8496))) (q (q (w 0x29746098cbf10ba 0x82e08b822d1776 0x82c17ac58f12a5 0x2eee2cc88468417) (w 0x82e1058cbf8b1e 0x33c604780830f2d 0xcc430989eb054a 0x304c122869f065e)) (q (w 0x82c4a88af7114a 0x1da40a788648417 0x1f140478a3a8d3f 0x9341ce8cfd1566) (w 0x45c4a48a0710c6 0x18c2503ca5d0b1e 0x17ac2f48c138972 0x2acc1ee895d1a2b)))) (q (q (q (w 0x25721eec11706be 0x27e450383dd049a 0x304a1eec20b008a 0x2acc2f585e905b6) (w 0x17a24fcc24d1796 0xf7465f4a079882 0x46c4ea879687bb 0x9341ce8cf113f2)) (q (w 0x31c10583dd12b6 0x9bc18982a08237 0xc4e3408a5e8417 0x46c29f85250eb1) (w 0xe765a086488237 0x31021eec04b0e9d 0x19262f585e9006e 0x123a4eac08713a9))) (q (q (w 0x27e659b849d08a6 0x119c2fd82f31842 0x297e04382751322 0xd7c19782450575) (w 0x2d061ea8ab386b2 0x25dc0878a5f0f89 0x211c66a83d90486 0x224452e88630b32)) (q (w 0x1e5a5e5c52512a2 0x213c4bb89f514be 0x2f2c2c785910d8e 0x46c02285251652) (w 0xc6618c8354808b 0x1144b7804505e9 0xbd62458a3a808b 0x188a1aac5d319ca)))))) (q (q (q (q (q (w 0xd5434746238c42 0x11668980450236 0x11bc13786410be9 0x174c160411b9886) (w 0x16d632f85b486ab 0x2f2e26687511839 0x1a2c66f84591489 0x1abe3578184948b)) (q (w 0x112609c44f0581 0x2c1c2fb4045874a 0x16cc0208c56960f 0x1de40c1897d0a9e) (w 0x32822d9c50d0dbe 0x14b465a845901ee 0x264c3b787b90a9e 0x9043e887d70fb2))) (q (q (w 0x10c434289d310e2 0x1dbe286861b0b2e 0x153c65a84591941 0x1e744c189930f6a) (w 0xc4c2ed80f7020a 0x10c42cb876f0cbe 0xc4e30d86850a1a 0x12c07b81051a11)) (q (w 0x1ee41b583430a9e 0x1f6439b86cb1326 0x143443887dd0fa2 0x1dbe191861b0d0a) (w 0x60a4e9c0670305 0x331a620c6e500c6 0x9cc0b64ca182a6 0x32fe02e879682db)))) (q (q (q (w 0x11d2663c4591811 0x1ca44c986e50ee6 0x9cc62144758e42 0x2a0e6758a828ee7) (w 0x5b2675ca390f2d 0x13241ee4d098726 0x14342a7897d06d6 0x33b63d08cec87bb)) (q (w 0xdaa689cadf0301 0x58c3cb4d1784c6 0x338451c4d1982ba 0x2e544b24ce1908e) (w 0x25f450d87e91632 0x218c4a986870b6e 0xe9c0b6813102aa 0x33ec0f181c8972b))) (q (q (w 0xc5c2068cf283c7 0xc4c1e081e299e7 0x1d72189c131008a 0x25243aec24f0ba6) (w 0x16644238ce70626 0x1a2c44881750442 0x1f1404789d1129e 0x29744318153029e)) (q (w 0xe9c5ca88eb12a6 0x27342cc8ce0811f 0x54c0a787c5011e 0x23ac4a98a5d10c6) (w 0x23e5ca83a702ea 0x291454f8a671a0d 0x46a189c6850a1a 0x25242e982c1093a))))) (q (q (q (q (w 0x133c189842b0862 0x33f403187ff09fa 0x88429f81910422 0x11c452e886302ea) (w 0x46e0228953129e 0x31244f3805917d1 0x10342028cf319b2 0x9d4152831713d6)) (q (w 0x224408d8ce7031e 0x211c52e89d110c6 0x23c47589530b32 0x339a08dc3a7172a) (w 0x46c4e28bcf0106 0x29744318599108e 0x2e5404788eb12a6 0x25c4e24083874e))) (q (q (w 0x218c041891f139a 0x23c475895314ba 0x20e0ba83a7172a 0x36c0b880070259) (w 0xfb431a89f2811f 0x12a458c86a707ca 0x165c2c589a30fd2 0x16dc4be87791436)) (q (w 0x72a08dc6930d0a 0x63e18b840d19b2 0x1a144c6876f08e9 0x162c4f942118206) (w 0x11c43ac43138b2e 0xe943acc53f0a4a 0x287c1368c288edf 0xbc0c749c5881a)))) (q (q (q (w 0xbe4e281e3082e 0x22442cc884719aa 0x63e4318cff07f2 0xf044238cd503c5) (w 0x23c47582110b32 0x46c431876f031e 0x254c4a786870d26 0x24144488823074a)) (q (w 0xcec29f85250262 0x46a047c083008a 0x175c296411b827a 0x27ec4ec871d146e) (w 0x14342cb858b0b66 0x50c19181030d0a 0x2e4c541418f8d26 0x3020f1c3a507f2))) (q (q (w 0x33640f681e909c6 0xc5c188831d010e 0x98c11884170546 0x312c1b58a3707be) (w 0x84417884750782 0x50c3ac891f031e 0x33540f188eb0646 0x166408d884710c6)) (q (w 0x254c4a786870d26 0x224466e8823074a 0xcec041808f120a 0x20e4a880450d0a) (w 0x21e1b582e907e1 0x23e323842b1741 0x201a08dc58f0105 0x2714493834b15f2))))))) (q (q (q (q (q (q (w 0x21ac51c81150ae6 0xd840a88155198a 0x8642d388a5074a 0x11e402088a2831f) (w 0x14345268bcb0a5e 0x1df4578877913b2 0x1e5a108c4f908e2 0x54c0a78cf10eba)) (q (w 0x21ac5d7880e829f 0x25ac0228211029e 0x53e47a8a1b0fd2 0x63c0a786c9124d) (w 0x264c3c68591109e 0x8841d2813112fa 0x46c4b785a7105a 0x1a6c3d5414f8106))) (q (q (w 0x1a9c1618b430c52 0x18cc2c686fb0c8e 0x1ee43f485d5175a 0x169c3be8a1b0422) (w 0x1ac103418f89f2 0x2bc43c7852f0b9a 0x1afc296877113b2 0x223c21986f516be)) (q (w 0x14342c8858d0b0e 0x115c27c82210d0a 0x152466f81470296 0x884286818f12fa) (w 0x86457b406b8b4e 0x1ac49381b30423 0x20b40a78d0911ea 0x11408d896f12d6)))) (q (q (q (w 0x1e5a035c3a50106 0xfe40ae820f005e 0xa9a017c8a504e2 0x86c06985d51a0a) (w 0x13bc40389bb063a 0x2a84031801f09d2 0x26dc0fd817f0b9a 0x213c296802f10d6)) (q (w 0x161c37389d90f1a 0x264c0c785910b1a 0x4c44be87810ef2 0x1a1419d850d0a7e) (w 0x244c0818175074a 0x163c4b785a712d6 0xbe041804500d6 0x5b208dc20f03c5))) (q (q (w 0x26f2017c3a5005e 0x249c403836b063a 0x1e040c782050e6e 0xc8c0a1897d17be) (w 0x25ac2d3802f11ea 0x40c2c7891312de 0x20c02283a500d6 0x27ac20282a8805f)) (q (w 0x53e2c7896e80d7 0xbe041802f0d0e 0x1da2041c3ff0709 0x5b60cb8c5902b2) (w 0x63e0a881590f0d 0x9820cbc6ff1561 0x121c15241e39852 0x2fda138c27313b6))))) (q (q (q (q (w 0x20d44be42c388aa 0x10ce65c8ada87ff 0x223a23ac46f0bf9 0x7f455044ef96be) (w 0x175e1e081ce8b67 0x191a162c2c5079d 0x18a626683cf8f66 0x1a2c0a58a51101d)) (q (w 0x2db45cb46fb8b4e 0x1d76549854c8eb3 0x128a3b8c9c303d9 0x17dc2fa826308aa) (w 0x1e1e03b8a9e8efb 0xa7a3d5c9ff0fa9 0x172a14fc68707d6 0x814556480f987a))) (q (q (w 0x228e1028c34906b 0x26ee1028aa112e6 0x328c14986ff1975 0x16dc1f583fe937b) (w 0xe6c1c888c687ff 0x27460d0897e938b 0x1d624f3c4e11759 0x300a348c66d0d22)) (q (w 0x2b7c0c149ff8d0a 0xffe0a583fe9473 0x29160a682670eb9 0xffa528c1310a99) (w 0x18d42da4a678646 0xf9435686ab0c6e 0x111c12b85ea8b6b 0x2a7e02d85f89527)))) (q (q (q (w 0x282650489eb0549 0xa32556c44717c1 0x105c1c1830304c6 0x10145c68cee9563) (w 0x2db61798a489687 0x228a5c6cd0d0bf1 0x2e406548a38dce 0x27fe4ff88d69727)) (q (w 0x1b2c43785d9067d 0xb0a2ecc7810ef2 0xb740e242c384c6 0x19040538b9285bb) (w 0x21be1068b370576 0x6765aa819d1695 0x9aa5c9c0650309 0x9e4041426b8c2a))) (q (q (w 0x17d413e846e8107 0x67a30ac6410bee 0x2a74297419f8af6 0x2a7611983408af7) (w 0x148a57cc11515f1 0xefc5cac0eb0b02 0x11d253bc33314ee 0x2ee05f80bb05fe)) (q (w 0x14aa05fc119183d 0x17fc30e44758962 0x187634587888a57 0x143a0d9c3a90365) (w 0x1a0c44c450f883e 0x106e20d843a8f13 0x1d3a21dc6850fc1 0x1074655474f883a)))))) (q (q (q (q (q (w 0x12a633f84a88fc3 0x338a44cc38d19ed 0x1a2c66f4ba18cf6 0x8b61168b40979f) (w 0x16ca3c3c6050f0d 0x2ddc55945b38b5a 0x2d0620e8c569567 0x1aa121c3970485)) (q (w 0x1824311406b8822 0xffe34583fe8c47 0x2ea533c68714cd 0x1a0450040bb85ee) (w 0x28063458c6285ef 0x28925bbc20f19ad 0x13b42674a258006 0x1d76345875c899f))) (q (q (w 0x1c0a522c68b1489 0x83c67c470388b2 0x2216343888497c3 0x6258fc687163d) (w 0x89c1ee40198d16 0xf7602087e0844f 0x90a18cc20d0631 0x1a2c5124243841e)) (q (w 0x1c0e20e87028fc3 0x26aa113c68b044d 0x10c451149ab80f2 0x289617982ba9447) (w 0x103a5fbc9d91445 0xefa207c5a7175e 0x281436e41ad835a 0x119c13d89b2877f)))) (q (q (q (w 0x15ee2bd82929807 0xdfa60fc63f08dd 0xf7c3564c358cea 0x17ec33a8633070a) (w 0x153422a81310bf2 0x169c4c989b914ca 0x315e0b1879a94cb 0x4c00b800d0851)) (q (w 0x32ae17e8d0298c7 0xd124d6c9ad0301 0x32e619381371a26 0x26b628a81371359) (w 0x102a66bc1410a99 0x1154596440b93f6 0x6f620581bc965b 0x25ce2e689730301))) (q (q (w 0x2e0266cc5a9027a 0x14f25c0c07909f2 0x11345888cdf806a 0x338e35f84f699c3) (w 0x33c60518123039d 0x28f2679c4c90e9d 0x1744ed4cf78ba6 0x18cc44347738ee6)) (q (w 0x1e342fd89931372 0x169c16785cd08aa 0x174c1278b1099f3 0x17ec4d38a8099f7) (w 0x260435383df0c66 0x264c2d38a650cc2 0x10944ed4a659372 0x32ac44e4a818852))))) (q (q (q (q (w 0x144c2958ad2913b 0x1334655c54d1102 0x17f267ec9930b4e 0x115431983df19ea) (w 0x15342a588871302 0x2f0267ac9931372 0xb0c4434d058a2a 0xa5a161cc5f113e)) (q (w 0xfa468242978222 0x264c615889f0a9a 0x50c1b084190d16 0x17402c85be910f) (w 0x264c4dc82c29a0b 0x7ba161c5a70286 0x13541808ce999d2 0x1a0c6114d0789ae))) (q (q (w 0x346e58789289a1b 0x34762ee85cf172d 0x12ac00980170845 0x331a255c44d0892) (w 0x331e240847f085e 0x17e268fc05d0705 0x1d1421e4c1f983e 0x28c0d0878a9a43)) (q (w 0x2e4a691c1c9039e 0x8cc00c4b938282 0x12c2a540198472 0x50c44f88871a4b) (w 0x180449048879326 0x285244fc969124a 0x181463e49698d0e 0x10641918018942b)))) (q (q (q (w 0x50c1b6401986c2 0x8ac1178c4286db 0xb406540118022 0x144c2a64d278066) (w 0x19343128c8c9a53 0x2b4c65d84f50c9e 0x2a940a4888089eb 0x189628a8c668293)) (q (w 0x319e1f4826514d5 0x11ac2fe84e500c1 0x32e05a80ca88d7 0x323625a84d70025) (w 0x1f22591c14d1645 0xc8c6394d2b99de 0x34b61d3882e98e7 0x6023d4c10d0f51))) (q (q (w 0x50c41a43bf877e 0xe5c12283569a5f 0xd5e21a8c08848b 0x3ec1008d131a19) (w 0xa26144847e9813 0x2022689cd170bf1 0x10ac3ea4d17863a 0x34ce02884929a63)) (q (w 0x180c11d84350bbd 0x34de0ff8bfe9a6b 0x26aa69cc79d0bb9 0x1b540584b05960a) (w 0x26bc43f89688163 0x26a236ac3eb0296 0x107c2a4487f8402 0x142c528441d883a)))))))) (q (q (q (q (q (q (q (w 0x25a613e837c883f 0x51644081450291 0x52639c8b21039d 0x1c603884350a5d) (w 0x327239cc06d1909 0x18ea4d4c41d0c4a 0x19844c086a705da 0x29461978bb48c77)) (q (w 0x131e2818501098d 0x1ea2590c0891809 0x115c65547a9823a 0x327600d87c6980b) (w 0x329a0a3c1471929 0x344a64ac6090c16 0x90a2a3c4550a8e 0x1d343804243824a))) (q (q (w 0x315e0ae8c568e9b 0x2b264048aaf1591 0x141425b84b50bcd 0x28241f982a8896b) (w 0x329e0b183848553 0x2a924f1c51513c5 0xc346524cab979e 0x2b5e18e8ad6994b)) (q (w 0x329a602cc050a95 0x1a642da4ca784fa 0x6645c48b828b6b 0x1b562db86d48d33) (w 0x2e0e34d83e30d55 0x344e4af84f91929 0x10c447f866905ed 0x2f9a69dc2390c06)))) (q (q (q (w 0x260c5a54be78cee 0x2efc5e287649a7b 0x1d9628b85691432 0x296250cc58f12c5) (w 0x28644984a598722 0x11b421147658eca 0x1bac5e285350222 0x24c442585170ad2)) (q (w 0x226c4b1858f0b2a 0x40c0c047658eca 0x24fc3b2894a9137 0x99463f476591de) (w 0x2864483836a9433 0x2efe19180f301fe 0x9fa63fc3a50549 0x17e2fb85f500be))) (q (q (w 0x178a5edc68917b5 0x1dc3fd4d3f8c02 0x2b417182929a83 0xa926a1c23900f2) (w 0x7e26a2cc290132 0x19cc2ae407380e6 0x16ac31a86ac83f3 0x61400e81808d5b)) (q (w 0x2a761e38a9c803b 0x351e21284270ab9 0x263c6778a8f07a1 0xe54196888915d6) (w 0x62455c810a931f 0xe54196877b131e 0x24b42ca89368217 0x263e52c885e8ef7))))) (q (q (q (q (w 0x210a6a4c3c9107d 0xe0413e80bf0ef6 0x1c846864d4b872a 0x24b43438a65116a) (w 0x5d43478bb11a12 0xc84077810b119e 0x210c05f827d1a96 0xd12085c3950ef6)) (q (w 0xbf430a4a658cfe 0x2ea45e4856d09ba 0x42c49786cd0d1e 0x210c05f827d0706) (w 0x352c33a83950ef6 0x62434740bf9272 0x73a05fc395017e 0x9e418f410b943e))) (q (q (w 0x33bc5e68cf9082e 0x1fec055803103fa 0x6264448af9039e 0xdf433a8c1f134d) (w 0x6242008a1f04f2 0x6342ca84f91086 0x1ddc4e585730316 0x2fc1ca81751112)) (q (w 0x55442f892b0262 0x5443c5893902b6 0x2a520c4c93702b2 0x29c04d827d181e) (w 0x287c0c881cf0156 0x1ddc2b98d2b0432 0x62468480bf072a 0xbf45e440bf9112)))) (q (q (q (w 0x62e15782790f92 0xbbc1ca8189017e 0x2fe49a892d126e 0x4c43f581fb1441) (w 0xfe41c0897910be 0x1e2c0b9827d07be 0x27d45ec88cb01de 0x2fc40f832d07b2)) (q (w 0xf1c62841898722 0x16240c488cf107e 0x133c17780af0b26 0x24dc49a86930c36) (w 0x2b1445a80790c06 0x24c447e85a70aea 0x207c29f892f08e2 0x24b449c8687017e))) (q (q (w 0x1006016830e8313 0x18561cb83d11565 0x1dee69d86651445 0x2886115822f0bf1) (w 0x325a257c4b1095d 0x8a451e4af981ee 0x167c36d4a3d845e 0x8bc11480c48db7)) (q (w 0x2d9e1f18b66979b 0x2e323bdc1030ef5 0x8ae159822f0456 0x27ec4c188530f11) (w 0x2062159c2410d06 0x3cc0eb479f8f3e 0x16bc66b41d781fe 0x3cc2ce86bd0a26)))))) (q (q (q (q (q (w 0x1d8c07f810301f6 0x8942eb86a48ec7 0xbe432045d78c32 0x321a429c5f90bea) (w 0xc9c1928cbb00ca 0x8e46868a7f051e 0x303e2b48538864b 0x307e19683d117b1)) (q (w 0x1294212842910a5 0x1e462d4c518456 0x321e186864e98b7 0x336a64bc56f0a69) (w 0x1a0c25483c7047e 0x178c19e887c99af 0x27644c189a31446 0x153a2f1c4310d0a))) (q (q (w 0x123a32bc6570cc2 0xb6425b82590056 0x1a9a66dc2c10bce 0x283c5bd86350d36) (w 0x1afc35e8aa5111e 0x144c55a469b8b1a 0x2f14088879a9a97 0x145c5ea86eb0ad2)) (q (w 0x163c2ca893910a2 0x1ad607986b49a9b 0x32a006c00d18a1 0x1e7c4c640cb8102) (w 0x1184246479f8a1a 0x1f840cb86249a9f 0x3cc11c8cb8832f 0x237c2e889388fc3)))) (q (q (q (w 0x22a462b8a829973 0x25bc1ec84be9507 0x28426a9c9531aa3 0x30ec5594a1180fe) (w 0x16544b74c3b86b2 0x355e09288511aab 0x2a54152839f1876 0x2acc3cd867504de)) (q (w 0x35441cf89f706b2 0x24e412589531aae 0x35544a94c3b91be 0x3556302896c9aa3) (w 0x35460928d5110a1 0x355e2b78d551251 0xa4c1ef8bb51575 0x1b8c4cc870b06d2))) (q (q (w 0x50c34581850dba 0xc84197832d11ee 0xe6c03c88a906b2 0x15a44a382311aae) (w 0x3544462856f1252 0x29d41494d51905e 0x21bc54a809c8527 0xcbc5cb8bb505fa)) (q (w 0xe6c09283590cea 0x80410288511012 0x254c2b788a91aa2 0x1e41b34d51905e) (w 0x231409e81fb06cf 0x28744a9896d09f2 0x254c4a38d5110da 0x20bc2b785691252))))) (q (q (q (q (w 0x355e4b889469aa3 0x354c5548d510d1d 0x24e446f8cb91876 0x30ee221825e9553) (w 0x299236bc6d706d5 0x14bc3ad896f0d96 0x1bac29a80ef0856 0x181403c82310a2e)) (q (w 0x2c161918b0494cb 0x1abc16a82d717ad 0x14f4428842b184a 0x19fc58280ef01f6) (w 0x29944a3814312de 0x1e419d82310646 0x23144a9860509f2 0x2b5447b4a65905e))) (q (q (w 0x2f1461d4a6594ca 0xe466f4ad58a6a 0x2b542218bc697af 0x25b256acbd704be) (w 0xcec56a892914ca 0x96416c8b9e94cb 0xcec01a853304be 0xcfc1e4896e95ab)) (q (w 0x8040c386df13f6 0xcfe417807901f6 0x50c5238adf0309 0x4f46aa86ae97af) (w 0x83c404886d09f6 0xb5c0e781f50436 0xd542158c2505aa 0x1e42b4894712a6)))) (q (q (q (w 0x2314417856f1252 0x34c18a8a1e984b 0x22c4404821b19e2 0x12d401580310c32) (w 0x8c44548bc70bce 0x23144b6860512a6 0x112429d898b1252 0x15bc4178c25093a)) (q (w 0x14ec2c08b649317 0x2401c81cd039e 0x96c12f82b105aa 0xcfc428898b1636) (w 0x254c462833b0462 0x299456a856f1252 0x97e3bf825b814a 0xcfe2d284eb059d))) (q (q (w 0x1b744cc80871369 0x1a2c5eb8185078e 0x23dc03a83230286 0x251c587806b1252) (w 0xc7414a89711012 0x20bc11889671152 0x21e33f83a503a2 0x27ec1a280ef039d)) (q (w 0x312c6ab42958cfe 0xb5c19182950e5e 0x105c1ef89c3155e 0x74441782311152) (w 0x31d214ac20f074a 0x16940c0801d1402 0x35344a3814317ae 0x164c2e685890b3e))))))) (q (q (q (q (q (q (w 0x266448b896709f2 0x277437287211326 0x346c33f8a470e52 0xac63f4581874a) (w 0x160447b8a8304da 0xa541e082d5143e 0x20bc11888a9010e 0x254c25f896d12a6)) (q (w 0x315c05b8bb6810f 0x23dc564811b143e 0xc741d281d11152 0x287c56b411b9012) (w 0x91c06489c3016e 0xae18e802b0062 0xc643cd811113a1 0x3945158bc28063))) (q (q (w 0x146c0d081e903de 0x98c504807f0f36 0x50c345899906d6 0x291c05b89470e42) (w 0xf041e98a1f12e2 0xc44e1826115ae 0x202408d83230056 0x7d4100820510a2)) (q (w 0xe9433f8953010e 0xcec11888a912de 0xc612d825f105e 0x1e6a03fc517181d) (w 0x303a043c15f02ca 0x32628b8039006a 0xc649c80311551 0x744f183e71781)))) (q (q (q (w 0x23dc3458c2b18ba 0x264c417813d122e 0x173c2ff821e803b 0x7461389db12ba) (w 0x115422c86e71306 0xb3c3cc878f0f1a 0xa0409e85a90b9a 0x13e441781fb0cfe)) (q (w 0x25b458789291aae 0x21b411883a512a6 0xc412f825b12de 0x157200ec9391552) (w 0x158a018c5f509c2 0x172a08dc4dd09c2 0x29d4056421f953e 0x1a740d6425b80f2))) (q (q (w 0x36c07181c4835b 0x97e28d88e2838b 0x2d02136c3c31431 0x12b421e42958992) (w 0xc661c78a0a859f 0x64a1c7c20117dd 0x2c5a1cac3950ae2 0x353a1f3c5d308f6)) (q (w 0x17d4429849d09ae 0xec6298a1688f7 0x138434688530c82 0x3174546854a8b03) (w 0xc4a34ec1431326 0xeec5e443138c6a 0x351a471c5570316 0x2446488816502be))))) (q (q (q (q (w 0x22a48bc31704c1 0x12e4200408b863a 0x93e12785e90bd6 0x10d403785ff0901) (w 0x294c2688b4711aa 0x1e444c989b9099a 0x1a4c46b88c90f1a 0x16242c9868709f2)) (q (w 0x1794621440191ba 0x2a4309820b08a2 0x71c1ed83d3143e 0x4440d082970a76) (w 0xc745088c510a36 0x7d40fd87f510ae 0x20e420085cd16a6 0x1b0c46888150b2a))) (q (q (w 0x21d468888cf12e2 0x71e27c88dd08e2 0x2ed450f827914f5 0x18cc1f783ab1206) (w 0x1a1c34985c50d56 0x1c460243ab87f2 0x1f944c18a4114a6 0x2adc05783ab0fc6)) (q (w 0x21d446b88c911aa 0x20e434386050d26 0x231c46e88db0b2a 0x13fc5bf43ab90ae) (w 0x286225cc205106a 0x180465a43298652 0x164c46a8ab71682 0x115459182631366)))) (q (q (q (w 0x317c4d888830a26 0x11c434488d70a9a 0x17960a185a711ba 0x173c2ca82c90799) (w 0x2e5c33d860110e2 0x1714268863311aa 0x26bc3f483e307d2 0x237434988d71436)) (q (w 0x3262268c5a70d12 0xbac29b8b4101de 0x144c39b87eb0b26 0x317c2f288cf0a16) (w 0x1ecc268897d0a9a 0xb0c3e886dd0f3a 0x237446b847111b6 0x169c34483a51156))) (q (q (w 0x20544e2814311be 0x8c5a345e5874e 0x162463e89ab09a2 0x1b743a8879d0b26) (w 0x13e430284cf0fa2 0x235c46488db0586 0x237c2d3868911ba 0x20544e280790286)) (q (w 0x23341d288ab074e 0xa0c2ef44d18bca 0x2cd40be8667050e 0x1f8c39b86e71306) (w 0xfac0fd89a10fd6 0x59433d88570eda 0x26cc2b088d50262 0x10ac3e38bed08da)))))) (q (q (q (q (q (w 0x14d45e280ef0222 0x233c41c85170dd6 0x1a2446e858f0b2a 0x22ac26888d1138a) (w 0xe9c40a88df074a 0x59c52c417d8d1e 0x179668888ce89a3 0x11ea41ac2af1a15)) (q (w 0x31c44bc488388c6 0x163c4e348cd8d0e 0x193a4c5c8dd11ab 0x1ecc31189b18612) (w 0xb0c1f183e916a2 0x133c2c98589119a 0x15a446885a70286 0x181403c8d11119e))) (q (q (w 0x22ac40a898b09f2 0x23241d283a7138a 0x5f446e88df11ae 0x18144d849d191b6) (w 0x71c015808a9363 0xb0c3d989b11156 0x2d4441c87f51666 0x10042c9859516a6)) (q (w 0x15c446888150b4e 0x5f443a88d70ad2 0x188c1f5885713a2 0xf8c46e83e91192) (w 0x179446d84f911be 0x71e0be88dd11aa 0x317a46ac58911b9 0x234440a89e388ae)))) (q (q (q (w 0x233c4e385690ae2 0x25943f28a410b1e 0x1a2446e86350b56 0x233c46a81c6919f) (w 0x71e46f817d11b6 0x233e2d381431199 0x15a42b888d1102a 0x23740be879511ba)) (q (w 0x32720e3c8df038e 0xe0c3178b4704fa 0x15342a4813108ae 0x22aa2a4c8d71192) (w 0x4c42a18d091582 0x8c0c1454391a2 0x22ac036860518fa 0x115422b8899168e))) (q (q (w 0xfe42a485430a96 0x1b9c5208a5310ae 0x1fac3f2883903f6 0x164c2ca85890b9a) (w 0x169c34384011746 0x235c46488d10aea 0x71c46389d111ba 0x5f44c584f908e2)) (q (w 0x8e0ba88db11be 0x150e0be85690bc9 0x8c40a85710bc9 0x30f2011c17d0a86) (w 0xdf41c189a702c6 0x127442945498076 0x1f1c2e98a2d0c5f 0x4c40b1815d0756))))) (q (q (q (q (w 0x1e426787170e7e 0x152444c88ab0c0a 0x231c01183df08e2 0x17340fd8857038e) (w 0x2d4c3fa89d109f2 0x17942b888150802 0x23242c488d702fa 0x23442d388db0b26)) (q (w 0x57646e88df0a86 0x34ac19983db1769 0x215c0ae837f0757 0x2d4c2e687f503f6) (w 0x15c441c88150802 0x23442d385e50b2a 0x237c43a84f90a86 0x274446d817d11ba))) (q (q (w 0x8c1ef81c7118e 0x3a2011c17d1316 0x8c469415d972a 0x157c2be86788047) (w 0x14dc06fc0db01be 0x2a920bec5d30a2e 0xdaa0e3c06f00ce 0x145c2ae44019432)) (q (w 0x7ec2e645438ad2 0xde42b245498b5a 0x12745fa43798cee 0x17965c887c88afb) (w 0xa8a3cac2051541 0xe22151c2a5122e 0x47464947c78ba6 0x2c3406d84248f93)))) (q (q (q (w 0xfba3fac54317aa 0x1aac4b282ed196e 0x1aae38b873f0d26 0x72239fc20517fd) (w 0x287c5614815943e 0x1baa41cc3151206 0x145c2b48bc50fea 0x260c4d1887c90af)) (q (w 0x226617e864090eb 0xce01984bb089d 0x10c430d8a731445 0x20b2455c98313b2) (w 0x1ad21d4c8c30752 0x1a1c43b46b581fe 0x169c2e689b91326 0x32e28180ca90ef))) (q (q (w 0x83448183f51959 0x231e00f843887eb 0x4ce09981391549 0x4e629684b10835) (w 0x32ba20dc66511fd 0xb6c57d48c988ce 0x174c468c2530bd2 0x23562908a3e91a7)) (q (w 0xd641b988990bed 0x1b0246bc32d14ee 0xdd6196835906ea 0x9e452482fd0709) (w 0x13741d788d68d83 0xcb42e985f9070a 0x38428f851b0cde 0xdcc1ac48d781ce))))))))) (q (q (q (q (q (q (q (q (w 0x34521b9c32d075e 0x174c53b897506a2 0x147c28d866f0562 0x235c2fb435181ce) (w 0x174c070835106e6 0xad42e98b8c86a3 0x25d41a98d1486e7 0xee41b9837501b6)) (q (w 0xd4433c81e5076a 0xd4619685d30562 0x174c13c88d10575 0xe121a9c351002a) (w 0x137419680db1132 0x174c1a985f70bf2 0x17a416d835c86e7 0xe2c574435d84a6))) (q (q (w 0x17dc1b9835d0576 0x174c00a835106a6 0x192456c4015865a 0x25a21a8c2571526) (w 0x2294469879719de 0xcb41c38351002a 0x232421143538ba6 0xd742f580370c92)) (q (w 0x5419685d304a6 0x17e41c58a2686bb 0xdce19685d304fa 0xdcc21284a510a5) (w 0xd421b9c0150ba6 0xcb42e983730716 0x28f400843518456 0x17ac588842286e7)))) (q (q (q (w 0x9f4212825706eb 0x542e985f70bea 0x31421c2c35106e6 0xdd61ba83b984ae) (w 0x17e402e86c10775 0xcb42e9837504fa 0xe141a88373002a 0x174c00a837486a3)) (q (w 0x11b465743738456 0x112c31885e886eb 0x174c2118b5d070b 0x112c1dc85ea8897) (w 0xdcc00a8a2106ba 0xee62e9835106ea 0x109412b83850bd5 0xdd41b9801506ba))) (q (q (w 0x561a883b90ba6 0x2c1148bcd17d5 0xdcc1dc8463002a 0x2e2e9835106ea) (w 0x10f400080251945 0x1c4436c86fd0e8a 0x185c25386408003 0x960ac8ab8802b)) (q (w 0x43e087812118a1 0x14d2090c4ab0bcd 0x2fcc60542298a32 0xd462e984ab0242) (w 0xd7625e84bb173d 0xdce1dd82b50c2d 0xe1622d874d04d1 0x29842e685890df1))))) (q (q (q (q (w 0xda4134836a8773 0x112e1c6883284d3 0xbb65d182ed12c9 0x34a25dc1a303dd) (w 0xf5c12244bd9072 0x18963458624848b 0x2e0a337c67f1911 0x1a245b346c18d12)) (q (w 0x161628c85848df3 0x1b52388c68b1645 0x19fc54e46d58d0e 0xc623480308e9b) (w 0xe120acc1590631 0x180c03843198096 0xe1634589a880e3 0x20e219fc457067d))) (q (q (w 0x107444048338436 0x21be115886e9073 0x348a440c1fb19b1 0x10740a248d1841a) (w 0x18ee32d863a828b 0x52226cc4d91a0d 0x1a1c67a4149824a 0x15162a285468cb7)) (q (w 0x13d220ec41d1809 0x1a1c3b144f58c0a 0x1aae5aa86aa8a8f 0x23ba2dacb4b0b69) (w 0x1836307860d13fe 0x183e416810311b9 0x1d8e19a8aad18a1 0xe36677838d1859)))) (q (q (q (w 0x6960d281a10019 0x174c672824d140d 0x109c53187ba91a7 0xfac42d48d7884a) (w 0xafc2ee48db8b5a 0x1ee43eb87a10c9e 0xafe33286530fb2 0x194e191867f0685)) (q (w 0x237e1c38cef06f9 0x2542145c2e50515 0xb960ba8cc914ba 0x86c0c38d0f1259) (w 0xc3434787ff0ad2 0x2c7448f8079134a 0x7d438786e71046 0x19fc1e489c0922f))) (q (q (w 0x17ae22385ea92d3 0x301a065c0a90195 0xba42dc498b8222 0x312c1b5854d0992) (w 0xc8c4cc89931032 0xa524d4c1430d16 0x20642a685970b16 0x1b744cc89930e22)) (q (w 0xc8c0a1868b0a1a 0x116c3a58cbc9383 0x264c40c854d0992 0x3264345850d11f2) (w 0x50c49189271382 0xbc430e445b8206 0x28dc68681390506 0x1b422d87210ed6)))))) (q (q (q (q (q (w 0x40c4e08c990306 0x143447c89230646 0x249c33e81430d16 0x206414a854c88b7) (w 0x60a14ac1430d16 0x11f2080c06d0202 0x21aa167c47f059e 0x143451149c794b2)) (q (w 0x27fe3018c5493a3 0x28062e98ce106a1 0x2512503cc3f1289 0x199c5534a0b92e2) (w 0x8e43bd8d3b0eea 0x11bc429477b8206 0x4c409e89c6942f 0x28861188cf6938f))) (q (q (w 0xb0400484a10a45 0x184a291c673178e 0x284e1cb82a51426 0x314a513c3351051) (w 0x282426e827111c6 0x269c56289db13d6 0x9cc1c986750666 0x81427f8cf89457)) (q (w 0x25404b8807105a 0x17fc5a68927128a 0x4c44ad8a091852 0x279468183f3062e) (w 0x28ac2258c2d071a 0x22944b5896f04e6 0x21da1f9c39312a2 0x112e36e86e70f32)))) (q (q (q (w 0x169c3c087990865 0x2c0468688dc8867 0x14b400f813900f6 0x2f4c331865107be) (w 0x2b6c50d87e916b2 0x131427884eb0ed6 0x244c2e688770986 0x1b2c2d386870a1a)) (q (w 0x308c461401f8866 0xf745808d0911ba 0xf7c33186510a5a 0x130c265885b0d4e) (w 0x27644c989b915b6 0x1b2c00f878f0f1a 0x169c343850d0866 0x4c44d6844b030e))) (q (q (w 0x169c343890d0282 0x18044b5401f92a2 0x296203dc35312b6 0xb0469381399a32) (w 0x7ec24e84e510d6 0x24343208b3703ea 0x169c34389c715d2 0xd4e1c8895112de)) (q (w 0xaec25b82ff0199 0x9545cf82c1182e 0x240c22385eb011a 0xd4c19a83330f2e) (w 0x201c5d685d31192 0x229430089bb12b6 0x183c4a8896f0b4e 0x1b34416852500f6))))) (q (q (q (q (w 0x230c47a86b3124e 0xbfc068407b92d6 0xeec242848705e6 0x198c3ae82631366) (w 0x201c3f482150d4e 0x50c4be84b91436 0xe6c3478573105a 0x1bec43585a70d0e)) (q (w 0x25bc2868bad0c66 0xa1c0c1425592a2 0x50c34e875d0dba 0xc8c286882d0c1e) (w 0x174c12a875711ba 0x1814300892712b6 0x25bc2d3807b12d6 0x16fa03dc8c312a2))) (q (q (w 0x2ec17e846f00ba 0x304a05dc3bb09ba 0x214c2e5849d000e 0x164436243538ba6) (w 0x174c3ab83530176 0xd84292853f175a 0xf764a88a6710d6 0x223a219c63f1029)) (q (w 0x29344fe8b5f1796 0x14344898963124e 0x3304326444b92a2 0x12163c687b30b9a) (w 0xd8c32f861f0d71 0x1ab4353869b1976 0x26e463382270d82 0x1bc424289991326)))) (q (q (q (w 0x1a2c08280f7154a 0x169c5228a670d0a 0x164411c83230a1a 0x223c31a858709ee) (w 0x19340a38cba844f 0x26e43dc897d0d82 0x1c8439384371326 0x18d41138d0d13fa)) (q (w 0x1a2c28684f7111e 0x161c11c85a70646 0x264c1c2897c828f 0x34344fe8721086e) (w 0x1434522868b16be 0x11c40a382390646 0xf744ad82390896 0x1ec489896302ea))) (q (q (w 0x14344a885a7148a 0x28da0a3c3231186 0x1b9c36581830506 0x89e4be875d0f02) (w 0x51c416860f0286 0x230c4a8850d0b4e 0x51e46e83230d16 0x14340a18103044d)) (q (w 0x25ba113c3230d16 0x30520a3c96b028e 0x2ed443543858b22 0x221414f880707be) (w 0x20b415c81430972 0x169c2c883850d8e 0x2544452896f0736 0xa7e4b581471186))))))) (q (q (q (q (q (q (w 0xd4c43582130175 0xe84364896f0df6 0xd8428685250a7e 0x2eb431985d3028e) (w 0x25aa1c2c951053e 0xa7c0a388c304aa 0x9542ba8a4284ab 0x51c292853f070a)) (q (w 0x8461088950828f 0x164409e87ef10d5 0x1a1c081890d1376 0x9560fa89510b4e) (w 0x1e3410d8795100d 0x25f42c88993109e 0x95446e832d138e 0x1a1c0a388f51186))) (q (q (w 0x25444b5896f0b4e 0x5cc0408b4284ab 0x1b1c4938b49021e 0x164427484f9109e) (w 0x1e344b588a50b9a 0xa7e4a8897d1326 0x1b1c43589e90271 0x201c14f820103f6)) (q (w 0x25f44c9878d0f2a 0x1a1c46e832d138e 0x4e64a8896b0b4e 0x12f44ad850306a9) (w 0x346413180a3064a 0x244c4b18a5906fa 0xfe44b58391114a 0xa7e3c086cb0e1e)))) (q (q (q (w 0xccc1a183c11769 0x18c215829f0642 0x316c0c1852d124e 0x1de437386cb13b2) (w 0x1434452897d0f02 0x1a14343839100f6 0x169c08189bb100e 0x213c461896b0272)) (q (w 0x7ec43583f90402 0xa7e0a388f512a2 0xa7c09883ab138d 0x7ec427886b07f2) (w 0x201c1c888a50402 0x25442d381031376 0x25ac0a388f50272 0x9dc3cb429f9186))) (q (q (w 0x32141c18a1f0036 0xccc44783f9176a 0x213c00f886b066a 0x1634098813d138e) (w 0x201c14f890d0b22 0x95409c81031376 0x230c452891312c6 0x1a1c0a388f50722)) (q (w 0x25444b5896f0b4e 0x11ac3208b96803f 0x1e5c03e818b04fa 0xcd42c8884f173a) (w 0x51c47a83910cea 0x4240e7413992a2 0x29c1ed8b090f2e 0xc6c2c8884f173a))))) (q (q (q (q (w 0xe4409c8cb10702 0x4e64a8814711ea 0x2f740c885730135 0x73a084c0090212) (w 0x6440138d2b07b6 0x6461c888a5022a 0x2952084c1090f2d 0x103c4358a4d03fa)) (q (w 0x9f41c183df07f2 0x1ec461892700ee 0x169c0a388f50722 0x21203dc95109fe) (w 0x23d41c8807b0ae6 0x644084407b828e 0x2bdc0a388f50722 0x4e44038af500f6))) (q (q (w 0x25444b5896f1186 0x129c2508afc80f7 0x15cc0e783b3081a 0x201c04480a30332) (w 0x1e3442785b3022a 0x25f443589930b22 0x4c40aa8151198a 0x51c47a839100f6)) (q (w 0x25ac4b785a70d0e 0xfe4414407b92a2 0x20b4108807a810b 0x258c017401f803e) (w 0x13bc296407b803e 0x6cc49384cd08e6 0x2a2c4be8131029a 0x1e3c3c689d91326)))) (q (q (q (w 0x1a2c4b785a70b9a 0x258c1f9821111ea 0x7c4a8850d1226 0x1ee416807b0d0a) (w 0x2bda084cc5919d5 0x32fa08ac951042e 0xef40d98c59006e 0x15cc2498495022a)) (q (w 0x13e440389270126 0x254403d84e909fe 0x7c14083a9105a 0xc74403403792d6) (w 0x16c43582a503fa 0x7d404881091942 0x22c403407b812e 0x213c0978203006a))) (q (q (w 0xef40d98c5900f6 0x1ee0fa80970ae6 0x1e5a045c59112a1 0x2294635802b1422) (w 0x1bea015c01f063a 0x17fc47a895b175e 0x258c017896f07e6 0x21ac00f89510a1a)) (q (w 0x7c18e82a70056 0x328427281ea8057 0x160405d885302ba 0x2eb42e9868f049e) (w 0xbc1f985ff12b6 0x2544292853f12c6 0x2464b58927003e 0x7f440380930055)))))) (q (q (q (q (q (w 0x249c0fa809110d6 0x14944a8801f00f6 0x20b414083a912d6 0x213c01b833b003e) (w 0xe94347402b8116 0x5d43b7801e806f 0x254155407b8056 0x169c5ef8205100e)) (q (w 0xbc41b5826312de 0x23d434583230286 0x244c4b183a507e6 0x40c342801f12a2) (w 0xbc03d89270056 0x2b5a03dc01f12c6 0x21ac2ec88070782 0xffc4be820507be))) (q (q (w 0xc8c0a18bdf110a 0x169c01783f311ea 0x40c4a889630d0e 0x7c1d2807b0056) (w 0x7e00f804512de 0xae2e88937140e 0x11642085671085 0x61a03dc2730551)) (q (w 0x126a045c1810e72 0x320c2d285a10b26 0x24e2d382ec8123 0x231a04ac46708bd) (w 0x2b3406a808b0e92 0x32dc1e6408b9726 0x35622b8b5a812f 0x26644c9834d06d1)))) (q (q (q (w 0x2cb460541098d16 0x31b413182311366 0x1e452980d70522 0x145c3fa853681af) (w 0x4be3848ca4822b 0x273a06bc0d70f6d 0x6b209cc5930b12 0xa2a0a3cbb5065e)) (q (w 0x57613287370e1e 0xf4430a89f716c1 0x9d41378397114a 0x6b60898b608323) (w 0xe1c0d9c3f7151d 0x9f40d641eb865a 0x6b645281eb183e 0x1e40bf865b0db9))) (q (q (w 0x169c0778b0f124e 0x6b446f896f15d6 0x22944e389510402 0xe1c015882d1186) (w 0x23d45b5884f065a 0x25145b988f4835b 0x94c1af41ad835a 0x7ae1fd89c307a2)) (q (w 0x80e0018b41114d 0x1d443d9808f0901 0x25bc4b582c309f2 0x8464a88bad0c66) (w 0x8043638149109d 0x169c27c836703ea 0x25440a1896f12d6 0x249c03c86b30422))))) (q (q (q (q (w 0xac41681ad1186 0x7ec2d48366835b 0x260c4c9841c8423 0xe6c58781ac84a7) (w 0xd7a0d6c39b1416 0x24da12aca991832 0x1a7a13bc5950b22 0x3b20a9c1d102a6)) (q (w 0xaec3b485190762 0x2e405b80b512ae 0xaea076c89503d2 0x2dc4ab8585076a) (w 0x29c44a80b903ce 0x58c3b440b78152 0x98c62e41d18b8e 0x287c1e989030602))) (q (q (w 0xb1c4f941e7912a 0x1b0435285930a26 0x19fc1a086930eba 0x8c4ad82630646) (w 0xf4c48182e10602 0x22544aa8a1f07b2 0x1c843e883c11212 0x15bc22841e783ce)) (q (w 0x142c145c5370a76 0xa7e3458a410a9a 0xaa631985c512b9 0x255c26084e103cd) (w 0xa7c3f2828b0a32 0x23b40a988250262 0x7bc4ae859f03a2 0x28c0e180ed016e)))) (q (q (q (w 0x2a40e0820d014e 0x5940af8768816f 0x3b44a480b7127a 0x28c05480a7041a) (w 0x255a05bc1c10386 0x2da076c5bd0b76 0x2de05388951386 0x313a0a9c31d189d)) (q (w 0xad40a98417074a 0x16c2fe41539892 0x31240f481d102a6 0x1da20a9c20d0346) (w 0x3441808051052e 0x136c0a982bb1206 0x2e405184e109aa 0x83405b872d12ae))) (q (q (w 0x225405389c30152 0x16c26c80d082a7 0x240c0d08769009e 0x54c25d81ef03e2) (w 0x1cb44ab80b91386 0x2a4053820d112a 0xd1205cc0b70146 0x1b2c1b581830506)) (q (w 0x1fac45d87370dce 0x256c33f82a9074a 0x25744a483230d12 0x17f2076c0ed127a) (w 0x3b418082bb1892 0x3bc05b8895082e 0x209402d805d014e 0x8c0e888ed0232)))))))) (q (q (q (q (q (q (w 0x7bc0f48131024a 0x28c0888769016a 0x2a405c81bf041a 0x240c6248be88153) (w 0x7bc0f4805d0152 0x6fc05b820d112a 0x2e40888769016a 0x29c44a89c30146)) (q (w 0x24bc3d689488147 0x50c17840a38146 0x2d42054c6851896 0x12ea05bc98105d6) (w 0x2e6481831b1386 0xdf20a9c9b912c9 0x31420b2c273113a 0xcac19441bf93ae))) (q (q (w 0x70e3ab89248383 0x7a0e8c12506e1 0x250c49a81e78b1e 0x2964434420d929e) (w 0x832145c131027a 0x290c492856b0ade 0x251400f8936853f 0xf645288bd88553)) (q (w 0x2c3c49a42ab824a 0xc0614f8022858f 0x34341a28a2112b1 0xca619188c10cfe) (w 0x29143f584c10c75 0x27b455287370376 0x3fc5df87b10e5a 0x1c5438d80ef01e6)))) (q (q (q (w 0xb0c390874d0652 0x21a449a83e907c6 0x1b540a18227119a 0x2304487895f0b4e) (w 0xc8c2ca884d0d12 0xca614b8c508377 0xd0e28b8465178a 0x8e46868c7703ad)) (q (w 0x99c13288e112b2 0x1d3433f890f12be 0x75e46088f30646 0x40c68688e112b1) (w 0x1db44348343126a 0x165442688c103ae 0x23cc0dd89430646 0xd362c7893483af))) (q (q (w 0x26645ed88690686 0x6ec4a181d70e42 0xe444798595109a 0x25ac4b684090d1a) (w 0x75e09189be8377 0xb1a1a1c2c71249 0x70c415894f0376 0x253c2c789250602)) (q (w 0x2c3c1a641bb92d6 0x250a180c96b074a 0xc040dd435592e2 0x1d0a0ddc925129e) (w 0xe1633f83018d26 0x22d21c3cb6f17b5 0xe8645c83978b1e 0x143460d8cb31381))))) (q (q (q (q (w 0x1b7434583230cfe 0x4f44c743a99836 0x2b3c1a143ab8262 0x21a21a1c94f0722) (w 0x16644b68cd315de 0x7d44b8893512d6 0x334c43443b1874a 0x25b44b586d50b2a)) (q (w 0xec64a783b11286 0x7d44b583a9058d 0xd0c47983b11182 0x70c415829f0046) (w 0x6ec20981bb124a 0x15ac209868e8387 0x6ec49281c31286 0x2f6c398897a8377))) (q (q (w 0x1a8c698853c8387 0xb1e2c38ad2853f 0xd0e0f684e303d1 0x5860b4816118a1) (w 0x30ba0b4c11318a1 0x27ca1d4c0231546 0xac41643b18cde 0xbbe2c782ee8057)) (q (w 0x11d21d9c01d15f5 0x17fc3d543b581e6 0x22e44e8861b0862 0xef648f893b1292) (w 0x14c45cb83731785 0x1a3c2ba88eb10a6 0x3bc1a28321074a 0x127425085d30cfe)))) (q (q (q (w 0x15c42b785330582 0x934011858f11ce 0xf3647a85d30462 0xf346058533076d) (w 0x2ebc62287eb0d96 0x23ac47b86930d0e 0xf3634788e911ea 0x302c2f484490c61)) (q (w 0xf7612c83d38ba6 0x2cdc32084e50185 0x280447340c3855e 0x18c424e84a10b1e) (w 0x1e543fb80c318ca 0x16543f4883b13ba 0x23cc47b85a70b8a 0xdc34784110826))) (q (q (w 0x174c5cb863311ea 0x17a416d82dc87e7 0xe9c40b42dd92fe 0x1a3c47583f307ef) (w 0xfce347839b11d2 0xffe236821f13ad 0x1aec255825f06a1 0xffc01887bb02fa)) (q (w 0x5f62e980370a2e 0x174c0be80c91621 0x5f615782588193 0x32412fcb2911cd) (w 0x95c63240c987e6 0xb04318844f0bd2 0xabc13d846f093a 0x174c02f85f70bea)))))) (q (q (q (q (q (w 0x339417a88d286a3 0xbe450f42f58ba6 0x28440618be11886 0x246442c883b063a) (w 0x1e542a485950fee 0x169c27c87e913ba 0x23dc1e688f30b8a 0x18cc47a8879074a)) (q (w 0x205c2e988eb172e 0x23a42b788e50ae2 0xf36064825f0ad2 0xabc227849d0c81) (w 0xe62f38c650072 0x13e4302808f0a5d 0x23e2e98b970c66 0x1f9c52987b911e6))) (q (q (w 0x1e447b85c50fca 0x15a440b88e511d2 0x163c47385710ade 0x2e5c31988f50192) (w 0xf3445685d311d6 0x2fec2b682a88193 0x347c5d443cd8eee 0x235400b43f384fa)) (q (w 0x112e05f881e881f 0x20b222fc5d319c1 0x1dcc68443cd879a 0x174c00a855888cb) (w 0x2c1ee82b1055e 0x11ce3188c6488d7 0x174c5cb84e50c81 0x125626b8504890b)))) (q (q (q (w 0x2e5c24a84850199 0x276457244858ba6 0x1a143df87b50d96 0x309c4718464897b) (w 0x174c1c98273158a 0xcd428f8bc28987 0xdd62e9837516ba 0x294c262c7b9011d)) (q (w 0x1312265c7e50fce 0x11ac25244c595e2 0xeec24e8ba9145a 0x11ae11585d30c82) (w 0x26cc26cc3f308dd 0x11ac13c863f05fa 0xe443478569161e 0x1fec2d384b888d7))) (q (q (w 0x55c2c78939116a 0x11c424381bb019a 0x894471846f0552 0x26cc1f98131096e) (w 0xbfc0c58c6508e6 0x2db413c863f05fa 0x2c1c8868f055e 0x62e2e98b9708d6)) (q (w 0xdfc203843305dd 0x19e407380eb01c2 0xaa422384a5066a 0x5d41c8868f0aea) (w 0x246a070c5d3172e 0x22d449a87fb0f9a 0x2bfc44b8aca81cf 0x14b43ba86e7030e))))) (q (q (q (q (w 0xa641d480e70d0a 0xb6c1698485039a 0xb40d8850b0c32 0x134433c85e90012) (w 0xdd4609803318c2 0x540708b1d06f2 0x11cc16082b10856 0x129c27085f91752)) (q (w 0x62c32083bb093a 0x2e5c005802308d6 0x3241c8822b0ba6 0x28ac0b240e182ea) (w 0xf32073c3910456 0x1c50b40eb8b1e 0xb0416c8259093a 0x62e2e98b9f1816))) (q (q (w 0x11ac07080eb0895 0x3242e98b9701ce 0x18fc630810a81c3 0x214a073c033093a) (w 0x174c073889909b2 0x73a075c3910456 0x17dc50f827d19ce 0x211c66580eb1492)) (q (w 0x2fc0c580330b32 0x208c2388bfb0ada 0x8ac00585d3139a 0x3ae1c889510d1e) (w 0x9640f280350399 0x148c112862b0576 0x120c5cf8c0b0582 0x174c52485f5143e)))) (q (q (q (w 0xe44347822b0016 0x83c2c185d68217 0x4c44db80350a9e 0x336c695825908aa) (w 0x2e7c60582c10c56 0x19fc1c8822b0ba6 0x296201ac00b0046 0x1f3c33c88631672)) (q (w 0xcd44c989b9002a 0x1dac15782b1094e 0x14b4239885318a2 0x10ac2208483088e) (w 0x211c0858633006a 0x40c2cc850d1192 0x1a3c2e9892d0aea 0x5d44a886930cfe))) (w 0x1a1c005802301d6 0x561c889531276 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,27038962371691307924477244879602800917233873002504),(2,8412530502476195242009),(5,15369429173),(6,981897982155833478),(8,14362935459),(9,119860593524871),(10,8449572672639746768992),(11,119860593524883),(12,421967749017621098016838501415330152333316),(14,11073994836),(15,8322211925),(16,419247151880939454853230208444748456411142),(17,1474612),(18,828762948696744071),(21,12147720216),(23,761166618121920597),(24,1017932277471658191),(25,116561655931021),(27,1769641),(28,4848080272190633986945066659545253),(29,13356032097),(33,86441664369572614550798343),(34,7932802595705986809884),(36,125358553464929),(38,125730867955240634914242567),(47,1071980968343355560),(53,824256049930616994),(56,99136086627477144262221829),(57,10330361345906179227665),(61,101167352062088),(63,118211795779732),(65,824256600089026710),(66,100617260621977),(67,968361341193584766),(69,381130708009815835395019783644329325830162),(71,911223009280366027766162071560),(72,8276094665860639745236720230613024),(73,115457101809206639528173615),(74,972891882211385479),(75,63473212956935285967132795003677802524),(78,7379454324941129851014),(79,10330415389651463372805),(81,8412431456273702166628),(82,1745049),(84,160630891486083492514140404995917533618196),(86,89464237222577360865640456),(87,2576168112700828905866535981408297),(88,14610172612438741082118),(91,519972560441801814625563555334750055358508),(92,549698878387692532640177594510),(93,72241656614175694682063007),(95,116560514719828),(97,8818336395886077386897),(98,125909249663140),(99,13490266265),(100,15369420854),(101,61964864567030738534408327),(106,99135754568063921825587208),(107,111531855936649796983791641),(108,124824616366432827151122451),(111,68312389455026564260602003),(112,15368724534),(115,591799419484704221502037557405),(116,68312057260491605282103451),(117,1031424931256860696),(118,2665249425799409813441744855700489099672731668),(122,10330559504839942021139),(128,10330559509787341668357),(131,983009019136208714960300400665),(132,15237402456538739040278),(135,99516339626118),(138,8191327264458348445828),(141,1076479072627450006),(143,117110136447129),(144,8707894651365021622478),(149,529900603873446858035872211110),(151,106691873013548586677510161),(153,14647012049144898576388),(156,309518863839948897597243539502),(162,983027758704023976658424029188),(163,542275168120232788854517784721),(164,564565040593572290088397963421),(167,8456511573),(169,15237582630764162170974),(171,963886876879233110),(172,7969961814378463568007),(174,1072091741169988442425332670500),(176,118209782145156),(178,1031425482019979433),(180,959366236432547972),(182,4624924235346892072202711593943140),(183,963870386419859607),(185,104465887043719),(190,810744151469760644),(196,8412670161343711182921),(197,8449572666043549515944),(199,7379521872338403491912),(200,959366237774995580),(202,7969880750134456926341),(203,465557787926267289346858297567741246504979),(205,2150128559605231334346751075393563),(206,314472437570291788827159412772),(207,10404391531424638009371),(210,7600977380114030616710),(211,3023145),(212,1017936125426548911),(214,117110136438908),(215,14429790361),(217,101167352135855),(221,917576),(222,17946687563788351913046159082423320596),(223,7969961829221199396996),(224,262463237633895815541051154436),(225,38388006882151508784439321),(226,6936696433976968110220),(227,14647043593583743614985),(232,7859128208854828843105),(233,106389051217820016693207063),(235,7969952822025367298181),(237,7969961829225025052831),(239,8228094621026117386380),(241,564556275143456272935235666085),(243,6510272597),(245,69218050657935525412069524),(252,1022439175701061830),(257,56826890406608876833274516420352483347),(261,828758550046343313),(262,14363033712),(264,240186664709748228623375212566),(271,1017922379652071575),(272,548888),(273,27112800355),(274,1941645),(275,28412966877248819520938009),(276,120411020501188),(277,163),(278,6789217066326523355284),(289,7859128219852428533917),(290,99517749108905),(295,1031448571831197829),(296,828761848849604741),(297,567659611813011893058883995680340290224132),(298,69219010019235597269770404),(300,810742502202318980),(301,250085952787394322802864758806),(302,1026915284316102788),(303,14228570166),(304,1026919682631049348),(308,767611684758356772547232710662),(309,19949268479188366558019588),(310,170158797070203461017491916287379673071620),(312,68312315600479230769889449),(315,14227873821),(319,819750800968704134),(324,257515709381291294091886379016),(325,6752310033289857671191),(329,257506036793989633953746829320),(330,56826646978078644877256099148169682950),(331,7859159740101816459411),(334,13577312602188096593959),(335,59155027340310336708083173493309874217),(337,68915560930593840873668740),(340,14363033724),(341,527419887501220751721607962769),(342,1806001728584532012),(345,126034501659974902866935813),(347,14430150837),(348,8412562077158187901096),(349,102266259734690),(351,943344466074829032560735682605),(352,125909249654980),(353,15237582615368918556697),(354,37480611392548597034950684),(355,119687567288487813055086658),(356,107598678058756990325727277),(357,128452353101016640017170444),(359,6653432566578965862610439078215684),(366,69219341880469543971930260),(370,48664909515185314478071863),(373,14093884491595489370191),(374,115457101809206639326847023),(375,116558702551137),(376,423330872915607263595841219272227271393300),(378,8449586183438494670980),(379,257522057164249056065618214932),(384,314474553264303625318252920892),(391,1067465274222256264),(393,21104030014093996422233764457689235500),(396,2878016373708751700007),(402,3434717673673645988339221014867557638708862996),(404,64382236590914080435388548),(412,837771247731761301),(415,3579060206902842753046),(417,7637807818416556556438),(420,14130714927699797540944),(421,12986944728737324982289),(422,116556622069857),(424,71939535839743076782751912),(425,8449563658844429009064),(426,117110337306710),(427,17614319690372888063773096886073966598),(429,8412526029114077519893),(430,15369609357),(434,1396149973036613654),(435,240188780329932554224498057238),(438,819741999438700567),(440,85770296492129),(441,138004750090439),(443,116556689285217),(444,8191322751510859112615),(445,963862685744357416),(450,314474553264267588822505062453),(451,38388006895662307666550809),(452,124259243729031),(454,824256599887782050),(455,2109610787560103656660682154418201),(458,7859137222103276896404),(459,954855488368681000),(460,1026920232118362265),(462,7748791630851748451635522859499567),(464,116559507857448),(465,792726454291079303),(468,954862087518232597),(469,64079820749594892020424727),(472,517249969098023311461261407400700556984364),(473,846777347407331412),(474,2656641924127200026630),(475,954863184950075446),(476,479138343962291102634094280808997119688736),(477,16040648878),(478,37887338810752079046000128282295967764),(479,292170473846215007778004713492),(487,15200626083974951534672),(488,103915996954786),(489,125908376977572),(490,851279847053607069),(494,8449568151447195156612),(498,14093884494344268242975),(499,15973785726),(504,38085074311364760144543774),(506,53500944979185885357678734),(507,101717039824920),(511,68312278770055771717959815),(512,3456776136663042996694436503295029230797209604),(517,126034501659974902867107860),(519,8338856175002692501651),(524,1491011),(525,257522056610770156716539805716),(526,484618917385840316845448570179328858570756),(527,12618523288959755993175),(528,118211258949768),(529,887298196832829572),(530,896305396087570564),(531,950348591616016516),(532,124804368744580),(540,11953868503918762827780),(541,11363577188362718978073),(542,11953940565911115702276),(546,972894630990553221),(549,116560514154520),(551,954875284611965060),(552,1026932878649892996),(553,1026937276964839556),(557,495202312986999510088120868889),(558,1468220762757849094),(559,125908578640005),(562,1017931176953176233),(565,1076486219318616232),(567,963883583378350214),(569,8449626711437027410088),(570,324297107731267590),(573,8412733229888825794758),(582,68916741666351189388239046),(586,131405666943176),(589,15053020595190753755202),(591,923326993851793540),(593,26297162157928486757777430),(596,14020088513050473570349),(597,1031444175731146949),(599,1477237857550147654),(602,1031448573509222600),(604,34155733495824480477560849),(605,67102393593621030745907342),(606,13614079969752927993876),(607,85770363707489),(609,125907504652457),(610,128456817451800197893267464),(611,981899631221940350),(613,115763096345846591558852616),(614,15237582624165011775561),(615,38387564205347329960124424),(616,118209782366367),(633,12101532540046194319368),(634,539068416266718458408634578121970246172713),(643,14027391120),(644,14967029918),(647,32039670540121858879045636),(661,13134590742770001485897),(663,99136086640987943144554504),(673,122060220833990),(674,93700089376344875878244402),(675,67299104185161602345273341995785592853),(676,12987079838375883300889),(677,1540282755446259734),(680,28412966809682178847457288),(684,1126024165952250003),(685,122608969900183),(701,2292169806059954773563903186337800),(702,14966956190),(704,591803651315445253604919025761),(706,9224371956382870790301),(728,122407650373614628820762655),(729,12987079847173117173777),(730,34897321296803696484846055595743661010020081106975),(732,144295676237479092629783422816950273032236),(735,64684874009295898050478222),(736,118761551470739),(738,14093884498193632993367),(739,959367336615452819),(741,1017922379652071558),(747,940906064615366425802739499124),(753,8458074322377402419127344983253045),(754,57430913236229548078710929),(774,126037232120380733033979986),(776,115154169283443240294711316),(777,102266125492391),(778,815247201408401556),(779,16846110906),(782,1396163716931960851),(785,309519165997544756919495245870),(786,1540282755446136851),(788,2576145827362085644327847054663753),(790,15906668748),(791,15168282822),(798,7464832944337904382841231724101673),(800,16040706222),(801,14429905049),(804,8449626715836416032917),(809,11363757332347545362452),(810,689132665060360244),(811,1540298698364862486),(813,1022594089789682378349849796630),(821,128150638416193211930918962),(823,1711436585125765173),(824,756690507694612520),(840,14094442945647475433566),(844,4381488278381025780342687930662952),(846,15238028470082760794137),(853,4259615217133325848005234090235629674240065566),(854,14093884491595690663998),(855,257515709381282286892631638024),(856,1751936540138848260),(858,14499438108649850052614),(859,68176231145545),(862,1823994134176776196),(863,1842008532686258180),(864,1720444882952609847),(865,14295695513),(868,13490389145),(869,3547445),(871,1769972931565568044),(872,118210990366889),(874,69824827285535),(875,2393581841383643347899954636177416),(876,14352044320389790793794),(877,972895731105652807),(880,14430150852),(882,3514649),(883,3547417),(884,3318043),(885,14430150804),(886,3547423),(889,3318049),(890,3350817),(891,1761433),(892,1720444884026351671),(895,3252519),(897,2150158273491089243907087965470759),(900,2892073),(901,3481897),(903,3547433),(904,11437373169107428777991),(905,14130728411007197528100),(906,1783483730447679532),(907,14942340130748496445506),(908,14496899225),(909,1842030525603495980),(910,126035018231867610875183154),(911,1932097572764778528),(913,7969930299079092641925),(914,3121461),(917,38387896201690914952200230),(923,3547447),(925,32038674285319895036256262),(927,10330613570575056158737),(928,959382182505652377),(931,3252549),(933,3252551),(934,11363757328498919055401),(935,2878016373705731522564),(938,3023177),(939,1646745),(940,115460754273542633706758238),(942,28412966863738020437475350),(943,3252585),(944,119688268305301608539471938),(945,8449514109901403922566),(946,7181353014),(947,470472832268456841484048564264),(950,38388006895662306659917849),(952,67101729398244386517762198),(957,3726625148993387438105),(958,71939424587250003861717014),(959,14295572633),(963,12101573059248096878609),(964,11363649242107861958661),(965,954843394345042004),(970,12987016787982039588881),(971,80273342496892),(973,80273342496894),(975,26297272838395678129823769),(976,3449189),(977,3481957),(980,959350843269759088),(982,125351037247573),(983,963850593599782998),(988,3481969),(989,819735405523927094),(992,124826092412252981700476978),(993,684627416702812184),(994,80273342496864),(995,125908511170695),(996,972894627769163909),(997,2924825),(1001,2576128491667288936085707345477676),(1002,107598382910851808959569961),(1007,2576175540341064627155384631164976),(1008,287232617701125675311106826259),(1014,684626311486185496),(1015,88521356574736),(1031,72241656614175693541277830),(1036,12617964804669589348377),(1037,126034796825896133218549796),(1049,6530877072654526980236),(1050,68915560930597689768616102),(1052,983027758704023976658423955460),(1054,1017931726776090792),(1055,4612194980714644938793),(1065,15168291014),(1067,122060220833954),(1069,38387453493361538668937248),(1079,72240180694483270016049288),(1080,14020088513050473963580),(1081,31435797854053563319525396),(1082,126035128867289459990233148),(1085,972894631593811989),(1086,940942028867007175288410374204),(1087,84628386433217747979804692),(1088,3579060207449779937300),(1089,8412733229889027211465),(1091,1022576859312876600807204790276),(1093,972895730300788883),(1097,14942159953224739758086),(1100,16040706239),(1101,10330559516384881221654),(1103,125357748199465),(1104,10957874945921974403120),(1105,15975317239537992892433),(1109,8458074324795586113269525281054740),(1112,279807093712985176152765308945),(1119,10330505466592283009046),(1123,11953868503918762827785),(1124,124258304319623),(1125,103366241173637),(1126,38388006882169101574660118),(1127,38388006895679900456771609),(1128,524943402037294886083166781524),(1129,8449563658843288051844),(1131,534855082711522775972787028022),(1132,564557484216872355952596328596),(1133,38387453493353840409575455),(1136,1031442525658202280),(1137,8006855311323586551974),(1144,124523971615287521317396521),(1149,968389381894357087),(1151,257522057164172478927826354196),(1152,56825417187140972093513861),(1153,102266460979345),(1155,14647012062339038109700),(1157,14093884494344469831742),(1158,292182262238226981049451331604),(1160,8191327264454925869188),(1162,6653437518338606477285825278672921),(1163,8782815728214594245561315152437286),(1177,981901280825409620),(1184,7674638256168252850309),(1190,2150158270771006118244577354039340),(1200,881448370989410184924271812644),(1202,14093884498194169970782),(1204,11363757328498918924313),(1208,14430150840),(1209,29319919473846178935914516),(1210,855785096552554646),(1211,6936804533563372576901),(1212,14093884498194169839678),(1213,14093884498192558907423),(1216,1720444882952806462),(1217,3416421),(1218,3023205),(1219,977397681265107096),(1220,12618009843414641926169),(1221,118761551274131),(1222,11363577188362450542617),(1224,905324691983769735),(1225,3383639),(1226,2810185),(1227,1481735960290443286),(1228,3383607),(1229,2547993),(1230,292172589650934328110566522900),(1231,292179541232660548004851425302),(1232,14093884498192760234015),(1233,3416445),(1234,89464679944432381115809817),(1235,15973376166),(1236,4605248179172709738345306038479912446600773657),(1237,84628017435285879810891796),(1239,12655038443398636167190),(1240,111225344855139287552073769),(1241,15369552038),(1242,11437512784544503603222),(1244,3383679),(1246,49183728018801822476074895379515113478),(1249,105014904504479),(1250,12415582260),(1251,6752310039886927437847),(1252,119307279958088),(1253,119302649348120),(1254,119303454654488),(1257,10330505457795518857223),(1258,905324691513966727),(1259,972895731106103431),(1260,3416405),(1261,124258102993065),(1262,3514721),(1263,972895731106521238),(1264,14056950439162633568278),(1265,846789373845033079410140831769),(1266,828762948696875158),(1267,125909048352865),(1268,103366375415941),(1269,102266461036706),(1271,85771571437584),(1272,1855536379099480096),(1273,262470492037476332793191841836),(1274,846777897163399315),(1275,959370087072440467),(1276,4848060460011369661682997502476420),(1277,3416373),(1278,25692699239112873404039188),(1279,89464237222577361335427080),(1281,130855172759721),(1282,15237542059880044871702),(1284,837770697103425672),(1286,972895731106177159),(1287,1819512527466643500),(1288,828759099802001543),(1289,837769048305770632),(1290,99136086532888357612363801),(1292,2150098843603716459575852614696964),(1293,3514711),(1294,117658348167263),(1295,103915527094429),(1297,12544240880419607224340),(1298,1076462577402609826),(1299,855784545185898643),(1300,1769625),(1303,7564011834922329342097),(1304,846777896760828064),(1305,828761841332428821),(1306,2531625),(1307,11363577185613537116185),(1308,1391626030229389320),(1309,1031448571629871240),(1312,3449175),(1313,1769653),(1314,28412966863738020437499911),(1315,11363716799950899028004),(1317,12416524312),(1318,1026930674525446213),(1319,11437512784544503373843),(1321,3449161),(1322,257520848090832965900827885576),(1323,257520848090832965900962103304),(1324,100617260621974),(1325,63145550647122476797166260155119534116),(1326,4686035992510107934751),(1327,68916594042845807321866372),(1328,1585320401457225760),(1332,7220825053633943386419414843031561),(1333,11437512784544503603238),(1334,2924853),(1335,2695479),(1336,7969822190145161576581),(1340,2810167),(1342,391227440384182357521179516953),(1343,89464348029142593159110694),(1344,6752269528384962347140),(1346,83569393967128),(1347,116558433886232),(1348,828761848245624980),(1352,75564874335441879278280861),(1353,1031448572972146821),(1354,15167725703),(1355,828759099802157065),(1356,1022420481855627428),(1357,3514697),(1360,12987016787982039646225),(1362,1787965337157812228),(1365,99135643779503741924089881),(1368,402925895412839655227847941330134601334792),(1369,6936804533563708219540),(1370,1022576255735541137062188507191),(1372,828762948696719495),(1373,79173293318185),(1374,14094172729670101811310),(1375,7895855044022208176169),(1376,99136086609449551411879961),(1378,14497013929),(1379,1026930671908069381),(1384,62870636594538024132477063),(1385,14610298737421724516418),(1387,7010609525905987723409),(1390,963856090553655382),(1391,2531609),(1392,1391629878721413128),(1393,2924873),(1395,14227996769),(1397,828761849185280148),(1398,11363577184513824161817),(1400,3481929),(1401,972891882211311751),(1402,79173159100457),(1403,85770229260373),(1404,14647097636781151133702),(1405,103366375415972),(1408,104465887043734),(1409,954842291477291049),(1410,2352974937655355013874126740987924),(1411,71939425159275335990698153),(1413,1026899886588960809),(1415,14295834808),(1417,900805695770468424),(1418,828762948696924319),(1420,14093884498192089202719),(1422,14430052536),(1423,4605276765716465124106420426129301742576713772),(1424,64383085150145370989338758),(1426,2109620691987628867296612329979912),(1427,53199119357155448965939336),(1428,12214509622),(1429,7895918079571503816727),(1431,10957897434779428896790),(1432,122060220833993),(1433,88521222373392),(1435,16040730798),(1437,8449626707038980866180),(1438,14020097521898996146236),(1439,114856365533520330727522364),(1442,881448370804924729784841445381),(1443,3813588059840100953665745196412329075820142596),(1445,13134604256868827963428),(1447,1396146124343336982),(1448,2576128490155799620174094440783916),(1449,12986944728737324933137),(1451,99135754491495030974652441),(1455,15089819494550180372486),(1457,549707643026093256057979797638),(1460,10921224649951181832200),(1461,117110270763165),(1464,119311306506264),(1466,8412562074958963245224),(1467,470472831936374912462766710939),(1468,109957673033800),(1469,119688342092277903713206338),(1470,828762948898177174),(1472,279803768797938268057018507284),(1474,950360688727081095),(1475,999917328065151126),(1476,7969822190145161560199),(1477,68915560935102388437680260),(1478,15168028838),(1479,266401423530833523479219857332663364526229284976967724),(1481,10330568516987066195975),(1483,15973761121),(1484,15167512673),(1485,15839568036),(1487,15839568068),(1488,107599010140684363212816420),(1489,14093884498192559169598),(1490,6752265023136403062824),(1491,972895731307823254),(1493,828762948696793223),(1494,15973785697),(1496,119302783664152),(1497,119304528494616),(1498,57430913245237297223557265),(1500,99136086640974748669124625),(1501,85770296361045),(1502,15237542077474378661910),(1503,4427119891651573693960647503465179189317148693),(1504,19948973304261589440970756),(1505,137454323122354),(1506,118761551708293),(1508,1071957878666215574),(1511,12617964804669790674951),(1512,539798683504848137909903179916),(1516,103366241173652),(1517,11437553313092724842521),(1518,972863841443692692),(1520,465521071705446415068332007572),(1521,103669890568996971143118898),(1522,119860593524832),(1523,7969961812179910049889),(1524,124259780837511),(1526,972895731106242695),(1528,13171484235866900856912),(1531,15385039467770878173204),(1532,14094204276308305494078),(1534,8412237777296106790979),(1536,986407079945396372),(1537,125907571695751),(1540,250093206342352544623625445398),(1541,15369535652),(1542,15906472125),(1544,99135754523024077261185092),(1545,8449626715836684763268),(1547,98967322140813),(1550,99135754568063921825587268),(1551,824258249289384084),(1552,16040706225),(1556,828759099802173573),(1558,855785096552530089),(1560,1067448230181314708),(1561,1540340480276619286),(1562,1022421581367271574),(1563,950360688592978068),(1564,262472305868963647901279993884),(1568,1932119558366347284),(1569,1017931176953036934),(1571,13577880060690827116624),(1572,1022421581635739802),(1573,11437373172956055117849),(1574,14295834793),(1576,9798992004),(1581,84627943648308485461057558),(1583,103367843486942513972305945),(1584,954875284611965077),(1585,124809201172684),(1586,8707894651362471149736),(1587,93696437024583479422476329),(1588,819750800968704151),(1590,89464347903039054343864345),(1591,7969952807728763314326),(1593,11363649245956488470569),(1595,11363757363134139375652),(1596,126034243319974085320417305),(1597,855785096552529959),(1598,99135754491495030840434713),(1600,123315045795675641727295554),(1603,111225344855152482161336337),(1605,18777495616067495222851165422361100332),(1606,1076480171736342663),(1607,297098986820909888007771796829231373442270896157040644),(1608,32038674249289998237229062),(1610,202317321011280),(1611,117112082866372),(1612,10330568516986596392967),(1613,8412530535465772695652),(1615,945889557857643590370040889423),(1617,732949363141852782238491541510),(1618,89464680084040120937947153),(1619,855784546461016199),(1620,88521222914078),(1621,8052963389933746529860423050739716),(1625,15237542093418975084594),(1626,13577312604388730724423),(1629,14610330271413866733609),(1630,14610384314611207356482),(1633,99135754523020228232028167),(1635,29961965646353279914391515904291907012083186728964),(1637,88520954478620),(1638,7010591510957521100935),(1639,8412471955129001803800),(1640,119860593524860),(1641,88521357262876),(1642,88517128732700),(1643,114859316620751259287593005),(1646,810731502253547541),(1648,1031448573979041925),(1649,2292174757820739162940198124306436),(1650,125907236200617),(1651,707149264137011296),(1652,4503165401820218841489587874013326),(1654,127245530462460982172885090),(1656,7859159740101682143365),(1657,3505205672211856277508),(1659,125908377215140),(1660,50175107423898830956134422),(1661,125908376952965),(1662,37728980719132320828001134080784482580002718793732),(1663,824246153117728864),(1664,115457101795695841719599151),(1666,7896102784337878179975),(1668,12282306710),(1670,11363649242107862130708),(1673,1657383493724545097),(1674,125909249392804),(1675,97318121488400),(1678,881485243337588897205826887716),(1680,14315123807345938309124),(1682,12617996332613679366151),(1684,12618104422856517148694),(1685,828762948294164630),(1686,12416172056),(1687,84628386433217748785111057),(1689,7969930299079226876039),(1690,107598678045244540498288645),(1691,10330505459994743455761),(1692,124523639551377846750167076),(1694,15385107033861393260580),(1695,881448370989410184922258546724),(1696,7822068051783578886153),(1697,732891939054826197901163962393),(1698,495231632795869496454140788870),(1700,4612194980714175078429),(1701,8376944686985552994818397932314679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562534 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129c15886170ab1 0x9f4237847318a2 0x17dc2fa8449089a 0x54587846b0316) (w 0x561c8800b0ba6 0xa3c1188649039d 0x1d6c50f870f122e 0x238c23e826304f2)) (q (w 0x181411585d308aa 0x1664423894f123e 0x10ac4a8868f125a 0xe4458e89710066) (w 0xac40048bd0806b 0x11cc6098c61041e 0x127425380e7143e 0x17e42fa885304f2))) (q (q (w 0x8ac2e98033006a 0x2c7448f807902ea 0x24b42cc88471172 0x3ac4a8801512e2) (w 0x214a005c3910016 0xb6424e8d2b0aae 0x2c5cf8c0b0582 0xe44115868f002a)) (q (w 0x2e07080c90ba6 0x130c0b288c90ec5 0x174c064800b0726 0x9c426e8c208017) (w 0x9cc1c989db0bee 0x9cc115806a802b 0x1ae115838c806b 0xaa41778bbb1259)))) (q (q (q (w 0xb5c16a8407038a 0xa844c8842900d6 0x2c3c13980351852 0x19d461686d11a12) (w 0x561c98ac5002a 0x19d44ed855708c9 0x9cc1c9837d0706 0x101c067406b958a)) (q (w 0xebc55940c985ae 0x36c06482bb04c2 0xa9402780991502 0x8ac01a8c290542) (w 0x22642728b3704e6 0xeec4ed867513ca 0x2c00a806b05fa 0x63403d40e18726))) (q (q (w 0x19d44f280e100f7 0xe4c17e83bb13b6 0x38600a806b158a 0xa846a280c90719) (w 0xe4c115807b006a 0x137c269806b04e6 0x54562855708de 0x280c5e489a700ba)) (q (w 0x561c9827301c2 0x33e201ac569076d 0x216430a81fb04de 0x165441d8243024a) (w 0x15bc40b88e509f2 0x23a42c788e7023e 0x23d411588f7006a 0x17600a88f311d6))))) (q (q (q (q (w 0x12a43378093141d 0x1e3c3c689a31372 0x1a4c19f85cd0e2e 0x1ae27c85a70d0e) (w 0x82a03dccf10651 0xf6c50f826f03c6 0x1a3418e8a1100f6 0x1fdc42c80938456)) (q (w 0x1ac0fa820503f6 0x165441d85890b26 0x1dfc2b7881711ca 0x23b430d88ef0832) (w 0x17401188f30016 0x5447b88eb11ea 0x5447a88eb076e 0xd601a88e880bb))) (q (q (w 0x5447a88eb00ba 0xacc3a9852e80bb 0x17fc037843501fe 0x3263bf83b680d7) (w 0x814267835714a9 0x83c04987f700ea 0x16242c9883b0486 0x15d447b85a70b2a)) (q (w 0x14fc09b836d0282 0x17447784190456 0x11c447a80c9102e 0x13e400588ed0bfe) (w 0xd400a88eb11e6 0xd600a88eb11ea 0xd4472856f076d 0xdc00a88eb11ea)))) (q (q (q (w 0x12c56088ea802b 0x2a6c0568c77137a 0x1e9c3d2870f0d96 0x23bc01182390bba) (w 0x1e433d861b0c02 0xd6476839b115a 0x17618688a11949 0x260c20580ef053d)) (q (w 0x26f40258ac08193 0x18043838753015a 0x27ca070c23900f2 0x23dc26785a7015e) (w 0x16242c9856911d2 0xf0c1e380e10192 0xe6c01188eb107e 0x1e401a86590cbe))) (q (q (w 0x22b430088ef0832 0x23b4479861b002a 0x262c62840358016 0x3ae2b780e7888a) (w 0x1b2c19380f31a19 0x1f5465d87a7154a 0x13a4036842b0c9e 0x20404a89bd0922)) (q (w 0x1ed4075803d08ce 0x3243fb883b0e0e 0x20fc45883c90786 0x180447784190472) (w 0x2c476861b115a 0x23cc00a89c50ade 0x23d4475803511ca 0x235a01ac25f07ee)))))) (q (q (q (q (q (w 0x3ae28b8537021a 0x3ac0ca811d00fd 0x1fe28b857113ae 0xd459486c311cd) (w 0x26e4355887c81d7 0x1d440fd89831346 0x1e463e8a550ea6 0x8a085c5930b12)) (q (w 0x3bc09287790816 0x10d429e811f968e 0x164c41d810b0856 0x169c26785950b12) (w 0x23d430d88f70d0e 0x23b430088ef0832 0x22b403c84f911ce 0x28343dd416591ca))) (q (q (w 0x20ec228898b0afa 0x165442b8bc50a6a 0x59447485170456 0x2c3c47580eb102e) (w 0x2c00a88f3006a 0x59647a8b2911ce 0x10d441d811f0a75 0x16542c485930856)) (q (w 0x1a1c2d384cf0216 0x13e430088ef0832 0x23dc30d88ad00f2 0xd242e2410b91da) (w 0x2e5c47b8633023f 0x19cc00588ed0c36 0x15a447488f50216 0x13e4075881702ca)))) (q (q (q (w 0x54456860111d6 0x239400588ed11e6 0xd459488e7161e 0x2a5443785f6806b) (w 0x58c653808307fa 0x20e339867704fa 0x27a44fa8bab18a1 0xe2c1158b1507aa)) (q (w 0x1b0c05f40eb865a 0xaa05fc82b0716 0x2fe4a780bf0b1e 0x2fc4608005129d) (w 0x307c0e8896a817f 0x253c11581b3041a 0x2fc29f832d0716 0x68c0918900817f))) (q (q (w 0x171c6538bb518a2 0x7ec402886907f2 0x8ac50f81f5040a 0xb8c381410b8366) (w 0xa4c2a885890b26 0x1654426810b04b6 0x1dec49a896d0b4e 0x6ec145860300f2)) (q (w 0x8c11c895f129e 0x23044ac8035017e 0x42e005801512d6 0x5440cc87c918a1) (w 0x16544268c6f0432 0x253c1a685710f52 0x5440448c5082c7 0x940b1896a8113))))) (q (q (q (q (w 0x9601a810b1056 0x4e2085c5a712d9 0x2bc42e282ed01aa 0xd0439087271372) (w 0x1c2463641398d0e 0x105c402830316a6 0x334c09c83c1176a 0x8ac1fc896d0b2a)) (q (w 0x1e4085895f121e 0x1d341dc41399182 0xb8c4fd879918ee 0x96c14986df0dce) (w 0x21a40fd813d117e 0x1a0c4af890f0272 0x230403c810b0472 0x19dc08c85368217))) (q (q (w 0x20ac5d983710273 0x2c3c492889f0216 0x25ac46089590a4a 0x941a683330642) (w 0x2fc011894f12d6 0x960058015006a 0x1fa05fc161037d 0x1fe01a822b02b6)) (q (w 0x253c573802506a9 0x331a012c0350722 0xcfc569410b81aa 0x5460798179038e) (w 0x295a0b1c56b1105 0x15842af84550b3e 0xd9c36d828882cb 0x5e603c81650262)))) (q (q (q (w 0x22d20c5c3910069 0x636461858f12e2 0x6320cacbe70705 0x31420c6c18b002a) (w 0xd205fc0bf170a 0x2a1422541a38c86 0x62c01a81a312e2 0x6fe28b8bc48347)) (q (w 0x59c26883f90329 0xde42de8852832b 0xfe433a83830076 0x4bc2d9403b89a2) (w 0x3432097c7fb1272 0x30c5cb41c595c2 0x19d40e283a90436 0x8ac48180230642))) (q (q (w 0x1c242a441cd8562 0xe041318939015a 0x8c11c812f039a 0x1e427c822b1a56) (w 0xc34058412f83f6 0xa340ec80430266 0x1bb40cd817f0087 0x10d421786e70e1e)) (q (w 0x29543cc86370c6a 0x1524118884310b6 0x2bec077810f0b5a 0x2ae41ef82631272) (w 0x25d45be83d715d6 0x34ac15e812f065a 0x1e427c88fd0456 0x7ec2b48b1d1236))))))) (q (q (q (q (q (q (w 0x2c7444f892f10be 0x338a058c03b0ad2 0x277407a85490b0e 0x24a439480650dca) (w 0x6c57681c510e6 0x314411c81030ef6 0xc8419a827d0046 0x7ec1bf83831602)) (q (w 0x41c2c682c681eb 0x1ca44dc86e50d5a 0x2bb443989290e42 0x8c11c81030ef6) (w 0x41e0fd8321065a 0x2c92097c77b16f1 0x43c42084f900f2 0x1644097802315d6))) (q (q (w 0x4be0fd889f0b5a 0xf7c0838ab9029e 0x34ac58e889f01ea 0x6340d180b10456) (w 0x940c5853f0eca 0x43a099c00b006a 0x20c41968aeb1572 0x21743bd85910046)) (q (w 0x8ac6958b1d0266 0x6340d180b10076 0x940c5853f0eca 0x10a099c00b006a) (w 0x5fc42486370336 0x326c42d86ad0462 0xf7c1318afb01de 0x2df41eb8aeb1572)))) (q (q (q (w 0x242415e832d12ea 0x1b9c0fd80790b5a 0x26e43cc86ed0e1e 0x248427c85490f1a) (w 0x2e02021c95d163a 0x2b1c216804306b6 0x13e403c81fb14aa 0x257449088650b5a)) (q (w 0x9401d80b10266 0x68c0ba853f0eca 0x6340058b1d113e 0xd40c5822b1a56) (w 0x41c55c812e8077 0x34ac44f80f507be 0x163c43540438456 0x1eb40a780430163))) (q (q (w 0x72a021c195163a 0x6c41ed84070156 0x1474177837f017e 0x7ec0b286770a3e) (w 0x217c49b84f900f2 0x6544b880431236 0x8ac69582b10076 0x14fc3b28025006a)) (q (w 0x62c58e889f0346 0x5e201dc18d0016 0xf42021c5690a2e 0x2fe19689e90366) (w 0x13e40fd85ad06cd 0x3d6490886512ba 0x1dec0fd8043126d 0x256c493886b09f2))))) (q (q (q (q (w 0xb8c025873a8087 0x1e4144825b0526 0x6fa083c23909f2 0x41c48d812f8ad2) (w 0x4c429f87650b1e 0x10c41f83c3078e 0x68c0b38b1d113e 0x8c0058025031a)) (q (w 0x62c01d8161017e 0x322099c22b006a 0x1dec070885f0ad2 0xf0c09981fb10ba) (w 0x14fc3b2861b107e 0x58405f80230086 0x59c58e889f0456 0x6340d180350076))) (q (q (w 0x3d4012800b0316 0xec0988167163a 0xd4005818d0346 0x84201dc18b004a) (w 0x13cc0004043827a 0x16843858af10b1e 0x1abc1b3833f0dc6 0x196a07ac079117e)) (q (w 0x1c1450f813384f2 0x16244198001082e 0x1d42000c5a707f2 0x105c50a8a1f0266) (w 0x13e42c988330002 0x1e426785a707f2 0x2124051895d0b1e 0x7d410282011002)))) (q (q (q (w 0x24240c5822b01ea 0x256c021886512aa 0xec49e802509f2 0x2692000c0350016) (w 0x2c2c1028aa10e12 0x21241ed8bb51002 0x257413185a70b2a 0x4c469583830562)) (q (w 0x10c43283f90002 0x24f449084f912b6 0xec0c580350456 0x60058025113e) (w 0x2a6c5a585890215 0x328c383870d1306 0x4dc0a086bd0e02 0x30c68e40a380f2))) (q (q (w 0x34ac18d821b1306 0x1d943fe884501c2 0xd411581310146 0x2c5fe803b0316) (w 0x22c4035868309f2 0xf241e182390c36 0x14ea051c025107e 0x2184215807b0106)) (q (w 0x102c0fd8ba101de 0x384083821b1306 0x1d9449587fd108a 0x22c43bd803b006a) (w 0xf1c1e082390c36 0x9441f83c90786 0x265420e40838146 0x162407986590216)))))) (q (q (q (q (q (w 0x260c20585c90bba 0x1a0c11c80e1020e 0x186c035807909f2 0x38641f83c3078e) (w 0x38464a89851695 0x2c5fe80a30106 0x9427c86830472 0x3cc025826a8107)) (q (w 0x350c05680711582 0x1b9c3878a9b0306 0x28e03c87a70f4a 0x3864b7868719f9) (w 0x1ad437e8ca30e0a 0x1e411c8ac108b2 0x3d607f80a312c6 0x3fc07a80e10ea1))) (q (q (w 0x31ea051c0a312c6 0x1c2c1a283250642 0x60c36f86e313f6 0x258c43583f90146) (w 0x1a0c11c804317fa 0xd44a2807909f2 0xec00080830316 0x28e005889f004a)) (q (w 0x2ac42d3871f0e19 0xfe410783db12de 0x10c427886b1a56 0x8ac07d8177128a) (w 0x3860988079113e 0x98c393870b0159 0xfe419083831a1a 0x1e4021886b138e)))) (q (q (q (w 0x28c07089450262 0x13e411c818b006a 0x9401d80010106 0x34aa021c00b113e) (w 0x33c40538c5101c6 0x20e10d81cf0392 0x3fc0798aa5007a 0xfbc5d140a381de)) (q (w 0x1e3c3f18c810a92 0xab439e871b0816 0x169c30d8693015e 0x20fc1e383c30d0e) (w 0x40c051891a814f 0x1a4c0578715014e 0x210449485a70d0e 0xf1c1e183c90ff2))) (q (q (w 0x186c41f88b10782 0x248c47c891d124e 0x8ac00082390086 0xec0c58025006a) (w 0x662000c00b113e 0x31bc10c818f0f92 0x2c4a021c9271626 0x272449380430232)) (q (w 0xaa2021c81d0896 0x38629280a38b1e 0x2e2404440438086 0x85c1ca80898332) (w 0x64a071c1190ae2 0x2afc32740898112 0x32442287b501c6 0x251430d883f0792))))) (q (q (q (q (w 0x3d622588211762 0x18d440480e310a1 0x164c2c4830513e6 0xd2c689864f0c8e) (w 0x15c4064878f0f6a 0xf0c1e3861b09f2 0x18a2083c83f0792 0x164c2c487170c6a)) (q (w 0x1a1c34980af141e 0x209c417810b89f2 0x20fc1e383c3020e 0x16a422582210c36) (w 0x41e27c80e101ea 0x2d142da81d30839 0x102c4c989b913ba 0x1ed43d987bd1306))) (q (q (w 0x16a4341823909f2 0x7dc0de41338d0e 0x38c044884f01de 0x4cc3278af5043a) (w 0x15c44b185a909f2 0x51438a413392de 0xf942da807107da 0x260c4c989b914a6)) (q (w 0x16a43c7878d0f22 0x38c42741378d0e 0xd2c2e6880703ee 0x25bc099861f026e) (w 0x16a40838963105a 0x112c34182390442 0x41e27c80e101ea 0xf0c4368a1d0215)))) (q (q (q (w 0x219c30d883f078e 0x2142099c22110d6 0x20bc2b880850272 0x1a1c0ce810a826f) (w 0xf0c1e481370b4e 0x227c30d883f078e 0x4de34182390442 0x29c41c1827d18a1)) (q (w 0x15c40aa8213144e 0x4cc1fc8137105a 0x38422580f5020e 0x3d602184f9113e) (w 0x1e4c3dc8c8713dd 0x87410c8a1d0b9a 0x41e30d81f50426 0xc7a099c3f91999))) (q (q (w 0x105c67881cf05a2 0x48e091822b143e 0x1654406820f1015 0x4de0fa85cd0b52) (w 0x62c01d800101e9 0x3d6012800b006a 0x4644c9841f0a71 0x1e34215857118de)) (q (w 0x163c2e68a550896 0x2e5a09cc6870b4e 0x21941fc8155186a 0x1654424813903fa) (w 0xc3403b87df0c66 0x1a1c2d3882509f2 0x5b403e8c5080ef 0x15c4044811d021a)))))))) (q (q (q (q (q (q (q (w 0x200410e858f0896 0x257449e882500ee 0x402180f512b6 0x9401a800b113e) (w 0x122000c03b0316 0x12c421c4043961e 0xa3a024c9831742 0x12438387791a4a)) (q (w 0x1d1c55280650282 0x3cc1e383c30e2a 0x23f4053883f01fe 0x1a4c057858f0896) (w 0x1804343819d0c36 0xaa411c85a70d06 0x40218b0f08e2 0xd4012818b0076))) (q (q (w 0x28c49540438016 0x458780430093 0xdda021c18b0076 0x10c0c58001161e) (w 0x62c0008b0f0552 0x1a6429e40018076 0x20dc10c81191316 0x2d1a021c5710b2a)) (q (w 0x164c2c48993099a 0x1a1c59e87d100ef 0x22bc45e837b118a 0x1f640988b71166) (w 0x179415a81231749 0x1fcc42a83f9176a 0x8ac0fa820503f6 0x1dc3c640899026)))) (q (q (q (w 0xdec46285cd0d0e 0x22dc27c88af117a 0xf041e488370112 0x10c409806b00fa) (w 0x186c01a8b0f1166 0x940c5803b1186 0x5400580011176 0x5400088c3072e)) (q (w 0x163c361844a8003 0x22ca021c1751186 0x243427c88b5161e 0x21540fd813d1102) (w 0x3bc3b3868707f2 0x2fc5c5837b118a 0x8ac45b80431026 0x1c420e4043865a))) (q (q (w 0x290442488411096 0x1f942ca87510f3a 0xf7c09889790cb6 0x1a1c13e81731572) (w 0x44c1d98c510b4e 0x2dac0d68b8b07a2 0x149419680bf0366 0x1de021822b161e)) (q (w 0x1dc00286c31041 0x165404b40778086 0x286c4d187e9167e 0x253203ec9310ef2) (w 0x26041758b3f0b26 0x1e743d189b90fb2 0x153433285130bba 0x1a1c34980af00fa))))) (q (q (q (q (w 0x180433d861b0b4e 0x24c447e89390756 0xaa42c7844b125e 0x2dd457d82bd0462) (w 0x1dc02481b307a2 0x8c021832d0456 0x2c0c5803b0002 0x60128035002a)) (q (w 0x19ec4c189a314b5 0x16640c4403b8c36 0x31440878113108e 0x2e8421a841c8087) (w 0x1f8c3f289831482 0x4c44318b190b6e 0x5cc55c813307be 0x252c4a4804304fa))) (q (q (w 0x8c460f80bf0d0e 0xcb40d983d115f6 0x2c7c69c40438456 0x23242db83df0b9e) (w 0x3ac087886302e6 0x16642c58597108e 0x247c587892d0a1a 0x2bec15e82310086)) (q (w 0x6cc60f83d116ea 0x8ac33d861b12a6 0x2524300894b120a 0x254449d832d1172) (w 0x2ae40878bba8087 0x2fc19681611716 0x10c4b8892d12a2 0x339c5ee40438456)))) (q (q (q (w 0x211c2b6815b02b2 0x13b460840499996 0x162c5af85970936 0x12449d83bd1986) (w 0x16645d087a51536 0x252c48284710862 0x252445c82390c02 0x1de364891e8093)) (q (w 0x12602180230092 0x327c65e82031549 0x173c0b1893b1932 0x177421b85270cb2) (w 0x1a0c4a589051742 0x1b7c3bd891f0a4a 0x162c20587e30ef2 0x180411c89530b2e))) (q (q (w 0xc4a03ec9490c36 0xdf41ef86a91a02 0xc94190865d04c6 0x1f43d386cb15da) (w 0x19bc4a983c70d26 0x184438387e3107e 0x1244118cdd0816 0x18044a589050c36)) (q (w 0x252402180230472 0x26a024c9511172 0x4645c481990f92 0x15c44238ccb01c6) (w 0xdfc098841c80fb 0x218c2db8b1907be 0x3bc29c8677010a 0x10ac21a8667068e)))))) (q (q (q (q (q (w 0x1b2c3d08ba10bba 0x1de43f187dd0fae 0x1f41e4803b167a 0x254430d89530d0e) (w 0x252c03f85711276 0x1a0c45c82390c02 0x247c4a480430046 0x94024892d161e)) (q (w 0x40058015006a 0x82421785b080fb 0x2e4c66186f30a96 0xa3c507804b008e) (w 0x1de46a18ca5137a 0x180436f87070ea6 0x1ffa023c0790472 0x1b9c01e80730106))) (q (q (w 0x107450787810d7a 0x4f44a985b7015e 0x2c3c48f894b120a 0x211c1e183c70782) (w 0x177432c883f0792 0x180411c86830c36 0x29640918cfe80e7 0x1cc4318cd507f2)) (q (w 0x8ac29d86770366 0x24ec41f83c9108e 0x2e84215868f0ad2 0x3bc45c86010472) (w 0x102c35080ff01e6 0x15a449d80471306 0xf1c1e183c90d1e 0x18044a58905107e)))) (q (q (q (w 0x1244968b0f123e 0x8c45c807d1046 0x186c00a80350086 0x2c0008949004a) (w 0x277a000c00112a2 0xe44000400b8ce6 0x53c4a94001806a 0x1514195874e802b)) (q (w 0x326408088190992 0x1dac37389930d3a 0x1064178852d0eea 0x19f4286868b06c2) (w 0x124a012c143003e 0x172c17c8051166e 0x174c00083611366 0x10e1e089f4806b))) (q (q (w 0x28ea023c44f1675 0x174c4698ce5005a 0x546268938805b 0x25bc3008ba08093) (w 0x343439381bb0f46 0x10ac07783230472 0x170429a85370046 0x15bc23880010a36)) (q (w 0x24e400e8cf712ba 0x14602488c5002a 0x1ce04680810f35 0x173c29b80ef11fd) (w 0x131c21588530a32 0x119c04a84910a02 0x2024428807301ce 0xc8c11c88b10792))))) (q (q (q (q (w 0x186c3008953107e 0x6ec696896f0046 0x15bc23880010736 0x7467b895d161e) (w 0x12446280151272 0x1684694404980a2 0x1c6c3d8863c80a3 0x1d4c3da815d183a)) (q (w 0x3241e383c30f4e 0x8e430d883f1742 0xc8c27c86050d16 0x191c3aa8a1480e7) (w 0x17a43198d2d0c32 0x25742e983e70d1e 0x259c000896f00e6 0x181400a8939003a))) (q (q (w 0x254c024892909f2 0x1f6521802280e7 0x2a22039c96d00e6 0x2e6c4ae407f8736) (w 0xfc434b883f0bae 0x1d3433f82651432 0x3cc07f896f06d6 0x1fc01183231896)) (q (w 0x1b2c4d188511356 0x7ec10087370dce 0x1abc3ad875303ea 0x20bc03c8143142a) (w 0x13e403985710a66 0xd8420c860512a6 0x5449c801d12ce 0x1a2c21580491252)))) (q (q (q (w 0x262039c96d0002 0xc3c6188a950436 0x33ec2f4844907a6 0x1a3c299877f0ba6) (w 0x2a5c3574083874a 0x2022042c1f5082a 0x7ec102886d0126 0x5449c877f105e)) (q (w 0x345c153408992a6 0x222046c06300ea 0x1abc10088510106 0x13e4347842b010a) (w 0x20bc046896d12a6 0x740248929074a 0x5449c877f0676 0x257404184be810b))) (q (q (w 0x25bc00e80850bfe 0x25b400a893912a6 0xa82041c0491252 0x1854042c26f0622) (w 0x50c29980830046 0x1dfc1d2882f0d1e 0x22a40008073118a 0x1ce00a8939003a)) (q (w 0x8e46868a6d1741 0xc415786408107 0x742e983e707a6 0x5449c85690a2e) (w 0x21441c7882e812b 0x15844c5810d08aa 0x15f450680870f36 0x2314302809508a2))))))) (q (q (q (q (q (q (w 0x25b44a984f9006e 0x1bac42b8bc50b3e 0x1cc4a385170ad2 0x24a400a89391152) (w 0x49403f40738092 0x24e403986e0810f 0x3cc2004095802a 0xf1c1e18b050e5e)) (q (w 0x20fc11c806b0192 0x214404380230646 0x23142ff861b0b2a 0x25bc01b867b12da) (w 0x259c1b084190286 0x1cc605895d1272 0x43458015003a 0x24a404a894712a6))) (q (q (w 0x2c840cc40978092 0x46455d85391712 0xf243da88510c9e 0x22a441f81070192) (w 0x25bc4b6861b118a 0x195461b87408137 0x25b427c809b0046 0x20bc00e89391a5a)) (q (w 0x20bc38c88c50c06 0x1244948953012e 0x740398c0b12ba 0x2b204bc095002a) (w 0xf0c0798a19165e 0x1ac41f8b05078e 0x21c01183230472 0x25b430d859510a2)))) (q (q (q (w 0x1a2c4b383610832 0x25bc33d80790286 0x1244948001118a 0x740398c0b12ba) (w 0x20bc4a98095128e 0x5449c80970ae2 0x28e04384be8137 0x264c5788197198d)) (q (w 0x1b74371842f1332 0xcfc2c481850d5e 0x50c34583610832 0x8040448850814f) (w 0x8c03580a703ea 0x2544a389670146 0x20bc04682810002 0x17fc04d868d0ae2))) (q (q (w 0x24e404b895309f2 0x25b430d80491252 0x1cc605895d12de 0x95200ac015003a) (w 0x17a46058449181a 0x10414a401d8ba6 0x1a7431983ce8083 0x1eca024c001172e)) (q (w 0x9a2039c7b504a6 0x54438081811336 0x1a2c1b084190e2e 0x19c0a1833f0646) (w 0x236126801c8113 0x2562e9824f05e9 0x25e415877f1269 0x26e0a684590a95))))) (q (q (q (q (w 0x12442fd8c8d0925 0x8c438986a68147 0x174c5d685e90c66 0x1a2c30c861b104a) (w 0x169c00083230d26 0xc2c16540af8cfe 0x1afc103823d0142 0x126c5a885cd0dea)) (q (w 0x13344ee809b0c4a 0x1f6c2ca85931326 0x1a941f587d10fb2 0x10642c480af070a) (w 0x209c000868b06c2 0x19fc27c86930b4e 0x105c181864a8137 0x133431a820f0f66))) (q (q (w 0xf7c1f58b51101a 0x28641383610832 0x209420b88991759 0x191c32585ff0606) (w 0x13e400a84c10c6a 0x81c0a5836e815f 0x18dc325830705c6 0x2bc24d89f30dea)) (q (w 0x1ee44ee81370b9a 0x1fac3f387e90e6e 0x16242c980a11746 0x434583610832) (w 0x13e400a85a7104e 0xf0c1e486a31016 0xc8c04d83c1078e 0x207a04dc0150002)))) (q (q (q (w 0x28640e8c4d0b1e 0x1f0c33a8a951411 0x25dc1ac82b504de 0x16544058125045a) (w 0xe9404d802313ee 0xf04050858f103e 0x202c121880c8143 0x186c180859507d6)) (q (w 0xac41585a70cf6 0x20843458811002a 0x207c411800112e2 0xac04688248057) (w 0x2082015c81f0d1e 0x2c3c40e89710136 0x20b4415881f1046 0x304a015c02b0046))) (q (q (w 0x93c06380bb0c5e 0xec204dc5d3175a 0xafc05b40af8952 0x2bc3e889b90f82) (w 0x18dc31a8b970b9e 0x16242c9811f0c66 0xd8420c84f90bfe 0x4345867f0646)) (q (w 0x2de30d85a70d26 0x2fe05b87571235 0x292c04b809b125e 0x5401182191262) (w 0x24dc40f892d1256 0x24dc49880be8137 0x2fe00a8023125a 0x25a071cc331365)))))) (q (q (q (q (q (w 0x98c071892f017e 0x1f9439b8a4106de 0x25ec0a583eb0fd6 0x542d3809b10be) (w 0x24b449b892b0d16 0x40118323103e 0xc441d1878a812f 0x8b44fa897704de)) (q (w 0x6bc04b811707b2 0x24dc177881f1496 0x2844164097925a 0xac41088231056) (w 0x292c04b877f12e2 0xba04bc0e10057 0x252403b894b0bfe 0x208c4a7802b074a))) (q (q (w 0x214c05d8b0680ef 0x2974172849d10c6 0x174c12780c71826 0x400a882300ee) (w 0xac29282a9074a 0x20d203bc0971276 0x25e1dd8c210be6 0x20b4015858f1045)) (q (w 0x26e04b88528057 0x186c45585290bc5 0x6bc01540a18bfe 0x2be465d402b80ee) (w 0x28640568a7f00d2 0x1c3c365874d18ee 0x34fc07b81050f4e 0xd8420c861b0106)))) (q (q (q (w 0x8e421883230cfa 0x28a441140698c06 0x1dc2b6882280ef 0x1a42cc8cce80ef) (w 0x252c00085d5129e 0x1a64e6802b1172 0xb9452e80bb10c5 0x174c1a8801506a6)) (q (w 0xd842b980691292 0x24ec292802b0002 0xe9c347882300ee 0x29449640699046) (w 0x1a64a880691046 0xd8402f83bb0069 0xd9201ac5d30002 0xd8420c83690382))) (q (q (w 0x186c218887480ef 0x2fe1648b8e814b 0x197c2e789b90eb1 0x3bc68688ff0e42) (w 0x1a2464b85370856 0x31e11c80010646 0xd8420c83c704d9 0x24ba075c34101c3)) (q (w 0xe6417740f58b1e 0x4062c7885e81ef 0x4165148571126d 0x1bdc08285250551) (w 0x15c437b8156820b 0x163c5d9410780d2 0xac07b410d80d2 0x3de03481050ae2))))) (q (q (q (q (w 0x17fc30d85a70215 0xf1c1e180150217 0x106449888b5107e 0x4015806906c2) (w 0x41c034858f020a 0x8c082810d0ae2 0x15c403480f501ee 0x3346a040f7820a)) (q (w 0x2ecc2658c21096a 0x137402c835d116a 0xd4c609858f0b8a 0x203c0038a95002a) (w 0x3dc2e98bad0c66 0xac0008361020e 0x15cc08286f700d2 0x163c4e440598ae2))) (q (q (w 0x28a4082806900b2 0x203424a8ad080b3 0x277436a8449026e 0x1fa418187ed173e) (w 0x47c2e287df0c32 0x2a54319868b0b4e 0x11c429f8bad101e 0x13e42e9800106c2)) (q (w 0xac02c88130c0a 0x20b4415801500d2 0x173c5cc40cd80b2 0x1ee42ee864701ef) (w 0x41639787331306 0x20ac05bc0b70029 0x8c4168069104e 0x16440f80cd104a)))) (q (q (q (w 0x16a40a5841c820f 0x193c3f68215101a 0x264c52987b900e2 0x1e343c887931306) (w 0x1a2c41381370f1e 0x20ac30d84f90c06 0x202c1ec8148821b 0x20b4083810d0b2a)) (q (w 0x440f80cd104a 0x11c402c802b1026 0x1640348a8500d2 0x163c15b881e819b) (w 0x164066882100d2 0x2034506807a820f 0x1fb410d80151342 0x202c3da87e30c9e))) (q (q (w 0x20fc1e083c90192 0x2ec428b81070046 0x430d858f103e 0x1a427c80cd1042) (w 0x164409882b0c0a 0x16f42a141078056 0x41c416410d88d2 0xabc1ee410780b2)) (q (w 0x1a402c8a86822f 0x12ac06f84228233 0x1bac67083ff0062 0xd845b885170dc2) (w 0x4642e9802b0002 0x20844088107104a 0x2a12066c059019a 0x31a06fc06900b2))))))))) (q (q (q (q (q (q (q (w 0x145c412859f0c02 0x41b088e11662 0x1a40dd802b1026 0xe6c01189cb002a) (w 0x207406f881f161e 0x31a083c059019a 0x17143198b970ce6 0x186c41f80c90fc6)) (q (w 0xf72063c5a70c02 0x33dc22f8b9f05b2 0x208406388250886 0x2c3c1cd8023020e) (w 0x5406f881f1396 0x33440e81bb105a 0x1a401580591026 0x16628c85368057))) (q (q (w 0x20f2034ca9515e5 0x41b0856b0016 0x190417f80ce8017 0x50c59540c99842) (w 0x119c54a8490819b 0x50c005893a819f 0x37e01580010262 0x28e027805b0145)) (q (w 0x26c42bd843500e5 0x186c0858309046a 0xd9c100884b1092 0xdc403c85a709f2) (w 0x19c458988cd07c6 0x4c00641078b4e 0xd8420c8106801b 0x401581430d12)))) (q (q (q (w 0x3600b800c8027 0x41e2ed87a30cd5 0x1d4c2768cb508f1 0x87c2b1410b8f6a) (w 0x185c15a805e8233 0xcc42508bc306e6 0xd4c2e98c511826 0x22ea08ec00106c2)) (q (w 0x48e44f88c10bfe 0x2dec569863510b5 0x11a410f811a8267 0x4660fc81188237) (w 0x252062c5d30189 0x4de03e8023073e 0x2e8209cc8fb0e55 0x260c05288ab1466))) (q (q (w 0x2962ff84310d02 0xda403b86671a69 0x31b401d8706827b 0x28c402f41418c0a) (w 0x98c36b41458bee 0x18140a280bb0bf2 0x90c10788b900f2 0x14fc4a7822b06c2)) (q (w 0xf6448f81430d16 0x52436a88628293 0x15bc000802b002a 0xc84043823100fa) (w 0x4941ec83590cea 0xa4a0a4c0230736 0x1f4a0a5c30d03fe 0x10741f483e30b36))))) (q (q (q (q (w 0x260c4cc8993027a 0xd8420c86df0dba 0x6120a6c67b0d16 0x8d40a689ab036e) (w 0x8c400e89490476 0x40a1894b0736 0x1e44a88149108e 0x8c4a780150056)) (q (w 0x53e03e856f123e 0x286401d84590099 0x3e407881b51126 0x1e40a183610832) (w 0x10d469f404d8c0a 0x26ac36f814d1306 0x283c36980b3009a 0x52c26786d50d9e))) (q (q (w 0x19ec0a1860500f2 0x1361f183e90c36 0x2ce18483cb0281 0x1e9c07c86e71355) (w 0x50c345813d00ee 0x1cbc0dc803a81e3 0x19ec059804d01e2 0x2ec2fb403b8c0a)) (q (w 0x32ac27a404d8bf2 0x26ac1f1866901f2 0xd941b5861d0b5e 0x264c34e86e50f7e) (w 0x1c14386870f1332 0x10640268263051e 0x50c345853f06c2 0x2ce3028079099e)))) (q (q (q (w 0xec2ee87cb0309 0x174c4a4867b0c36 0x1ffc10a80b30b9e 0x1e4302814f0296) (w 0xac0a1894f1296 0x524423856f123e 0x5436a886312a2 0x1f5a01dc07d0002)) (q (w 0xf4459e820b19da 0x186c33d8ad70782 0xf145a780be8167 0x107443885790c9e) (w 0x268c4cc89930f72 0x1b7437184351306 0x7fc26786af0dbe 0x1ffc03a84fd1a6e))) (q (q (w 0x173c12289c30166 0x252c1b084190cea 0x218c34981430d16 0x186c2ff867b0daa) (w 0x1ee462385f48167 0x7fc14486e308aa 0x2fe03a84fd1a6e 0x9bc30a812702d1)) (q (w 0x1ffc18e8a111886 0x17fc30d80b3017e 0x14fc4a7822b0736 0x247c000802b0286) (w 0x524423807d0ade 0x22e4011801512a2 0x2344a440b38076 0x1f401d88b90166)))))) (q (q (q (q (q (w 0x1f201dc0230736 0x236011839b011a 0x49c089827518a1 0x2a641158615171a) (w 0x2ce115808507a2 0x2a64465831104b9 0x28c417985f7134e 0x211c66a83d9082e)) (q (w 0xabc1cd85d50b32 0x5452e886307f6 0xec000892d003e 0x10c42340bf8046) (w 0x18644d185990d4a 0x31442a78b9f0ef2 0x172c54984550906 0x25242e981371806))) (q (q (w 0x1a2c1cd8361017e 0x19f428680010286 0x5d42ba80150d26 0x7c011807d0056) (w 0x10e29f803b125a 0x3f40f58cd503e1 0x123c215802501de 0x2cdc54a805717d2)) (q (w 0x17c13f8c690776 0x174c09b8b8d1172 0x8ac1cd83611292 0x297443184711296) (w 0x4496801f002a 0xac0ba803b0aea 0x10c011853f00fa 0x2a544fc885280bf)))) (q (q (q (w 0x1da05fc467028a 0x10dc3d383df0e6e 0x3bc17b85dd082e 0x2a645c58231059a) (w 0x314405f86750b9e 0x180415d82bd04a2 0x252c1b088b90572 0x27d42ea892d129e)) (q (w 0x2a4203bc22b07a2 0xd3c20289eb0cda 0x9d44ea8991171a 0x335403b822d021e) (w 0x17c30d8599108e 0x2974431804307a2 0x7c286867d002a 0x50c01d892d0aea))) (q (q (w 0x5d4000853f0d16 0x8ac1cd807d0056 0x43a00fc023129e 0xee116831d1422) (w 0x2aac087803d08b9 0x86c01d88b911b2 0x2ee465e87ff0e96 0x186c05287530216)) (q (w 0x41b0841912a2 0x17544a5839b0056 0x17fc2b4892d0862 0x7c49d856b123e) (w 0x8c1ec894f00fa 0x17ec0298c508077 0xbec17e80d11282 0x2454518841709d2))))) (q (q (q (q (w 0x1ffc3a5821b062a 0x1d4c0858bb9197a 0xec4a8861b014a 0xd8420c83d913ea) (w 0x252c1cd802b0002 0x17fc2b4892d0862 0x7c49d856b123e 0xee011894f00fa)) (q (w 0xec423859912a1 0x7c49d8569125a 0x30341af403b80fa 0x95c32480c50bd2) (w 0xd4c2a9846d023a 0x25242e9802d0087 0x24ec2b4856b0076 0x1f40008361003e))) (q (q (w 0x31b200fc0230736 0x15d2016c309046a 0x5d400083610086 0xe6c2e9807d0056) (w 0x2da4026403b8046 0x1ff43df82150e1e 0x168c31188b10c8e 0x25941f488610b56)) (q (w 0x181435489a10df2 0x1a4c11884cb09f2 0x15a40d6801d1286 0x18cc00a86890076) (w 0x1403c85d3175a 0x41b084190502 0x11c400f807d0056 0x230a002c0230736)))) (q (q (q (w 0x15a445a801f0b1e 0x16002807d116e 0x8c43198bf10bb9 0x11b42e78a990bf6) (w 0x25dc62882750712 0x186c17783d913ea 0x24dc27c85ff0cf6 0x7a01dc935125e)) (q (w 0xec00f8af70b1e 0x11c40ba8575012a 0x8c03e801f0736 0x2a444f540438056) (w 0x14e10789c3082e 0x7ec46d858f0d6d 0x91431980530162 0x11b433686750bf6))) (q (q (w 0x25dc62882750712 0xec02183d913ea 0xac0ba8575012a 0xe6c238801f00fa) (w 0x401180150456 0x19d454a8a128077 0x2f6462882b50622 0xf6409289f50c2a)) (q (w 0xe6c059824b0456 0x15a44a28add0087 0x7c03e80050076 0xb0c3ce40058046) (w 0x18cc5cb85cf0bba 0x13e42ff861b023e 0x19ec00f80010056 0x8c400a804306e2))))))) (q (q (q (q (q (q (w 0x1429f85750166 0x7c03e802b02ea 0xee011839b08e2 0x213c27c820119f1) (w 0x212202fc96b0322 0x10c02f803b0b2a 0x50c0118015011a 0x1429f85750002)) (q (w 0x7c03e802b02ea 0xaac3f9403b88e2 0x17e1cd883710aa 0x19d41978a250289) (w 0x21c20b8bd9059a 0xe6c000836107b2 0x23c00940778456 0x3bc03b884d0c0a))) (q (q (w 0x1e445f89ab03ea 0xf7c39f859500be 0x233436e87510f66 0x6b42d386d50586) (w 0x50c011822b002a 0x5d4002853f0aea 0xec238801f00fa 0x26c2002c0010056)) (q (w 0x4e302802d034e 0x169422b899701a9 0x93400e8094805b 0x76011839f00fa) (w 0xee154856b124d 0x1da02fc0050375 0x2174420820f024a 0x8c01581750aea)))) (q (q (q (w 0x2e5a03bc00500fa 0x19d419782bb05e6 0x7c03f8bd9059a 0x1fe01183d90456) (w 0xae449989e70975 0x2ed40a380b50196 0x43c0f3885f0ff6 0xf64599841700fe)) (q (w 0x1f42b7822b003e 0x15bc17780230736 0x1e342ca879500ee 0x1b5446783df0586) (w 0x17c03e80150b4e 0x4015853f003e 0x15bc2c7884280bf 0x297c62840779082))) (q (q (w 0x27d402189770aea 0x1f4015817507b2 0x1da011c023073e 0x17c00e80230b2a) (w 0x7c002807d0a7e 0x15bc2b4891c803b 0x437c80148047 0x1a4c00a40438c66)) (q (w 0x246c2b5892a80bf 0x742c780238046 0x76002801f00fa 0x1400e85250075) (w 0x15bc493401f80fa 0x1f400f893700ef 0xea002c01d000a 0xbe4095401d80ee))))) (q (q (q (q (w 0x7e3208c2110a6 0xee04f8adf0f11 0x4d409f8aa5038e 0xd8420c899f0266) (w 0x163427c86890646 0xea03bc1030b0e 0x12f4323403b80de 0x1c5431a861f047e)) (q (w 0x1cd4134406f95a6 0x226c35786e500ce 0xec03786ff120e 0x161c03b83e307d2) (w 0xc8c1b084190b1a 0x17fc27c81030d12 0x14445fb872e80df 0x1bfc4838aa504d2))) (q (q (w 0x27f203bc3610832 0x1b7c4e9407d8836 0x1c5463c890700ee 0x10641f183e9058a) (w 0x40c344832306c2 0x29bc2404077847e 0x1fe09f8067136a 0x288c356852b0a1d)) (q (w 0x1cdc4ec89830fd6 0x1d5414e40878e5e 0x29ac0bd8bc10902 0x1fc0438a4f06d2) (w 0x1a241b0841900ee 0x1f403784f90b22 0x90419181030bfe 0x216a037c5ff00fa)))) (q (q (q (w 0x2b4c38a84eb0c72 0x1e40e2407796f6 0xee07f803a80ff 0x21e09f826704b5) (w 0x2664686817706d5 0x2b4383870513f6 0x2b4a046c0790646 0x1c450a8aa5085e)) (q (w 0x26e4578890b0d5a 0xd8c68687210e4e 0xd8420c813502ee 0x1a2404684f90646) (w 0x23e51c8d0c80e3 0x4ec5ed899b18b5 0x12dc3918258812b 0x11cc6328441018a))) (q (q (w 0xcec01b8035055e 0x103a01ac5d3000a 0x3bc02c409f866e 0x22e44a486010106) (w 0x4002832312a2 0x2f6c62f886080b3 0x1fac3f287371482 0x7a433c8a1d0d22)) (q (w 0xd8406d833901ba 0x5434480050056 0xeec17f85370002 0x104c0dd8059172e) (w 0x115423180370806 0x11c4215845310a6 0x27c004868f006a 0x325a004c0170a42)))))) (q (q (q (q (q (w 0x23c442a409f8a42 0x70c4dc885f10ca 0x2963448a1d12ca 0x16fc0f780e50351) (w 0x190417f80a50356 0xac0008b970c66 0xaa400a8521000a 0x14345de88f0815b)) (q (w 0x24ec45c80df1292 0xaa434480ad125a 0x11ec41e801508aa 0xdc20184130376) (w 0xd8400b8009013e 0xd42388001000a 0x165c4d440098d1e 0xd8420c850d11e2))) (q (q (w 0x75a00bc83f078e 0x211c00b892d0a32 0x22e44a4883f0792 0x144a8893b1296) (w 0x15dc01a802b0002 0x2b628c8bc4813f 0x16fc05680a50551 0x2e5c319864105fe)) (q (w 0x119c2128171013e 0x34429883d002a 0x100c20981bb0456 0x5d40008361006e) (w 0xd423880050056 0x172a004c0090d1e 0x17d401b84d700d2 0x41b0800908c2)))) (q (q (q (w 0x50c286877c8013 0xc8c5cb893b125a 0x360158001000a 0x3434174803f1921) (w 0x1b9c36589b50306 0xf1c1e187810e6e 0x14343cf854f0946 0x24b434581430206)) (q (w 0xc8c49d894b1292 0x102c1da8ba0807f 0x128c3bc82671306 0x50c34583230a9e) (w 0x1a611c86010c36 0x4244c482c307e1 0x1e9c3ce815d1326 0xf1c03486650bba))) (q (q (w 0xc8c3008239107e 0x1a630d81430d16 0x1a41d083a5012d 0x163c498892f0376) (w 0x3423084710676 0x115423182a9007e 0x40158005006a 0x1a60ab893a801b)) (q (w 0x186c4b040978552 0xb0c497879d0472 0x89a04fc67f0b1e 0x252449680170b5e) (w 0x6ec00a809f1296 0x11c40158001000a 0xaa401b83a0802f 0x25c15485cf002e))))) (q (q (q (w 0x70c4314017806a 0x25445f285bb002a 0x167c002802b0002 0x540e1885e812f) (w 0x449b89330b76 0x27e2cf80050056 0x16ec052ca7d0029 0x25c04f858f19a2)) (q (w 0x118c2ae848d09aa 0xac0008005002e 0x25e0048673006a 0x1cdc5f687eb17f1) (w 0x2f6c1f580db0846 0x21ac37586e1178a 0xac00085bb002a 0x27e2ae859f000a))) (q (w 0x6ec11c8601051d 0xa6c39988c30e16 0x124c5ed826300c6 0x135400a886b0bf6) (w 0x27c66881db09c2 0xac000800512b6 0x15744ef868f08e2 0x9f88c6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,54),(2,52),(4,124259311124681),(5,118210990243990),(6,68312278756540026173947991),(8,14362935459),(9,279807093602228168109632856089),(10,126),(11,1022435877031936201),(12,421967749017621098016838501415330152333316),(14,14563639368),(15,72241656614178993284251817),(16,419247151880939454853230208444748456411142),(17,119302783664200),(18,307632873995928908730539623356922874503188),(21,24),(22,31435650370187261385031688),(23,761166618121920597),(24,1017932277471658191),(25,116561655931021),(26,15369699529),(27,1769641),(28,4848080272190633986945066659545253),(29,30528070408622418444886021),(31,4624919292047075557395454591672345),(32,465523892044420258834481964230604149170185),(33,25637543995),(34,7932802595705986809884),(35,567044850123850723992247009412),(36,4584104377518990501017372037087257),(38,8338892201599278776479),(40,12618104424505784590358),(41,5071067921984844426845413042282653),(44,564566854572710105231032844356),(46,279807093712908614959100010513),(47,1024123),(52,117661972275286),(53,279807093602304729303834894341),(55,778600532898859795045730037868649534840136213161033539604),(56,11601929382714265938948425623767401097861166981126),(57,61313034909718964674179545319371620356),(59,4415720430365697779497380495754551210440753184),(61,64382236590914080435478662),(62,257522056684557133011378012180),(63,250085952787434856848778534932),(65,2535581006341135157492696559722516),(66,101166815191204),(67,250085952861235343942498852871),(68,1182071540036068061029989020259089172685594633),(69,381130708009815835395019783644329325830162),(70,2393574419183758345369718553321497),(71,250079908047615778067237208072),(72,8276094665860639745236720230613024),(73,4624926719991572195241127132242065),(74,314462462345625762575249825817),(75,118761484550345),(77,72241730455198482577129641),(78,7379454324941129851014),(79,4624924244717174204068533548367996),(80,1032479775976023693817130065973),(81,8043753304171083915399),(82,47757145104204029160235033),(83,93545788397301344515351607825049277628466806040625156),(84,160630891486083492514140404995917533618196),(87,4237311749177297981555786200275051154778791982),(88,86867928850462),(91,309519165886913842519908884533),(92,549698878387692532640177594510),(93,72241656614175694682063007),(97,8818336395886077386897),(98,15369609380),(99,294039359792157410704537248521964170420265),(100,8818480529216095002764),(101,61964864567030738534408327),(102,963857185367072791),(103,1017932276532019335),(107,111531855936649796983791641),(108,124824616366432827151122451),(112,2535563662182935433296210846433284),(113,12618604361997775200278),(115,972894630990553222),(116,68312057260491605282103451),(117,3434484921033132443516923968822504812766707716),(118,2665249425799409813441744855700489099672731668),(122,1026937271662444641),(123,7449895009),(128,954849990810542110),(130,6308116622980923079334460289318948),(131,20273120547287931907608586984765292594),(133,125732454690528032190963780),(134,118211795869855),(138,8191327264458348445828),(139,8449568151447396483204),(140,8191327264457341976744),(141,72241656623191140811063464),(143,2576175538829796663165456852115536),(144,8707894651365021622478),(145,1026930677478400073),(151,14430150789),(156,35727262183005975896347449087226167334),(169,15237582630764162170974),(171,963886876879233110),(183,963870386419859607),(188,35893517124223765827742313507539124249),(190,810744151469760644),(207,10404391531424638009371),(210,7600977380114030616710),(221,917576),(225,38388006882151508784439321),(237,7969961829225025052831),(239,8228094621026117386380),(241,564556275143456272935235666085),(271,1017922379652071575),(273,27112800355),(274,1941645),(275,28412966877248819520938009),(276,120411020501188),(277,163),(295,1031448571831197829),(301,250085952787394322802864758806),(308,767611684758356772547232710662),(315,14227873821),(324,257515709381291294091886379016),(330,56826646978078644877256099148169682950),(331,7859159740101816459411),(337,68915560930593840873668740),(340,14363033724),(353,15237582615368918556697),(359,6653432566578965862610439078215684),(366,69219341880469543971930260),(375,116558702551137),(376,423330872915607263595841219272227271393300),(396,2878016373708751700007),(417,7637807818416556556438),(420,14130714927699797540944),(425,8449563658844429009064),(430,15369609357),(435,240188780329932554224498057238),(445,963862685744357416),(451,38388006895662307666550809),(459,954855488368681000),(462,7748791630851748451635522859499567),(468,954862087518232597),(479,292170473846215007778004713492),(494,8449568151447195156612),(504,38085074311364760144543774),(506,53500944979185885357678734),(511,68312278770055771717959815),(517,126034501659974902867107860),(524,1491011),(526,484618917385840316845448570179328858570756),(528,118211258949768),(530,896305396087570564),(531,950348591616016516),(540,11953868503918762827780),(541,11363577188362718978073),(542,11953940565911115702276),(557,495202312986999510088120868889),(559,125908578640005),(570,324297107731267590),(591,923326993851793540),(596,14020088513050473570349),(599,1477237857550147654),(602,1031448573509222600),(604,34155733495824480477560849),(605,67102393593621030745907342),(610,128456817451800197893267464),(613,115763096345846591558852616),(614,15237582624165011775561),(634,539068416266718458408634578121970246172713),(643,14027391120),(644,14967029918),(661,13134590742770001485897),(663,99136086640987943144554504),(674,93700089376344875878244402),(675,67299104185161602345273341995785592853),(685,122608969900183),(704,591803651315445253604919025761),(706,9224371956382870790301),(732,144295676237479092629783422816950273032236),(738,14093884498193632993367),(741,1017922379652071558),(774,126037232120380733033979986),(777,102266125492391),(786,1540282755446136851),(790,15906668748),(800,16040706222),(809,11363757332347545362452),(811,1540298698364862486),(823,1711436585125765173),(846,15238028470082760794137),(856,1751936540138848260),(858,14499438108649850052614),(862,1823994134176776196),(863,1842008532686258180),(864,1720444882952609847),(869,3547445),(871,1769972931565568044),(874,69824827285535),(876,14352044320389790793794),(880,14430150852),(882,3514649),(883,3547417),(884,3318043),(885,14430150804),(901,3481897),(904,11437373169107428777991),(906,1783483730447679532),(910,126035018231867610875183154),(914,3121461),(917,38387896201690914952200230),(923,3547447),(927,10330613570575056158737),(931,3252549),(934,11363757328498919055401),(942,28412966863738020437475350),(943,3252585),(944,119688268305301608539471938),(950,38388006895662306659917849),(952,67101729398244386517762198),(957,3726625148993387438105),(963,12101573059248096878609),(970,12987016787982039588881),(971,80273342496892),(975,26297272838395678129823769),(977,3481957),(983,963850593599782998),(988,3481969),(992,124826092412252981700476978),(994,80273342496864),(995,125908511170695),(1001,2576128491667288936085707345477676),(1002,107598382910851808959569961),(1008,287232617701125675311106826259),(1015,88521356574736),(1031,72241656614175693541277830),(1036,12617964804669589348377),(1037,126034796825896133218549796),(1050,68915560930597689768616102),(1052,983027758704023976658423955460),(1054,1017931726776090792),(1055,4612194980714644938793),(1065,15168291014),(1080,14020088513050473963580),(1082,126035128867289459990233148),(1085,972894631593811989),(1086,940942028867007175288410374204),(1087,84628386433217747979804692),(1091,1022576859312876600807204790276),(1093,972895730300788883),(1100,16040706239),(1105,15975317239537992892433),(1112,279807093712985176152765308945),(1119,10330505466592283009046),(1123,11953868503918762827785),(1126,38388006882169101574660118),(1127,38388006895679900456771609),(1128,524943402037294886083166781524),(1155,14647012062339038109700),(1160,8191327264454925869188),(1177,981901280825409620),(1184,7674638256168252850309),(1202,14093884498194169970782),(1204,11363757328498918924313),(1209,29319919473846178935914516),(1217,3416421),(1219,977397681265107096),(1221,118761551274131),(1222,11363577188362450542617),(1225,3383639),(1228,3383607),(1230,292172589650934328110566522900),(1233,3416445),(1236,4605248179172709738345306038479912446600773657),(1237,84628017435285879810891796),(1239,12655038443398636167190),(1241,15369552038),(1242,11437512784544503603222),(1244,3383679),(1249,105014904504479),(1259,972895731106103431),(1263,972895731106521238),(1264,14056950439162633568278),(1265,846789373845033079410140831769),(1269,102266461036706),(1272,1855536379099480096),(1273,262470492037476332793191841836),(1277,3416373),(1278,25692699239112873404039188),(1279,89464237222577361335427080),(1282,15237542059880044871702),(1286,972895731106177159),(1287,1819512527466643500),(1292,2150098843603716459575852614696964),(1293,3514711),(1294,117658348167263),(1295,103915527094429),(1303,7564011834922329342097),(1306,2531625),(1307,11363577185613537116185),(1308,1391626030229389320),(1312,3449175),(1314,28412966863738020437499911),(1315,11363716799950899028004),(1318,1026930674525446213),(1328,1585320401457225760),(1332,7220825053633943386419414843031561),(1333,11437512784544503603238),(1340,2810167),(1354,15167725703),(1357,3514697),(1362,1787965337157812228),(1370,1022576255735541137062188507191),(1374,14094172729670101811310),(1376,99136086609449551411879961),(1385,14610298737421724516418),(1387,7010609525905987723409),(1391,2531609),(1393,2924873),(1400,3481929),(1409,954842291477291049),(1410,2352974937655355013874126740987924),(1415,14295834808),(1422,14430052536),(1427,53199119357155448965939336),(1433,88521222373392),(1435,16040730798),(1438,14020097521898996146236),(1445,13134604256868827963428),(1451,99135754491495030974652441),(1457,549707643026093256057979797638),(1467,470472831936374912462766710939),(1469,119688342092277903713206338),(1475,999917328065151126),(1478,15168028838),(1483,15973761121),(1485,15839568036),(1491,972895731307823254),(1494,15973785697),(1500,99136086640974748669124625),(1503,4427119891651573693960647503465179189317148693),(1504,19948973304261589440970756),(1506,118761551708293),(1511,12617964804669790674951),(1517,11437553313092724842521),(1520,465521071705446415068332007572),(1521,103669890568996971143118898),(1524,124259780837511),(1536,986407079945396372),(1540,250093206342352544623625445398),(1541,15369535652),(1542,15906472125),(1545,8449626715836684763268),(1547,98967322140813),(1552,16040706225),(1556,828759099802173573),(1560,1067448230181314708),(1564,262472305868963647901279993884),(1568,1932119558366347284),(1569,1017931176953036934),(1572,1022421581635739802),(1573,11437373172956055117849),(1574,14295834793),(1576,9798992004),(1581,84627943648308485461057558),(1585,124809201172684),(1587,93696437024583479422476329),(1590,89464347903039054343864345),(1593,11363649245956488470569),(1595,11363757363134139375652),(1605,18777495616067495222851165422361100332),(1607,297098986820909888007771796829231373442270896157040644),(1608,32038674249289998237229062),(1618,89464680084040120937947153),(1620,88521222914078),(1625,15237542093418975084594),(1629,14610330271413866733609),(1643,114859316620751259287593005),(1652,4503165401820218841489587874013326),(1657,3505205672211856277508),(1664,115457101795695841719599151),(1666,7896102784337878179975),(1670,11363649242107862130708),(1673,1657383493724545097),(1674,125909249392804),(1680,14315123807345938309124),(1687,84628386433217748785111057),(1689,7969930299079226876039),(1694,15385107033861393260580),(1700,4612194980714175078429),(1701,8376944686985552994818397932314679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562534 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x28c0b5888b0a6d 0x5d41b084a703b6 0x118c4ef802b0002 0x21543008082815b) (w 0x10ac43280370376 0x1bac37081c301de 0x2b463185bb002a 0x118c2ae859f013e)) (q (w 0xac00080050646 0x20e339822f08e2 0x343433788bd1921 0x268c30d836b19ae) (w 0x1f8c07687370d96 0x259417081bb0fd6 0x18cc59b8689189a 0x16c24985fb002a))) (q (q (w 0xd84098816f009e 0x1a3c23880010646 0x119c01e80350106 0x19cc29b80ef0b3e) (w 0xac0ba8009012e 0xbfc0f4409f800a 0x100c2098641015b 0x7a2059c4670bf6)) (q (w 0x15c39583df0826 0x1a4c28480b304c6 0x167c00080050646 0x1a3c2bf809f002a) (w 0x318c01a80970106 0x12e442a409f8012 0x33450e81c30fe2 0xbfc03081f10102)))) (q (q (q (w 0x18623385fb0c82 0x218443280c710a9 0x15c3b681f10103 0x104c02c806104c6) (w 0x5401b81bb0806 0x20c34784710002 0xac114842b006a 0x240028c63012e)) (q (w 0x104c0f74059813e 0x17ec0948c011132 0x5bc02d80550b0a 0x1c233809f00b2) (w 0xcec0ba8361001e 0x19b40158001000a 0xd404b80830d1e 0x2122007c00918c6))) (q (q (w 0x165441b8845018e 0x35244234055800a 0x1544a488b900b3 0x6ec01b8015000a) (w 0xd400480970106 0x25c00780e708e2 0x1860738096801f 0x24ec43185b70385)) (q (w 0x28740e18080813f 0x140158001013e 0xd400480970106 0x34cc2fd4081802a) (w 0x2f40f884e109aa 0xdc20184130102 0x129c34780610146 0x6ea030c00f08c2))))) (q (q (q (q (w 0xd0c04040a388e2 0x37401b84030826 0x14dc5e2812901b6 0x5d400780a300c2) (w 0x19cc002833b0056 0x3e04b80090d1e 0x1e74686887b0bbd 0xb0c11c86010e42)) (q (w 0xdc0dd896f1186 0x11c401580010646 0x256c002868312a2 0x25c041800f128a) (w 0xd400486730b9e 0x1ca40988c408013 0x40c51b800b0842 0x400289370552))) (q (q (w 0x10fc370400f8056 0x201c06580e680c3 0x302425c886b109e 0x25140a185a70daa) (w 0x2c3c209896f00c2 0xc8c4618239001e 0x25440158001000a 0x256c01b84710376)) (q (w 0x214a007c009006a 0x2424e8017001a 0x36002800f0cfe 0x14d40738673019d) (w 0x1402c8017887e 0xd44a4800f0012 0x11c40dd80371172 0x20f4006893a80b3)))) (q (q (q (w 0x1c9c3d185dd0b9e 0x180402c892d146e 0x22e411c81bb0c36 0xac00083611292) (w 0x3c33f803508e2 0x55a02cc037000a 0x360078059001a 0x3400b80550029)) (q (w 0x6ec01b8009006a 0x36007805908e2 0xa401381df05dd 0x13c2e1815f093e) (w 0x108408c80610812 0x34231800b163a 0x127400083610456 0xdc00780090942))) (q (q (w 0x151434e400980b2 0x1e7c4c687211332 0x12c414a400b8646 0x1c442bc894b13fa) (w 0xc8c113858f0a1a 0x1c844c989990206 0x163c49d400d946e 0x15ac0158001001a)) (q (w 0x8e42388009003a 0x189c463400f800a 0x1d1414385df0bba 0x26643d186b106d6) (w 0x1c84393806500da 0xd8420c8d0d011e 0x5e11c867f0646 0x10e42f0861b0375)))))) (q (q (q (q (q (w 0x1c4435887450b26 0x1c8439389990f46 0x19fc19183610832 0x3fc2b7892d0472) (w 0x50c3328515002e 0x7400780230d16 0x1400084710012 0x180440d40358056)) (q (w 0xdac0dd872f0c36 0x3fc01a834101c2 0xc8c3328515002e 0x1411c801d0cfe) (w 0x50c345856f1262 0x11c4004800f0046 0x5200bc0010056 0xc8c3ae80358b4e))) (q (q (w 0x50c2b7892d000a 0x11c4004800f0046 0x13e00b80010056 0x264c2a78cf30a99) (w 0x1a2c0708c730e42 0x1b4047405584ce 0x12b4327405981fe 0x14414a861b0faa)) (q (w 0x6ec4c987a30f72 0x1c843938287050a 0x1540798d0d011e 0x5c027826700b2) (w 0x24b4498868b0286 0x4191800f0046 0x2400e856f0056 0x1c72007c00508e2)))) (q (q (q (w 0x173c1b4872f00be 0x115426485f90632 0x19fc191854f0a9a 0x142388009003a) (w 0xac0a1868b04c6 0xf0c64840178002 0x1ad41a28653047e 0x312c13482e90dfa)) (q (w 0x5c3c087370d96 0x19fc19183610832 0x142388009003a 0xac0a1868b001e) (w 0x3dc38e40238002 0x1fa400a86930b8a 0xfc40c87791436 0x15ac2b7802b0646))) (q (q (w 0x11c4004801d0cfe 0x434585d5000a 0x1de43068930807f 0xfc02580170046) (w 0xcec00083610d16 0x3c004856f000a 0x15ac2b78068802f 0x8e2388009003a)) (q (w 0x18340c185970081 0xcec1b081030af2 0x24b2020c1430d16 0x1b9450d8041006a) (w 0xdac3ae872f0e6a 0x1a2c0a1803f002e 0x400283230046 0x2400e856f0056))))) (q (q (q (q (w 0x2b5c3fd401788e2 0xe9443887950782 0x1e341ef885f0376 0x169c46786d50fa2) (w 0x24b445a80150586 0x5c33080230a1a 0x15bc0158001001e 0x3e2388009003a)) (q (w 0x29041b5826301c5 0x17143f587e50e6e 0x2eb400a86330b4e 0x14191892d125e) (w 0x11c4004801d0ade 0xac0a1868b001e 0x181c01740178002 0xf1c1e187150ebe))) (q (q (w 0x174c1b582e90016 0x22e44a482f10152 0x5c081858f1296 0xd8420c868b0286) (w 0x19fc01580010646 0x142388009003a 0x5e011800b801e 0x302c2e9842b0049)) (q (w 0x163c118894b1292 0x40028103001a 0x11c4004801d0056 0x960118017001e) (w 0x7ec06883f510bd 0x34bc0c087fb03ea 0x15c1b587350dca 0x26cc2e5821f04c6)))) (q (q (q (w 0xd8424484830916 0x5c14080050646 0xac01181430d16 0x210c49688890002) (w 0x15bc012892f0ba6 0x60201ac00f0012 0x1ca434e86e50b92 0x302c11883450e42)) (q (w 0x7433f8323006a 0x8c0a1800508e2 0x174c49680010056 0x242b78025125e) (w 0x3ac1b54035801e 0x19fc19187370d96 0x1fac2e28014807f 0x74118803f0083))) (q (q (w 0x50c345801708e2 0x18cc49880010046 0x94497892d175a 0x3cc00780090ade) (w 0xac002803501fe 0xdac39b8040802f 0x302c24189b304c6 0x24bc5d68633002e)) (q (w 0x1a2c0a18025125a 0x400283230046 0x2400e856f0056 0x32007c00f08e2) (w 0xdac0c1892d0506 0x1a2c0a1800b10fe 0x1c844cc80fb0ade 0x3c4b487290dca))))))) (q (q (q (q (q (q (w 0x11c4004801d0646 0x8c0158001000a 0x25442cc892c8013 0x10ac370400b84ee) (w 0xf2430d85ff10fa 0x1b2c3ee87270f46 0x14191895112d2 0x2448f802b0002)) (q (w 0x24442dd8120801b 0x1a942e9845f0c32 0xf2433f800d1292 0x1a4c44886cb0fba) (w 0x545ed8863021a 0x25444b487211332 0xac00280010646 0x36005893b129e))) (q (q (w 0x2c00685691275 0x342ca8944801b 0x5e01b88c2801f 0xdc461860502f1) (w 0x15a4015820109f2 0x165400489270a2e 0x34007859512d6 0x2f6c00a400b8016)) (q (w 0x60436e8999001b 0x275c435813103f6 0x3bc0888797141a 0xac00080050a6e) (w 0x3e09785170ad2 0x11c320817d0189 0x174c00480050676 0x174c0188037003b)))) (q (q (q (w 0x46c00e4023975a 0x8c28f84270f8e 0x174c452800106c2 0x228c3ad401d975a) (w 0xbfc4a08ac1100e 0x104c22a896b096a 0x46c2e586410822 0x249c00083611186)) (q (w 0x2eb42e9802b0012 0x7401b80070d1e 0x1401589370206 0x256c3bd8016803b) (w 0xac0048927003a 0x25aa00bc005126e 0x29343bd801500de 0x258c000832312b6))) (q (q (w 0x24dc0818009124e 0x7600780050056 0x127432088990159 0x1e5c60981a102be) (w 0x243e383a5049e 0x7b2011c20f0ba6 0x155c2aa889901d2 0x174c1a989870aa6)) (q (w 0x41b0820f0046 0x1419d802b02ea 0x24dc00080a50012 0x3c00b80050056) (w 0x2e6a007c01d175a 0x3c42740178072 0x7625a80c8801f 0x275a011c68d049d))))) (q (q (q (q (w 0x4440478c510262 0x4bc03c853701de 0x21340dd89591182 0xac00080050646) (w 0x962b480370a2e 0x25ca018c079011d 0x13e4018885503f6 0x46c08b8640806b)) (q (w 0xd842e98bad08be 0xdc002833b0002 0xd442e40398ad2 0x4c46288a0d10ca) (w 0x3bc28b8ba71116 0x186c2058752806b 0x212441b85ff1582 0x10942ad8111008a))) (q (q (w 0x3bc292845508da 0xd40e180148083 0x45429b859f0082 0xac00080050646) (w 0x8ac01b85170012 0x3c01c80250ad2 0x962b48517178a 0x38403880f30061)) (q (w 0xe6046803584ce 0x20fc0bc89390d12 0x17fc2c78931116a 0x4002832309f2) (w 0x163c48d40418056 0x1060048041008b 0xc412d80f301c1 0x11e191813b03f6)))) (q (q (q (w 0xf0403f80ef11a1 0x8e402e87fb107e 0xe42ff84f90c36 0x11c08089390d12) (w 0x24c442188b5107e 0x1419180450b1e 0x24012800f0002 0x6e00d80070056)) (q (w 0xac002877b1269 0x9400d88c10376 0x6e012800f01ea 0x11201cc0f5001d) (w 0x28bc49940458012 0x1474488812d0b7a 0x1fec599885f0a3e 0x22c41e080470082))) (q (q (w 0x5d430d883f00d6 0x222430182390676 0x14022877b1262 0x210c49a802b0002) (w 0x114002802b0ef6 0x3c012801b0072 0xdc012800f072e 0x2ddc10781ee8037)) (q (w 0xf7c2c7884310be 0x1cdc3f586a90073 0x1061c386930d12 0x210c42f8b7703e5) (w 0x4c41ef858f008f 0x98c020836b14d6 0x1384272863f0bf2 0xcec0ba809b130e)))))) (q (q (q (q (q (w 0x8ac1c386890646 0xe41b4404f8c66 0x18fc5c380410262 0x1a2419184e109ca) (w 0xe6319822b070e 0x20d2020c1e30109 0x17bc01c86411842 0xac000804f0bda)) (q (w 0x9400780050676 0xe61d280150036 0xabc13783110081 0x11fc57185dc8083) (w 0x24d430d84f90bfe 0x8c42c7891b125e 0x18c04c831d0542 0x19fc19d81750546))) (q (q (w 0x7c40588046809f 0xc7420284150182 0x1554236804f1852 0xe1c2fd84550aae) (w 0x11e19d80410456 0xa9c16f80291861 0x4e2014c2470156 0x105c62883df02be)) (q (w 0x83c02983170052 0x163c421885f143e 0x11c13185f104ea 0x8ac1c386930646) (w 0x19d4336833b0082 0xea2014c5cf0ce6 0x9c0c182df143e 0x8ac12382a700c6)))) (q (q (q (w 0x287c1d48652804f 0x3122023c33b0782 0x270c023841703ba 0x27ec37280270c26) (w 0xdac628872f0e6a 0x16f42b2813102be 0x19cc11583230676 0x217a013c27504c6)) (q (w 0x78427340478162 0x27ac20685071892 0x9c2b2831d080a 0x261c31685fb0b7a) (w 0x2e5c3398029093a 0x1a2400d81750072 0xcec1d280410456 0x40028387008e))) (q (q (w 0x940158015001e 0x241c018401b8012 0x4146338715177e 0x20fc03580130786) (w 0x24d430d823909f2 0x163c498892f116a 0xc8c1b084190246 0x2400086890cfe)) (q (w 0x6c022802b000a 0x6e012800f002a 0x1d459987ef1061 0x7d40c081870276) (w 0x1419d8016804f 0x7200bc5d30012 0xd841a9822508d2 0x83c2e980090002))))) (q (q (q (q (w 0x35c323401d802e 0xac49a8b030c0a 0x186400e87fb09f6 0xa045d68633002e) (w 0x761c38014802f 0x14421801710be 0x6c012800f0002 0x5e007858f0056)) (q (w 0x2d8a014c58f001d 0x12d442980c90aaa 0xd74107815f0342 0x3144609885f093a) (w 0xdc49c824f070e 0x210c45a87c7074a 0x1401580010052 0x174c012800f0012))) (q (q (w 0x11400b801b175a 0x3e005800f004a 0x2b4a00bc009123d 0x42c11f8241191e) (w 0x1f42cb858b0e5e 0x1a242ff861b0142 0xd8420c8015129e 0x254433f80010646)) (q (w 0x252c01580050206 0x6e00b89490862 0x9c43181a10ee1 0x1ca44cc86e517b6) (w 0x155c2aa83450e42 0x31442982310492 0x543e28c13093a 0x8ac01b8847049e)))) (q (q (q (w 0x419187c7074a 0x14944a8867f0012 0xac0028103002e 0x72a012c01b0ba6) (w 0x17a401981a5181a 0x14940048c0b018a 0xc0c06940278ba6 0x1c2c6528c6d0ffe)) (q (w 0x305c04e83450e4e 0x218c65480270462 0x11a430284b5012a 0x541a9894f08da) (w 0xc8c19d817506c2 0x254433f80090002 0xac00281030a4a 0x9442388b90ba6))) (q (q (w 0x1f1200bc01b002e 0x4bc01b83ff1316 0x24b442385690a2e 0x5c00083610ba6) (w 0x266400688628037 0x34343e28721141a 0x14dc45c80ef0222 0x15a428b812f006e)) (q (w 0xc8c49688471292 0x5c0158001000a 0x36005800f0036 0x4002801d10c1) (w 0x34015893b128a 0x98c68289b2801f 0x26644da836b07be 0x22dc40788bf0dba)))))))) (q (q (q (q (q (q (q (w 0xac002832306c2 0x2eb42e98009123a 0x2c422820f1276 0x400a8689001a) (w 0x287c14b87ae802f 0x15d4026863f04ea 0xe9401b8023003e 0x2234004802b02ea)) (q (w 0x83c49d8bad0ba6 0x6e006800b108a 0x250c0f884cb1579 0x2114107863309c2) (w 0x5434986890016 0x247445b8079128a 0x15c00b81310056 0x2eb4007801b101e))) (q (q (w 0x174c00680091276 0x9ec320800106c2 0x2eb4007801b101e 0x174c00680091276) (w 0x83c026800106c2 0x2c4228009001e 0x30a007c00d0ba6 0xd4c5f483dd0172)) (q (w 0x203c00380b50176 0x81443087fd0036 0x41b081f503f6 0x24002833b0056) (w 0x174c0058845111a 0x3c006893b175a 0x5e0498036801f 0x1a2419d808d116e)))) (q (q (q (w 0x21840058845041e 0x24ac0008005070e 0x24f44a280150b1e 0x1ff4004891d001e) (w 0x34015893b040a 0x83c19d80168037 0xe1c430800b108a 0x163c4958001000a)) (q (w 0x1ff40078945002a 0x34015893b040a 0x22dc01a883e8017 0x24fc191801b0016) (w 0x24f44a2861b00d6 0x144a18001001e 0x3448e802b1276 0x1da005c0150012))) (q (q (w 0x16242c98a0f07d2 0xf0c35e8aa5002f 0x20fc009808701e6 0xd8420c88b700fe) (w 0x1ac27c893f0646 0x5a00dc93d0c36 0xd8420c83c70786 0x1f4431a8152802f)) (q (w 0x1a942c48ad316f6 0x1af455280170b26 0x19fc1b0841901e6 0x1a4c344861b00d6) (w 0x1a943928652802f 0xd24680401d8cfe 0x8e34483e90c6e 0x1c546488907077d))))) (q (q (q (q (w 0x5c00e83c70786 0x1ac19183610832 0x186c34980230d12 0x281200bc4f90bfe) (w 0x61414486dd0096 0x5c00ec13f00ce 0x1a24005801b0502 0x40028323002a)) (q (w 0x13e4015893f128a 0x24f44a185ff1276 0x24006891d001e 0x193c1738a0e8017) (w 0x1ee466b866f0c8e 0x1cbc39989fb1346 0x224053400d8c36 0x3e2c483230076))) (q (q (w 0x2c305811f0029 0x14000800f002f 0x13e42ff861b0016 0x32ca007c02b0b26) (w 0xf0c36e8a190a82 0x22fc1b387e10512 0x1e441f801304b6 0xd8420c84f9001e)) (q (w 0x186c33f81430d16 0xc8c005803b0bfe 0x3e01580050002 0xf0c50c8d3d0dbd) (w 0x96c3f08185078e 0x106403c8239107e 0x17fc33f814306c2 0x21d2009c3230076)))) (q (q (q (w 0x9a4397800d08ee 0x19c35a86bd0dfa 0xd8420c81850302 0xc8c01d85ff0c36) (w 0x198434a89a88037 0x21d466b8871085e 0x1b7c36e89fb1346 0x17fc30d83610832)) (q (w 0x604079801a8047 0x4c0a1868b0046 0xdac1748c908037 0x26740c086dd1332) (w 0xe191800301e6 0x195c29584ed015d 0x2f0422c8bcf003a 0xdac20e82e90af2))) (q (q (w 0x268c4cc89931896 0x106436f86dd1306 0x186c0a1868b06c2 0x4c191803b0bfe) (w 0x344c18a68803b 0x1af437e82690e5e 0x604033833d0d6a 0xf0c001801d030a)) (q (w 0x4c4a5801b078e 0x10642ff803b001e 0x50c345832306c2 0x19fc000802b0016) (w 0x1fe2001c61b000a 0x217459980370126 0x246c42086d50f2a 0x169c19d858f0b2a)))))) (q (q (q (q (q (w 0x2c00a82c30f1a 0x2448f8001000a 0xc2ea800f8056 0x1b942c9808a8027) (w 0xdac3d387350faa 0x1643f08a19007e 0x1a2c19183610832 0x247c11c867f0286)) (q (w 0x180441f83c70786 0x248c00988b308b6 0x4002861b0006 0xe00580090056) (w 0x1c1ee82af1719 0x2440780050676 0xd842e9800b0a7e 0x12a464540138002))) (q (q (w 0x1f443c68a610b9a 0x169c46783e907c6 0x162400a86930586 0xd8420c8923123e) (w 0xac0058009000a 0x169c4f8401b8002 0xac00080150586 0x6c27c801d8016)) (q (w 0x10c1e386ce8047 0x1b744fd89b90ca6 0x1bf435a81810dbe 0x310c2fb803d04d2) (w 0x312c1b5826305d2 0x1419183610832 0x50c345853f0012 0x174c000802b0016)))) (q (q (q (w 0x9244e1809e804b 0xe941538417002a 0x211c3ff831d0436 0x2c29f802b0002) (w 0x9e11580050782 0x291c15e82311a29 0x19c07980270042 0x6140c0806300ea)) (q (w 0x1cd44fd86e512d2 0xd8420c80250e5e 0x6c00081430646 0x8c45c802b0016) (w 0x174c002867f0006 0x60456f86528043 0x252c0108948804b 0x67a010c0030046))) (q (q (w 0x20e428a80d903aa 0x1ba458282370032 0x106438a8a0f177e 0x994625899306c2) (w 0x50c345899906d6 0x344c4a540198646 0x2446a5859c8047 0x1af435f87850446)) (q (w 0x8dc31080f3154a 0x31dc21d866f004a 0x1c4401180190786 0x1ee43cc89690e9a) (w 0x1b9c4fd89a31332 0x61436f86dd0dc6 0x6c01080790c0a 0xc8c1b084190006))))) (q (q (q (q (w 0xac00581430d16 0xe002867f0002 0x144c29784571871 0x1d1455a843d059e) (w 0x3cc35e86b10446 0x19bc32982370c42 0x641e18c770876 0x2664578874d0e22)) (q (w 0x1b7437189fb1346 0xc8c1b084190dbe 0x181403c867f0d16 0x193c259843c8037) (w 0x181457887b90f0e 0x1672010c30d09fa 0x843ec866f0c42 0xb43b040218412))) (q (q (w 0x1d1455a85130042 0x1ac437787850446 0xf8435a8aa50d7a 0x10644cc8c4b0e22) (w 0x19fc345832306c2 0x50c62d860500f2 0x6c4d580ff01e6 0x14bc36c8d208043)) (q (w 0x2f8a011c02d0b12 0x15e435e854d0446 0xb3c2ce84590a26 0xa42012c7450f06) (w 0x11641338b570c8a 0x188401180250d62 0x1f4438287510cde 0xd8420c86970042)))) (q (q (q (w 0x1e433f868b0646 0x3cc0a18c5b0c0a 0x8600d89ab01fe 0x1d1c5528459059d) (w 0x1c143a882911976 0xd8420c80191432 0x31b200cc60500f2 0xc24119874d146a)) (q (w 0x28e44b440238c0a 0x3cc00c402581f6 0x844d580ff18b6 0x94011867f0036) (w 0x66191814300f2 0xac27c85c90091 0x174c4a580030016 0x181400c860912aa))) (q (q (w 0x14005802b0002 0x139425d40198006 0xf7c2c080c30c26 0xdc18e804d003e) (w 0x219c40188cf074a 0x8145d680151096 0x174c4a5820103f6 0xac0008955117a)) (q (w 0x7d4005853f0012 0x27cc52089e28037 0xf8c3f284a90b12 0xfa42e287d10b26) (w 0x106434982c3119e 0x2eb4319801506c2 0x400280190036 0x6e01580030016))))))) (q (q (q (q (q (q (w 0x233c50f83df15ad 0x200400a83a50082 0x6c45d884910ca 0xcec10081fb040a) (w 0xc1158001000a 0x6e00c802b0016 0xb745f040219292 0x211c50f80e90222)) (q (w 0x1cbc28d89fb12d2 0x9d4137836b18a2 0x15d4431804d04c6 0xd841d28037049e) (w 0x14191833b02ea 0x50c345853f0012 0x8ac000802b0016 0x436a88b90ba6))) (q (q (w 0x6c01080150016 0x6600181f50032 0x2e3459e826313c1 0xcec1d28041002a) (w 0x50c34580050646 0x1754000802b0016 0x10bc2a3401b8032 0x13f45dc8183001a)) (q (w 0x286c04987ff00ea 0x1ccc39a8af10dca 0x2e3404f826306d6 0xe9401b8041002a) (w 0x252c00d83c9108e 0xc8c19d83610832 0x50c345853f000a 0x2c00181f50002)))) (q (q (q (w 0x642ff85d50056 0x13e400b80b6801b 0x17fc30d800b000a 0x34017892c802f) (w 0x642ff800b1296 0x122006c019002e 0x3445c84f906f6 0x186c005853f0056)) (q (w 0x12006c0190bfe 0x22f400c800b016e 0x1164257401b9172 0x19bc1f48c9113e6) (w 0x1f64625836b19ae 0x1cdc36584cd1536 0x1e743d287a30a26 0x10642ed81070f4e))) (q (q (w 0x50c345832306c2 0x1a4c2ff861b0cfe 0x1ee43f5839c8043 0x233439987370fa6) (w 0xc5c20b83df1896 0xf1c1e1884700a6 0xd8420c83c10792 0x252c11581430d16)) (q (w 0x9e29f809f0d26 0x144c1f4823f0b71 0x1f044438c4b148e 0x1f4439b86cb099a) (w 0x10d40138b3d0fba 0x543498021085e 0xc8c1b08419074a 0x1433f80010d16))))) (q (q (q (q (w 0xac005800303ea 0x19d433685ff0c36 0x5c4a5800d0b9e 0x1672006c0190036) (w 0x2d2c4c187b51a26 0x28643c284970932 0xf0c13380f3154a 0x8c02c8031004a)) (q (w 0x1dec11c883f011a 0x642ff800d00f2 0x1a2c19183610832 0x4015800b0286) (w 0x3600180050cfe 0x28641f885a70c49 0x1de4625836b04ca 0xc8c1b084190e5e))) (q (q (w 0x291200bc1430d16 0x3cc2e484750cca 0x260c20587d50bba 0x16448f81fb002e) (w 0x248c33f81430646 0x8e4000802b0016 0x2400283c3078e 0xc30d8601107e)) (q (w 0x2c9a00bc00d000a 0x2d402d83dd07ea 0x203c0098007152a 0x2eb4420885d0ff2) (w 0x247c10081fb040a 0x246c00b89210ba6 0xcec1b0828108b6 0x240158001000a)))) (q (q (q (w 0x7d4115800b0a7e 0x33a2003c00d0006 0x1604061826f09ca 0x13405d885307be) (w 0x1fe44678037063a 0x545d6884110ba 0x410081fb040a 0x2c29f80090056)) (q (w 0x247c2e981f50456 0x2400388b30006 0x1c459800f001a 0x1cca001c009001a) (w 0x4c131836b098a 0x14191828100f2 0xac00081430d16 0x14fc1548009124e))) (q (q (w 0xc4a88bad0016 0x9d450f807a800f 0x13442788070c7e 0x804102886b003e) (w 0x7436a83a503ea 0x2eb400388c3002a 0xaa411580010ba6 0x13e4015800b0a7e)) (q (w 0x24001892712a2 0x213c0498806800f 0x7d4100820510d6 0x5400e86d5006e) (w 0xac00080050676 0x24493895109f2 0x2c29f80030552 0xeb44d7400d800e)))))) (q (q (q (q (w 0x27fc639841d1976 0x1a2c38287210f3a 0x14436084f4801f 0x2a9400789931372) (w 0xd9c039808d04ce 0xd8420c80150b4e 0x16427c89630d16 0x3cc2ff8079005a)) (q (w 0x50c00688c30062 0x2544003895b0016 0xc8c0048003124e 0xe01580050002) (w 0x29e441c400792d6 0xd8420c8715177e 0x257c07f81430d16 0x1400181bb1356))) (q (q (w 0x1d3401580010016 0x1419186dd0e42 0x169c16180070002 0x2c46783e907c6) (w 0x36000802b000e 0x287c1a082310109 0xe944028ad70782 0x249442688c10e7e)) (q (w 0xc00081430646 0xac2ca80050cfe 0x14fc0048011000e 0xb0c36e87210016) (w 0x446783df001a 0x16003800b0056 0x540028003129d 0x436a8868800b)))) (w 0x1400a80030016 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h28 h32 h44 h46 h64 h96 h115 h116 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1562534 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3910,(R u1 Z3 1),(R u1 Z3 1)⟩,Z790,(R u128 (R u96 Z1636 96) 128),Z2660⟩,⟨⟨Z174,Z3992,Z174,Z174⟩,Z989,(R Z1844 u44 44),(R u57 Z2954 57)⟩,⟨⟨Z474,Z4083,Z474,Z474⟩,Z1180,Z2044,Z3505⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1391 u123 123),(R u101 Z2320 101),Z3724⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3930,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),Z2767⟩,⟨⟨Z259,(R Z4010 u120 120),Z259,Z259⟩,(R Z1037 u116 116),(R u101 Z1891 101),(R u46 Z3168 46)⟩,⟨⟨Z502,Z4106,Z502,Z502⟩,Z1235,(R u121 Z2109 121),Z3563⟩,⟨Z645,(R u124 Z1436 124),Z2383,Z3778⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3949,(R u1 Z92 1),(R u1 Z92 1)⟩,Z903,Z1750,(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R Z349 u69 69),(R Z4030 u120 120),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1078 21),Z1958,Z3328⟩,⟨⟨Z521,Z4128,Z521,Z521⟩,(R Z1310 u28 28),Z2181,Z3613⟩,⟨Z705,Z1500,(R (R Z2431 u112 112) u127 127),Z3833⟩⟩,⟨⟨⟨Z139,Z3971,Z139,Z139⟩,Z934,(R u115 Z1797 115),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z441 65),Z4051,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1129,(R u101 Z1998 101),Z3434⟩,⟨⟨Z554,(R Z4155 u120 120),Z554,Z554⟩,Z1341,(R Z2220 u123 123),Z3665⟩,⟨Z761,Z1565,Z2566,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3917 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z801 u32 32),(R u128 (R u96 Z1645 96) 128),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z178,Z3996,Z178,Z178⟩,(R Z1010 u28 28),Z1855,(R u57 Z3012 57)⟩,⟨⟨Z486,Z4087,Z486,Z486⟩,Z1195,(R (R Z2063 u112 112) u120 120),Z3510⟩,⟨Z595,Z1422,(R u46 Z2332 46),Z3752⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3935,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),Z2778⟩,⟨⟨Z288,(R Z4016 u127 127),Z288,Z288⟩,(R u21 Z1049 21),(R u101 Z1896 101),(R Z3233 u64 64)⟩,⟨⟨Z506,(R Z4113 u127 127),Z506,Z506⟩,(R u57 Z1248 57),(R u46 Z2124 46),Z3569⟩,⟨Z656,(R u124 Z1440 124),Z2389,Z3795⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3953,(R u1 Z103 1),(R u1 Z103 1)⟩,Z922,Z1755,(R Z2881 u64 64)⟩,⟨⟨Z400,Z4036,Z400,Z400⟩,(R u21 Z1085 21),(R u37 Z1969 37),Z3337⟩,⟨⟨Z530,(R Z4133 u112 112),Z530,Z530⟩,(R Z1314 u28 28),(R Z2191 u44 44),Z3641⟩,⟨(R Z720 u110 110),Z1519,(R u46 Z2439 46),Z3854⟩⟩,⟨⟨⟨Z151,(R Z3977 u120 120),Z151,Z151⟩,(R Z959 u51 51),(R u115 Z1808 115),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z449 65),Z4055,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1140 21),Z2011,Z3447⟩,⟨⟨Z558,(R Z4161 u127 127),Z558,Z558⟩,(R Z1364 u28 28),(R u124 Z2252 124),Z3680⟩,⟨Z771,Z1571,(R (R Z2589 u116 116) u122 122),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,Z808,(R u128 (R u96 Z1650 96) 128),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z182,(R Z4000 u112 112),Z182,Z182⟩,(R Z1014 u28 28),(R Z1868 u116 116),Z3105⟩,⟨⟨Z492,(R Z4096 u120 120),Z492,Z492⟩,(R u96 Z1213 96),(R u57 Z2074 57),Z3517⟩,⟨Z612,(R u124 (R u96 Z1427 96) 124),(R u46 Z2342 46),Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3940,(R u65 Z67 65),(R u65 Z67 65)⟩,Z883,Z1726,(R (R Z2803 u120 120) u126 126)⟩,⟨⟨(R Z323 u5 5),Z4021,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1062 85),(R u46 (R u37 Z1910 37) 46),Z3317⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,(R u121 Z1271 121),Z2147,Z3575⟩,⟨(R Z670 u69 69),(R u85 Z1478 85),Z2395,Z3825⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3960 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,Z926,Z1761,(R u57 Z2915 57)⟩,⟨⟨Z404,Z4040,Z404,Z404⟩,(R u85 Z1105 85),Z1983,Z3351⟩,⟨⟨Z541,(R (R Z4139 u112 112) u126 126),Z541,Z541⟩,Z1325,(R Z2195 u44 44),Z3652⟩,⟨Z724,(R u96 Z1527 96),(R Z2511 u51 51),Z3873⟩⟩,⟨⟨⟨Z157,Z3982,Z157,Z157⟩,Z970,Z1818,(R u121 Z2941 121)⟩,⟨⟨Z460,Z4060,Z460,Z460⟩,(R u85 Z1157 85),Z2020,Z3471⟩,⟨Z562,Z1369,(R u124 Z2265 124),Z3712⟩,⟨Z775,(R Z1577 u32 32),(R u115 Z2636 115),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3926,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u96 Z815 96),Z1659,Z2753⟩,⟨⟨Z189,Z4006,Z189,Z189⟩,Z1018,(R u37 Z1885 37),(R u57 Z3117 57)⟩,⟨⟨Z498,(R Z4102 u127 127),Z498,Z498⟩,Z1220,(R u121 Z2096 121),Z3524⟩,⟨Z617,(R u96 Z1432 96),(R u46 Z2348 46),Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3944,(R u65 Z71 65),(R u65 Z71 65)⟩,Z898,Z1734,Z2826⟩,⟨⟨Z335,(R Z4025 u112 112),Z335,Z335⟩,(R u85 Z1069 85),(R u101 Z1937 101),Z3322⟩,⟨⟨Z517,(R Z4123 u127 127),Z517,Z517⟩,Z1282,(R Z2167 u122 122),Z3598⟩,⟨(R u46 Z687 46),(R u85 Z1488 85),Z2406,Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3965,(R u65 Z127 65),(R u65 Z127 65)⟩,Z930,Z1774,(R u57 Z2920 57)⟩,⟨⟨Z429,Z4045,Z429,Z429⟩,(R u85 Z1109 85),(R u101 Z1988 101),Z3401⟩,⟨⟨Z546,(R Z4144 u120 120),Z546,Z546⟩,(R Z1337 u122 122),Z2211,Z3658⟩,⟨Z748,(R u96 Z1538 96),Z2557,Z3877⟩⟩,⟨⟨⟨Z161,Z3986,Z161,Z161⟩,(R u115 Z980 115),(R Z1839 u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z470,Z4079,Z470,Z470⟩,(R u85 Z1168 85),Z2028,Z3491⟩,⟨Z567,Z1381,(R u46 (R u37 Z2278 37) 46),Z3718⟩,⟨Z782,(R u96 Z1585 96),(R (R (R u115 Z2644 115) u116 116) u123 123),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3912,(R u1 Z9 1),(R u1 Z9 1)⟩,Z792,(R u128 (R u96 Z1639 96) 128),Z2663⟩,⟨⟨Z175,Z3993,Z175,Z175⟩,Z992,Z1846,(R u57 Z2955 57)⟩,⟨⟨Z475,Z4084,Z475,Z475⟩,Z1182,Z2050,Z3506⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1392 u123 123),(R u101 Z2322 101),Z3742⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3931 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),Z2768⟩,⟨⟨Z284,(R Z4013 u126 126),Z284,Z284⟩,(R Z1039 u116 116),(R u101 Z1892 101),(R u46 Z3178 46)⟩,⟨⟨Z503,Z4108,Z503,Z503⟩,(R u57 Z1239 57),Z2112,Z3564⟩,⟨Z647,(R u96 Z1437 96),Z2385,Z3780⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3950,(R u1 Z99 1),(R u1 Z99 1)⟩,Z906,Z1752,Z2866⟩,⟨⟨(R Z352 u69 69),(R Z4032 u126 126),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1080 21),(R u37 Z1959 37),Z3331⟩,⟨⟨Z522,(R Z4129 u120 120),Z522,Z522⟩,(R Z1311 u28 28),Z2185,Z3620⟩,⟨Z714,Z1507,(R (R Z2432 u112 112) u127 127),Z3835⟩⟩,⟨⟨⟨Z141,(R Z3972 u112 112),Z141,Z141⟩,Z936,(R u115 Z1799 115),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z443 65),Z4052,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1130 21),(R u101 Z1999 101),Z3436⟩,⟨⟨Z555,(R Z4158 u126 126),Z555,Z555⟩,Z1358,(R Z2221 u123 123),Z3666⟩,⟨Z762,Z1566,Z2567,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3918,(R u65 Z22 65),(R u65 Z22 65)⟩,Z804,(R u96 Z1646 96),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z179,Z3997,Z179,Z179⟩,(R Z1011 u28 28),Z1859,(R u57 Z3015 57)⟩,⟨⟨Z488,Z4088,Z488,Z488⟩,Z1198,Z2064,Z3512⟩,⟨Z598,(R u124 Z1424 124),(R u46 Z2335 46),Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3936 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R u65 Z868 65) 85),Z1712,Z2798⟩,⟨⟨Z290,Z4017,Z290,Z290⟩,(R u21 Z1053 21),(R u101 (R Z1904 u69 69) 101),(R Z3234 u64 64)⟩,⟨⟨Z507,Z4114,Z507,Z507⟩,(R u57 Z1251 57),(R u46 Z2135 46),Z3570⟩,⟨Z657,Z1447,Z2390,Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3955,(R u1 Z104 1),(R u1 Z104 1)⟩,Z923,Z1757,(R Z2883 u64 64)⟩,⟨⟨Z401,Z4037,Z401,Z401⟩,Z1102,(R u37 Z1970 37),Z3339⟩,⟨⟨Z531,(R Z4135 u112 112),Z531,Z531⟩,Z1317,(R Z2192 u44 44),Z3645⟩,⟨(R Z721 u110 110),Z1520,(R u46 Z2450 46),Z3861⟩⟩,⟨⟨⟨Z154,(R Z3979 u126 126),Z154,Z154⟩,(R Z962 u51 51),(R u115 Z1810 115),(R u57 Z2929 57)⟩,⟨⟨(R u65 Z450 65),(R Z4056 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1142 21),Z2016,Z3460⟩,⟨⟨Z559,(R (R Z4163 u120 120) u126 126),Z559,Z559⟩,(R Z1365 u28 28),(R u124 Z2257 124),Z3707⟩,⟨Z772,Z1572,(R (R Z2591 u116 116) u122 122),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3922,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z809 96),(R u128 (R u96 Z1651 96) 128),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z184,Z4001,Z184,Z184⟩,(R Z1015 u28 28),(R Z1869 u116 116),(R u57 Z3106 57)⟩,⟨⟨Z495,(R Z4099 u126 126),Z495,Z495⟩,Z1214,(R u57 Z2076 57),Z3519⟩,⟨Z614,(R u124 Z1429 124),(R u46 Z2343 46),Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3941,(R u65 Z68 65),(R u65 Z68 65)⟩,Z894,Z1727,Z2806⟩,⟨⟨(R Z324 u5 5),Z4022,(R Z324 u5 5),(R Z324 u5 5)⟩,(R u85 Z1065 85),(R u37 Z1911 37),Z3318⟩,⟨⟨Z513,Z4119,Z513,Z513⟩,(R u121 Z1274 121),Z2158,Z3577⟩,⟨Z671,(R u85 Z1481 85),Z2399,Z3826⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3961,(R u65 Z118 65),(R u65 Z118 65)⟩,Z927,Z1763,(R u57 Z2917 57)⟩,⟨⟨Z405,(R Z4041 u112 112),Z405,Z405⟩,(R u85 Z1106 85),(R u101 Z1985 101),Z3384⟩,⟨⟨Z543,(R (R Z4140 u112 112) u127 127),Z543,Z543⟩,Z1328,Z2198,Z3653⟩,⟨Z730,(R u96 Z1529 96),(R u121 (R u115 Z2516 115) 121),Z3874⟩⟩,⟨⟨⟨Z158,Z3983,Z158,Z158⟩,(R u115 Z971 115),Z1821,(R u121 Z2942 121)⟩,⟨⟨Z462,(R Z4061 u120 120),Z462,Z462⟩,(R u85 Z1159 85),Z2022,Z3473⟩,⟨Z563,Z1372,(R u124 Z2269 124),Z3713⟩,⟨Z776,(R u96 Z1580 96),(R u115 Z2639 115),Z3900⟩⟩⟩,⟨⟨⟨⟨Z35,Z3927,Z35,Z35⟩,(R u96 Z817 96),(R u37 (R u1 Z1666 1) 37),Z2764⟩,⟨⟨Z190,Z4007,Z190,Z190⟩,Z1023,(R u37 (R Z1888 u5 5) 37),(R u57 Z3118 57)⟩,⟨⟨Z499,Z4103,Z499,Z499⟩,(R u96 Z1222 96),(R u121 Z2100 121),Z3525⟩,⟨Z621,(R u124 (R u96 Z1433 96) 124),(R u46 Z2349 46),Z3773⟩⟩,⟨⟨⟨Z87,Z3945,Z87,Z87⟩,Z899,Z1735,(R Z2829 u51 51)⟩,⟨⟨Z343,Z4026,Z343,Z343⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1938 101),Z3323⟩,⟨⟨Z518,(R Z4124 u112 112),Z518,Z518⟩,Z1288,(R (R Z2168 u110 110) u122 122),Z3602⟩,⟨(R u46 Z690 46),(R u85 Z1490 85),Z2421,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3967,(R u65 Z128 65),(R u65 Z128 65)⟩,Z931,(R Z1788 u51 51),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z434 65),(R Z4046 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1111 85),(R u101 Z1995 101),Z3417⟩,⟨⟨Z548,(R Z4146 u126 126),Z548,Z548⟩,(R Z1338 u122 122),Z2214,Z3660⟩,⟨Z749,(R u96 Z1540 96),Z2562,Z3878⟩⟩,⟨⟨⟨Z164,Z3989,Z164,Z164⟩,(R u115 Z981 115),(R Z1840 u44 44),(R u57 Z2951 57)⟩,⟨⟨Z471,Z4080,Z471,Z471⟩,(R u85 Z1169 85),Z2029,Z3495⟩,⟨Z570,Z1384,(R u37 Z2291 37),Z3719⟩,⟨Z784,(R u96 Z1587 96),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3914 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z795,(R u128 (R u96 Z1641 96) 128),Z2666⟩,⟨⟨Z176,Z3994,Z176,Z176⟩,Z995,Z1849,(R u57 Z2956 57)⟩,⟨⟨Z479,(R Z4085 u112 112),Z479,Z479⟩,Z1189,(R (R Z2058 u112 112) u120 120),Z3508⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1393 u123 123),(R Z2325 u110 110),Z3745⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3932,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),Z2769⟩,⟨⟨Z285,(R Z4014 u126 126),Z285,Z285⟩,(R Z1040 u116 116),(R u101 Z1894 101),(R Z3180 u64 64)⟩,⟨⟨Z504,(R Z4110 u120 120),Z504,Z504⟩,(R u57 Z1242 57),Z2117,Z3566⟩,⟨Z648,(R u124 (R u96 Z1438 96) 124),Z2387,Z3782⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3951,(R u1 Z101 1),(R u1 Z101 1)⟩,Z920,Z1753,Z2875⟩,⟨⟨Z370,(R Z4033 u127 127),Z370,Z370⟩,(R u21 Z1081 21),(R u37 Z1961 37),Z3333⟩,⟨⟨Z525,(R Z4131 u126 126),Z525,Z525⟩,(R Z1312 u28 28),Z2187,Z3632⟩,⟨Z718,Z1510,(R (R Z2433 u112 112) u127 127),Z3839⟩⟩,⟨⟨⟨Z149,Z3973,Z149,Z149⟩,Z941,Z1800,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z446 65),Z4053,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1131 21),(R u101 Z2000 101),Z3437⟩,⟨⟨Z556,(R Z4159 u126 126),Z556,Z556⟩,(R Z1362 u28 28),(R Z2222 u123 123),Z3668⟩,⟨Z764,Z1569,Z2577,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3919,(R u65 Z23 65),(R u65 Z23 65)⟩,Z805,(R u128 (R u96 Z1647 96) 128),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z180,Z3998,Z180,Z180⟩,Z1012,(R Z1865 u116 116),(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z489,Z4093,Z489,Z489⟩,Z1201,(R u57 Z2067 57),Z3514⟩,⟨Z600,(R u96 Z1425 96),(R u46 Z2340 46),Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3938 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R u65 Z873 65) 85),Z1723,(R (R Z2800 u120 120) u126 126)⟩,⟨⟨Z293,Z4018,Z293,Z293⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),(R Z3235 u64 64)⟩,⟨⟨Z509,(R Z4115 u112 112),Z509,Z509⟩,(R u121 Z1265 121),(R Z2141 u44 44),Z3572⟩,⟨Z660,(R u21 Z1449 21),Z2392,Z3820⟩⟩,⟨⟨⟨Z113,(R Z3957 u120 120),Z113,Z113⟩,Z924,Z1758,(R Z2884 u64 64)⟩,⟨⟨Z402,Z4038,Z402,Z402⟩,(R u85 Z1103 85),(R u37 Z1971 37),Z3341⟩,⟨⟨Z532,(R Z4136 u112 112),Z532,Z532⟩,Z1319,(R Z2193 u44 44),Z3649⟩,⟨(R Z722 u110 110),(R Z1521 u32 32),(R (R Z2460 u44 44) u64 64),Z3866⟩⟩,⟨⟨⟨Z155,(R Z3980 u127 127),Z155,Z155⟩,Z967,(R u115 Z1811 115),(R u121 Z2939 121)⟩,⟨⟨Z455,Z4057,Z455,Z455⟩,(R u21 Z1144 21),Z2017,Z3467⟩,⟨⟨Z560,(R (R Z4164 u120 120) u127 127),Z560,Z560⟩,(R Z1366 u28 28),(R u124 Z2259 124),Z3708⟩,⟨Z773,Z1573,(R u115 Z2632 115),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3923,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z811 96),(R u128 (R u96 Z1652 96) 128),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z186,Z4002,Z186,Z186⟩,Z1016,(R Z1870 u116 116),(R u57 Z3111 57)⟩,⟨⟨Z496,(R Z4100 u126 126),Z496,Z496⟩,(R u96 Z1216 96),(R u57 Z2080 57),Z3521⟩,⟨Z615,(R u124 Z1430 124),(R u46 Z2345 46),Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3942,(R u65 Z69 65),(R u65 Z69 65)⟩,Z896,Z1728,Z2814⟩,⟨⟨Z331,Z4023,Z331,Z331⟩,(R u85 Z1066 85),(R u101 Z1932 101),Z3319⟩,⟨⟨Z515,(R Z4120 u120 120),Z515,Z515⟩,(R u121 Z1277 121),(R (R Z2164 u110 110) u122 122),Z3578⟩,⟨Z683,(R u85 Z1482 85),Z2400,Z3827⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3963,(R u65 Z125 65),(R u65 Z125 65)⟩,Z928,Z1765,(R u57 Z2918 57)⟩,⟨⟨(R u1 Z408 1),Z4042,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1107 85),(R u101 Z1986 101),Z3385⟩,⟨⟨Z544,Z4142,Z544,Z544⟩,Z1331,Z2201,Z3654⟩,⟨Z740,Z1532,Z2541,Z3875⟩⟩,⟨⟨⟨Z159,Z3984,Z159,Z159⟩,(R u115 Z972 115),Z1822,(R u121 Z2943 121)⟩,⟨⟨Z463,(R Z4063 u126 126),Z463,Z463⟩,(R u85 Z1166 85),Z2023,Z3475⟩,⟨Z565,Z1375,(R Z2271 u112 112),Z3715⟩,⟨Z777,(R u96 Z1582 96),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3928,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z820 96),(R u37 (R u1 Z1672 1) 37),Z2765⟩,⟨⟨Z191,Z4008,Z191,Z191⟩,Z1027,(R u101 Z1889 101),(R u121 Z3150 121)⟩,⟨⟨Z500,Z4104,Z500,Z500⟩,(R u96 Z1225 96),(R u121 Z2102 121),Z3531⟩,⟨Z622,Z1434,(R u46 Z2351 46),Z3775⟩⟩,⟨⟨⟨Z88,Z3947,Z88,Z88⟩,Z900,Z1737,(R Z2832 u51 51)⟩,⟨⟨Z344,Z4028,Z344,Z344⟩,Z1076,(R u101 Z1941 101),Z3325⟩,⟨⟨Z519,Z4125,Z519,Z519⟩,Z1305,(R (R Z2169 u110 110) u122 122),Z3610⟩,⟨Z698,(R u85 Z1493 85),Z2426,Z3831⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3969,(R u65 Z129 65),(R u65 Z129 65)⟩,Z932,(R Z1791 u51 51),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z437 65),(R Z4048 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1112 85),(R u101 Z1996 101),Z3432⟩,⟨⟨Z550,(R Z4147 u127 127),Z550,Z550⟩,(R Z1339 u122 122),(R Z2217 u123 123),Z3661⟩,⟨Z751,Z1543,Z2563,Z3879⟩⟩,⟨⟨⟨Z172,Z3990,Z172,Z172⟩,(R u115 Z982 115),(R Z1842 u44 44),(R u57 Z2952 57)⟩,⟨⟨Z472,Z4081,Z472,Z472⟩,(R u85 Z1170 85),Z2030,Z3500⟩,⟨(R Z586 u28 28),(R Z1389 u123 123),(R u101 Z2316 101),Z3721⟩,⟨Z786,Z1591,(R (R u115 Z2646 115) u123 123),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3916 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z798 u32 32),(R u128 (R u96 Z1642 96) 128),(R (R Z2671 u51 51) u60 60)⟩,⟨⟨Z177,Z3995,Z177,Z177⟩,Z999,Z1853,(R u57 Z3011 57)⟩,⟨⟨Z484,(R Z4086 u112 112),Z484,Z484⟩,Z1192,(R (R Z2062 u112 112) u120 120),Z3509⟩,⟨(R (R Z591 u28 28) u44 44),(R u96 Z1421 96),(R u46 Z2330 46),Z3747⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3934,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),Z2770⟩,⟨⟨Z287,(R Z4015 u127 127),Z287,Z287⟩,(R Z1041 u116 116),(R u101 Z1895 101),(R Z3232 u64 64)⟩,⟨⟨Z505,(R Z4112 u126 126),Z505,Z505⟩,(R u57 Z1245 57),(R u46 Z2122 46),Z3568⟩,⟨Z650,(R u124 (R u96 Z1439 96) 124),Z2388,Z3783⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3952 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z921,Z1754,(R Z2880 u64 64)⟩,⟨⟨Z379,Z4034,Z379,Z379⟩,(R u21 Z1083 21),(R u37 Z1962 37),Z3335⟩,⟨⟨Z528,(R Z4132 u127 127),Z528,Z528⟩,Z1313,Z2188,Z3635⟩,⟨(R Z719 u110 110),Z1518,(R u46 Z2437 46),Z3840⟩⟩,⟨⟨⟨Z150,Z3975,Z150,Z150⟩,Z944,(R u115 Z1801 115),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z447 65),Z4054,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1133 21),Z2009,Z3439⟩,⟨⟨Z557,(R Z4160 u127 127),Z557,Z557⟩,(R Z1363 u28 28),Z2251,Z3670⟩,⟨Z768,Z1570,(R (R Z2588 u116 116) u122 122),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z806 96),(R u128 (R u96 Z1648 96) 128),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z181,(R Z3999 u112 112),Z181,Z181⟩,(R Z1013 u28 28),(R Z1867 u116 116),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z491,(R Z4095 u120 120),Z491,Z491⟩,(R Z1203 u32 32),(R u57 Z2070 57),Z3515⟩,⟨Z606,(R u96 Z1426 96),(R u46 Z2341 46),Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3939 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 (R u65 Z875 65) 85),Z1724,(R (R Z2801 u120 120) u126 126)⟩,⟨⟨(R Z296 u69 69),Z4020,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1060 85),(R u46 (R u37 Z1907 37) 46),(R Z3236 u64 64)⟩,⟨⟨Z510,Z4116,Z510,Z510⟩,(R u121 Z1268 121),Z2145,Z3574⟩,⟨(R Z669 u69 69),(R u85 Z1475 85),Z2394,Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3959 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,Z925,Z1760,(R Z2885 u64 64)⟩,⟨⟨Z403,Z4039,Z403,Z403⟩,(R u85 Z1104 85),(R u37 Z1974 37),Z3342⟩,⟨⟨Z539,(R (R Z4137 u112 112) u120 120),Z539,Z539⟩,Z1322,(R Z2194 u44 44),Z3651⟩,⟨(R Z723 u110 110),(R Z1524 u32 32),Z2488,Z3868⟩⟩,⟨⟨⟨Z156,Z3981,Z156,Z156⟩,(R u115 Z969 115),Z1813,(R u121 Z2940 121)⟩,⟨⟨Z459,Z4059,Z459,Z459⟩,(R u85 Z1156 85),Z2019,Z3470⟩,⟨⟨Z561,(R (R Z4167 u126 126) u127 127),Z561,Z561⟩,Z1367,(R u124 Z2263 124),Z3710⟩,⟨Z774,(R Z1574 u32 32),(R u115 Z2633 115),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3924,(R u65 Z32 65),(R u65 Z32 65)⟩,Z814,(R u96 Z1653 96),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z187,Z4005,Z187,Z187⟩,Z1017,(R u37 Z1876 37),(R u57 Z3112 57)⟩,⟨⟨Z497,(R Z4101 u127 127),Z497,Z497⟩,(R u96 Z1219 96),(R u121 Z2093 121),Z3522⟩,⟨Z616,(R u96 Z1431 96),(R u46 Z2346 46),Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R u65 Z70 65),(R u65 Z70 65)⟩,Z897,Z1732,Z2815⟩,⟨⟨Z334,Z4024,Z334,Z334⟩,(R u85 Z1068 85),(R u101 Z1934 101),Z3321⟩,⟨⟨Z516,(R Z4122 u126 126),Z516,Z516⟩,(R u121 Z1280 121),(R (R Z2166 u110 110) u122 122),Z3579⟩,⟨(R u46 Z684 46),(R u85 Z1487 85),Z2401,Z3828⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3964,(R u65 Z126 65),(R u65 Z126 65)⟩,Z929,Z1770,(R u57 Z2919 57)⟩,⟨⟨(R u1 Z421 1),Z4044,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1108 85),(R u101 Z1987 101),Z3394⟩,⟨⟨Z545,Z4143,Z545,Z545⟩,(R Z1336 u122 122),Z2205,Z3656⟩,⟨Z747,(R u96 Z1537 96),Z2551,Z3876⟩⟩,⟨⟨⟨Z160,Z3985,Z160,Z160⟩,Z979,Z1831,(R u121 Z2944 121)⟩,⟨⟨Z469,(R Z4064 u127 127),Z469,Z469⟩,(R u85 Z1167 85),Z2025,Z3488⟩,⟨Z566,Z1378,Z2276,Z3716⟩,⟨Z781,(R u96 Z1584 96),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3929,(R u1 Z39 1),(R u1 Z39 1)⟩,Z830,(R u37 (R u1 Z1677 1) 37),Z2766⟩,⟨⟨Z247,(R Z4009 u120 120),Z247,Z247⟩,Z1036,(R u101 Z1890 101),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z501,(R Z4105 u112 112),Z501,Z501⟩,(R Z1231 u120 120),(R u121 Z2106 121),Z3545⟩,⟨(R Z642 u5 5),(R u124 Z1435 124),Z2382,Z3776⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3948,(R u1 Z91 1),(R u1 Z91 1)⟩,Z901,Z1749,(R u115 Z2851 115)⟩,⟨⟨Z346,Z4029,Z346,Z346⟩,(R u21 Z1077 21),(R Z1957 u110 110),Z3327⟩,⟨⟨Z520,Z4127,Z520,Z520⟩,(R Z1309 u28 28),Z2170,Z3611⟩,⟨Z702,Z1496,(R (R Z2429 u112 112) u127 127),Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3970,(R u65 Z130 65),(R u65 Z130 65)⟩,Z933,Z1796,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z440 65),(R Z4049 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1128,(R u101 Z1997 101),Z3433⟩,⟨⟨Z551,(R Z4154 u120 120),Z551,Z551⟩,(R Z1340 u122 122),(R Z2219 u123 123),Z3663⟩,⟨Z754,Z1553,Z2565,Z3880⟩⟩,⟨⟨⟨Z173,Z3991,Z173,Z173⟩,Z983,(R Z1843 u44 44),(R u57 Z2953 57)⟩,⟨⟨Z473,Z4082,Z473,Z473⟩,(R u85 Z1171 85),Z2031,Z3501⟩,⟨(R Z587 u44 44),(R Z1390 u123 123),(R u101 Z2317 101),Z3722⟩,⟨Z788,Z1596,Z2659,(R Z3909 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
